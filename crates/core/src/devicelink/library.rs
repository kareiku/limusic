//! Library synchronisation over device link: saved albums, artists, playlists, and local
//! playlists (song-by-song tombstone sync), gated per device pair and accepted on both sides.
//!
//! Uses `link_sync_library` in settings (not `native_`-prefixed) as a local ledger tracking
//! UTC epoch timestamps, tombstones, and stable `sync_id` UUIDs for local playlists.
//! No database schema migration is required and no sync-server changes are needed.

use std::collections::{BTreeMap, HashMap, HashSet};

use innertube::BrowseItem;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};

use super::sync::{song_from_wire, song_to_wire, video_id_ok};
use super::{new_device_id, now_ms, LinkSession};
use crate::db::Db;
use crate::saved;

/// Settings key for the local library sync ledger.
pub(super) const LIBRARY_LEDGER: &str = "link_sync_library";
/// Saved item entries per `sync_library_items` message (well under the server's 256 KiB cap).
const MAX_LIB_ITEMS: usize = 100;
/// Tracks per `sync_library_playlist` chunk (well under the server's 256 KiB cap).
const PLAYLIST_CHUNK: usize = 150;
/// Cap on chunks accepted for a single incoming playlist transfer.
const MAX_CHUNKS: usize = 50;
/// Cap on simultaneous in-flight multi-chunk playlist buffers to bound memory.
const MAX_CHUNK_BUFFERS: usize = 32;
/// Cap on stored saved-item tombstones so the ledger never grows unbounded.
const MAX_TOMBSTONES: usize = 1000;
/// Cap on stored per-playlist removed-track tombstones.
const MAX_PLAYLIST_TRACK_TOMBSTONES: usize = 1000;

#[derive(Debug, Default)]
pub(super) struct ReconcileDelta {
    items: HashSet<String>,
    removed: HashSet<String>,
    playlists: HashSet<String>,
}

impl ReconcileDelta {
    fn is_empty(&self) -> bool {
        self.items.is_empty() && self.removed.is_empty() && self.playlists.is_empty()
    }
}

#[derive(Debug, Default, Clone, Serialize, Deserialize)]
pub(super) struct LibraryLedger {
    /// `"album:MPREb_..."` | `"artist:UC..."` | `"playlist:PL..."` -> saved_at_ms
    #[serde(default)]
    pub(super) items: HashMap<String, i64>,
    /// Same key -> removed_at_ms
    #[serde(default)]
    pub(super) removed: HashMap<String, i64>,
    /// sync_id (UUID v4) -> PlaylistMeta
    #[serde(default)]
    pub(super) playlists: HashMap<String, PlaylistMeta>,
}

/// Base-62 alphabet in strictly ascending ASCII order for lexicographical fractional indexing.
const FRAC_DIGITS: &[u8; 62] = b"0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz";
/// Maximum allowed length of a fractional indexing position key.
const MAX_FRAC_KEY_LEN: usize = 128;

fn frac_digit_val(b: u8) -> Option<usize> {
    match b {
        b'0'..=b'9' => Some((b - b'0') as usize),
        b'A'..=b'Z' => Some((b - b'A') as usize + 10),
        b'a'..=b'z' => Some((b - b'a') as usize + 36),
        _ => None,
    }
}

pub(super) fn frac_key_ok(s: &str) -> bool {
    !s.is_empty()
        && s.len() <= MAX_FRAC_KEY_LEN
        && s.bytes().all(|b| b.is_ascii_alphanumeric())
        && !s.ends_with('0')
}

/// Generate a base-62 fractional indexing key strictly between `before` and `after`.
/// If `before >= after`, treats `after` as `None` (append after `before`).
pub(super) fn frac_between(before: Option<&str>, after: Option<&str>) -> String {
    let eff_after = match (before, after) {
        (Some(a), Some(b)) if a >= b => None,
        (_, b) => b,
    };
    let a_bytes = before.map(str::as_bytes).unwrap_or(&[]);
    let b_bytes = eff_after.map(str::as_bytes).unwrap_or(&[]);
    let mut after_open = eff_after.is_none();
    let mut out = String::new();
    let mut i = 0usize;
    while out.len() < MAX_FRAC_KEY_LEN {
        let lo = a_bytes.get(i).and_then(|&b| frac_digit_val(b)).unwrap_or(0);
        let hi = if after_open {
            62
        } else {
            b_bytes.get(i).and_then(|&b| frac_digit_val(b)).unwrap_or(0)
        };
        if hi > lo + 1 {
            let mid = (lo + hi) / 2;
            out.push(FRAC_DIGITS[mid] as char);
            return out;
        }
        out.push(FRAC_DIGITS[lo] as char);
        if hi == lo + 1 {
            after_open = true;
        }
        i += 1;
    }
    out
}

/// Generate `n` evenly spaced fractional indexing keys strictly between `before` and `after`.
pub(super) fn frac_keys_n(before: Option<&str>, after: Option<&str>, n: usize) -> Vec<String> {
    if n == 0 {
        return Vec::new();
    }
    let mut out = Vec::with_capacity(n);
    fn fill(before: Option<&str>, after: Option<&str>, n: usize, out: &mut Vec<String>) {
        if n == 0 {
            return;
        }
        let mid = n / 2;
        let key = frac_between(before, after);
        fill(before, Some(&key), mid, out);
        let right_after = after;
        out.push(key);
        let key_ref = out.last().unwrap().clone();
        fill(Some(&key_ref), right_after, n - mid - 1, out);
    }
    fill(before, after, n, &mut out);
    out
}

/// Indices into `items` forming a Longest Increasing Subsequence (strictly ascending).
fn lis_keep_indices(items: &[(&str, &str)]) -> Vec<usize> {
    let n = items.len();
    if n == 0 {
        return Vec::new();
    }
    let mut tails: Vec<usize> = Vec::new();
    let mut prev: Vec<Option<usize>> = vec![None; n];
    for i in 0..n {
        let mut lo = 0usize;
        let mut hi = tails.len();
        while lo < hi {
            let mid = (lo + hi) / 2;
            if items[tails[mid]] < items[i] {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        if lo > 0 {
            prev[i] = Some(tails[lo - 1]);
        }
        if lo == tails.len() {
            tails.push(i);
        } else {
            tails[lo] = i;
        }
    }
    let mut res = Vec::with_capacity(tails.len());
    let mut cur = tails.last().copied();
    while let Some(idx) = cur {
        res.push(idx);
        cur = prev[idx];
    }
    res.reverse();
    res
}

#[derive(Debug, Default, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub(super) struct TrackMeta {
    #[serde(default)]
    pub(super) added_at_ms: i64,
    #[serde(default)]
    pub(super) pos: String,
    #[serde(default)]
    pub(super) pos_updated_at_ms: i64,
}

#[derive(Debug, Default, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub(super) struct PlaylistMeta {
    /// Local DB playlist id, or None if deleted.
    #[serde(default)]
    pub(super) local_id: Option<i64>,
    #[serde(default)]
    pub(super) meta_updated_at_ms: i64,
    #[serde(default)]
    pub(super) meta_hash: String,
    /// Shareable video_id -> TrackMeta (membership + fractional position)
    #[serde(default)]
    pub(super) tracks: HashMap<String, TrackMeta>,
    /// Shareable video_id -> removed_at_ms
    #[serde(default)]
    pub(super) removed_tracks: HashMap<String, i64>,
    #[serde(default)]
    pub(super) deleted_at_ms: i64,
}

#[derive(Debug, Clone)]
pub(super) struct PlaylistChunkBuffer {
    pub(super) title: String,
    pub(super) description: String,
    pub(super) meta_updated_at_ms: i64,
    pub(super) deleted_at_ms: i64,
    pub(super) removed_tracks: Vec<(String, i64)>,
    pub(super) chunks: usize,
    pub(super) parts: BTreeMap<usize, Vec<Value>>,
}

#[derive(Debug)]
struct IncomingPlaylist {
    meta_updated_at_ms: i64,
    meta_hash: String,
    /// `(video_id, added_at_ms, pos, pos_updated_at_ms, song_json)`
    tracks: Vec<(String, i64, String, i64, String)>,
    removed_tracks: Vec<(String, i64)>,
    deleted_at_ms: i64,
}

/// Normalize a YouTube library ID for wire comparison (`VL` stripped from playlist IDs).
pub(super) fn canonical_id(kind: &str, id: &str) -> String {
    let trimmed = id.trim();
    if kind == "playlist" {
        trimmed.strip_prefix("VL").unwrap_or(trimmed).to_string()
    } else {
        trimmed.to_string()
    }
}

pub(super) fn item_key(kind: &str, id: &str) -> String {
    format!("{kind}:{}", canonical_id(kind, id))
}

fn id_ok(id: &str) -> bool {
    !id.is_empty()
        && id.len() <= 128
        && !id.starts_with("LOCAL:")
        && id.chars().all(|c| c.is_ascii_alphanumeric() || c == '-' || c == '_')
}

fn fnv1a_hex<S: AsRef<str>>(parts: &[S]) -> String {
    // FNV-1a 64-bit: deterministic across Rust versions, Kotlin, and runs.
    let mut h: u64 = 0xcbf29ce484222325;
    for part in parts {
        for &b in part.as_ref().as_bytes() {
            h ^= u64::from(b);
            h = h.wrapping_mul(0x100000001b3);
        }
        h ^= 0xff;
        h = h.wrapping_mul(0x100000001b3);
    }
    format!("{h:016x}")
}

fn playlist_meta_hash(title: &str, description: &str) -> String {
    fnv1a_hex(&[title, description])
}

fn playlist_alive_ts(meta: &PlaylistMeta) -> i64 {
    let max_track =
        meta.tracks.values().map(|t| t.added_at_ms.max(t.pos_updated_at_ms)).max().unwrap_or(0);
    meta.meta_updated_at_ms.max(max_track)
}

fn playlist_is_alive(meta: &PlaylistMeta) -> bool {
    meta.deleted_at_ms == 0 || playlist_alive_ts(meta) >= meta.deleted_at_ms
}

fn playlist_wire_updated_at(meta: &PlaylistMeta) -> i64 {
    let max_track =
        meta.tracks.values().map(|t| t.added_at_ms.max(t.pos_updated_at_ms)).max().unwrap_or(0);
    let max_rem = meta.removed_tracks.values().copied().max().unwrap_or(0);
    meta.meta_updated_at_ms.max(meta.deleted_at_ms).max(max_track).max(max_rem).max(1)
}

/// Deterministic ordered shareable track IDs sorted by `(pos ASC, video_id ASC)`.
fn resolve_playlist_order(tracks: &HashMap<String, TrackMeta>) -> Vec<String> {
    let mut entries: Vec<(&str, &str)> =
        tracks.iter().map(|(id, t)| (t.pos.as_str(), id.as_str())).collect();
    entries.sort_by(|a, b| a.0.cmp(b.0).then_with(|| a.1.cmp(b.1)));
    entries.into_iter().map(|(_, id)| id.to_string()).collect()
}

fn trim_tombstones(map: &mut HashMap<String, i64>, cap: usize) {
    if map.len() <= cap {
        return;
    }
    let mut entries: Vec<(String, i64)> = map.drain().collect();
    entries.sort_by(|a, b| b.1.cmp(&a.1));
    entries.truncate(cap);
    for (k, v) in entries {
        map.insert(k, v);
    }
}

fn find_saved_index(list: &[BrowseItem], kind: &str, canon: &str) -> Option<usize> {
    list.iter().position(|item| item.kind == kind && canonical_id(item.kind, &item.id) == canon)
}

fn load_ledger(db: &Db) -> LibraryLedger {
    db.get_setting(LIBRARY_LEDGER).and_then(|s| serde_json::from_str(&s).ok()).unwrap_or_default()
}

fn save_ledger(db: &Db, ledger: &LibraryLedger) {
    if let Ok(json) = serde_json::to_string(ledger) {
        db.set_setting(LIBRARY_LEDGER, &json);
    }
}

fn reconcile_saved_in_mem(
    local_items: &[BrowseItem],
    ledger: &mut LibraryLedger,
    now: i64,
    delta: &mut ReconcileDelta,
) {
    let mut present_keys = HashSet::new();
    for item in local_items {
        if !saved::savable(item.kind) || !id_ok(&canonical_id(item.kind, &item.id)) {
            continue;
        }
        let key = item_key(item.kind, &item.id);
        present_keys.insert(key.clone());
        if let Some(old_rem) = ledger.removed.remove(&key) {
            let ts = now.max(old_rem.saturating_add(1)).max(1);
            ledger.items.insert(key.clone(), ts);
            delta.items.insert(key);
        } else if !ledger.items.contains_key(&key) {
            // Seed with the current epoch so new saves beat older offline removals.
            ledger.items.insert(key.clone(), now.max(1));
            delta.items.insert(key);
        }
    }
    let gone_keys: Vec<String> =
        ledger.items.keys().filter(|k| !present_keys.contains(*k)).cloned().collect();
    for key in gone_keys {
        if let Some(old_saved) = ledger.items.remove(&key) {
            let ts = now.max(old_saved.saturating_add(1)).max(1);
            ledger.removed.insert(key.clone(), ts);
            delta.removed.insert(key);
        }
    }
    trim_tombstones(&mut ledger.removed, MAX_TOMBSTONES);
}

fn dedup_shareable_ids(ids: Vec<String>) -> Vec<String> {
    let mut seen = HashSet::with_capacity(ids.len());
    ids.into_iter().filter(|id| seen.insert(id.clone())).collect()
}

/// Reconcile local saved items (`native_saved`) and local playlists (song-by-song) against the
/// ledger. Persists the ledger if anything changed and returns the keys/playlists that changed.
pub(super) fn reconcile(db: &Db, ledger: &mut LibraryLedger, now: i64) -> ReconcileDelta {
    let mut delta = ReconcileDelta::default();
    let local_items = saved::list(db);
    let before_rem = ledger.removed.len();
    reconcile_saved_in_mem(&local_items, ledger, now, &mut delta);
    let mut trimmed = ledger.removed.len() < before_rem;

    let epoch = now.max(1);
    let playlists = db.local_playlists_with_times();
    let by_local: HashMap<i64, String> = ledger
        .playlists
        .iter()
        .filter_map(|(sid, meta)| meta.local_id.map(|lid| (lid, sid.clone())))
        .collect();
    let mut seen_sync_ids = HashSet::new();

    for (p, _updated_at_secs) in playlists {
        let shareable_ids = dedup_shareable_ids(
            db.local_playlist_tracks(p.id)
                .into_iter()
                .filter_map(|(_, json, _)| {
                    let s: innertube::SongItem = serde_json::from_str(&json).ok()?;
                    video_id_ok(&s.video_id).then_some(s.video_id)
                })
                .collect(),
        );
        let meta_hash = playlist_meta_hash(&p.title, &p.description);
        if let Some(sync_id) = by_local.get(&p.id) {
            seen_sync_ids.insert(sync_id.clone());
            if let Some(meta) = ledger.playlists.get_mut(sync_id) {
                let mut changed = false;
                if meta.meta_hash != meta_hash {
                    let prev = meta.meta_updated_at_ms.max(meta.deleted_at_ms);
                    meta.meta_updated_at_ms = epoch.max(prev.saturating_add(1)).max(1);
                    meta.meta_hash = meta_hash;
                    changed = true;
                }
                let present_set: HashSet<&String> = shareable_ids.iter().collect();
                let gone: Vec<String> =
                    meta.tracks.keys().filter(|k| !present_set.contains(*k)).cloned().collect();
                for vid in gone {
                    if let Some(old_t) = meta.tracks.remove(&vid) {
                        let prev = old_t.added_at_ms.max(old_t.pos_updated_at_ms);
                        let ts = epoch.max(prev.saturating_add(1)).max(1);
                        meta.removed_tracks.insert(vid, ts);
                        changed = true;
                    }
                }
                let before_tr = meta.removed_tracks.len();
                trim_tombstones(&mut meta.removed_tracks, MAX_PLAYLIST_TRACK_TOMBSTONES);
                if meta.removed_tracks.len() < before_tr {
                    trimmed = true;
                }

                // Compute LIS over surviving tracks that already have valid fractional keys.
                let existing_indices: Vec<(usize, &str, &str)> = shareable_ids
                    .iter()
                    .enumerate()
                    .filter_map(|(idx, vid)| {
                        let t = meta.tracks.get(vid)?;
                        frac_key_ok(&t.pos).then_some((idx, t.pos.as_str(), vid.as_str()))
                    })
                    .collect();
                let lis_pairs: Vec<(&str, &str)> =
                    existing_indices.iter().map(|&(_, pos, vid)| (pos, vid)).collect();
                let lis_sub = lis_keep_indices(&lis_pairs);
                let mut is_anchor = vec![false; shareable_ids.len()];
                for sub_i in lis_sub {
                    is_anchor[existing_indices[sub_i].0] = true;
                }

                // Assign minimal fractional keys to contiguous non-anchor runs (adds + moves).
                let mut pos_updates: Vec<(usize, String)> = Vec::new();
                let mut idx = 0usize;
                while idx < shareable_ids.len() {
                    if is_anchor[idx] {
                        idx += 1;
                        continue;
                    }
                    let start = idx;
                    while idx < shareable_ids.len() && !is_anchor[idx] {
                        idx += 1;
                    }
                    let left_pos = if start > 0 {
                        meta.tracks.get(&shareable_ids[start - 1]).map(|t| t.pos.as_str())
                    } else {
                        None
                    };
                    let right_pos = if idx < shareable_ids.len() {
                        meta.tracks.get(&shareable_ids[idx]).map(|t| t.pos.as_str())
                    } else {
                        None
                    };
                    let keys = frac_keys_n(left_pos, right_pos, idx - start);
                    for (offset, key) in keys.into_iter().enumerate() {
                        pos_updates.push((start + offset, key));
                    }
                }

                for (i, new_pos) in pos_updates {
                    let vid = &shareable_ids[i];
                    if let Some(old_t) = meta.tracks.get_mut(vid) {
                        let prev = old_t.pos_updated_at_ms.max(meta.deleted_at_ms);
                        old_t.pos = new_pos;
                        old_t.pos_updated_at_ms = epoch.max(prev.saturating_add(1)).max(1);
                        changed = true;
                    } else {
                        let added_at_ms = if let Some(old_rem) = meta.removed_tracks.remove(vid) {
                            epoch.max(old_rem.saturating_add(1)).max(1)
                        } else {
                            epoch
                        };
                        meta.tracks.insert(
                            vid.clone(),
                            TrackMeta { added_at_ms, pos: new_pos, pos_updated_at_ms: added_at_ms },
                        );
                        changed = true;
                    }
                }

                if changed {
                    delta.playlists.insert(sync_id.clone());
                }
            }
        } else {
            let sync_id = new_device_id();
            seen_sync_ids.insert(sync_id.clone());
            let keys = frac_keys_n(None, None, shareable_ids.len());
            let tracks: HashMap<String, TrackMeta> = shareable_ids
                .into_iter()
                .zip(keys)
                .map(|(id, pos)| {
                    (id, TrackMeta { added_at_ms: epoch, pos, pos_updated_at_ms: epoch })
                })
                .collect();
            ledger.playlists.insert(
                sync_id.clone(),
                PlaylistMeta {
                    local_id: Some(p.id),
                    meta_updated_at_ms: epoch,
                    meta_hash,
                    tracks,
                    removed_tracks: HashMap::new(),
                    deleted_at_ms: 0,
                },
            );
            delta.playlists.insert(sync_id);
        }
    }

    for (sync_id, meta) in ledger.playlists.iter_mut() {
        if meta.local_id.is_some() && !seen_sync_ids.contains(sync_id) {
            let prev = playlist_alive_ts(meta).max(meta.deleted_at_ms);
            meta.local_id = None;
            meta.deleted_at_ms = epoch.max(prev.saturating_add(1)).max(1);
            meta.tracks.clear();
            delta.playlists.insert(sync_id.clone());
        }
    }

    if !delta.is_empty() || trimmed {
        save_ledger(db, ledger);
    }
    delta
}

/// Merge an incoming playlist state into the local ledger entry using integrity-first,
/// song-by-song tombstone membership + per-track LWW fractional indexing.
/// Returns `(merged, apply_meta, changed)`.
fn merge_playlist_state(
    local: &PlaylistMeta,
    incoming: &IncomingPlaylist,
) -> (PlaylistMeta, bool, bool) {
    let mut merged = local.clone();
    let mut apply_meta = false;

    if incoming.meta_updated_at_ms > 0
        && (incoming.meta_updated_at_ms > local.meta_updated_at_ms
            || (incoming.meta_updated_at_ms == local.meta_updated_at_ms
                && incoming.meta_hash > local.meta_hash))
    {
        merged.meta_updated_at_ms = incoming.meta_updated_at_ms;
        merged.meta_hash = incoming.meta_hash.clone();
        apply_meta = true;
    }

    for (vid, at_ms, pos, pos_at_ms, _) in &incoming.tracks {
        if *at_ms <= 0 || *pos_at_ms <= 0 || !video_id_ok(vid) || !frac_key_ok(pos) {
            continue;
        }
        let local_rem = merged.removed_tracks.get(vid).copied().unwrap_or(0);
        let local_add = merged.tracks.get(vid).map(|t| t.added_at_ms).unwrap_or(0);
        let accept = (local_add == 0 && local_rem == 0) || local_add > 0 || *at_ms >= local_rem;
        if accept {
            merged.removed_tracks.remove(vid);
            if let Some(existing) = merged.tracks.get_mut(vid) {
                existing.added_at_ms = existing.added_at_ms.max(*at_ms);
                if *pos_at_ms > existing.pos_updated_at_ms
                    || (*pos_at_ms == existing.pos_updated_at_ms
                        && pos.as_str() > existing.pos.as_str())
                {
                    existing.pos = pos.clone();
                    existing.pos_updated_at_ms = *pos_at_ms;
                }
            } else {
                merged.tracks.insert(
                    vid.clone(),
                    TrackMeta {
                        added_at_ms: *at_ms,
                        pos: pos.clone(),
                        pos_updated_at_ms: *pos_at_ms,
                    },
                );
            }
        }
    }

    for (vid, at_ms) in &incoming.removed_tracks {
        if *at_ms <= 0 || !video_id_ok(vid) {
            continue;
        }
        let local_add = merged.tracks.get(vid).map(|t| t.added_at_ms).unwrap_or(0);
        let local_rem = merged.removed_tracks.get(vid).copied().unwrap_or(0);
        let apply_remove = if local_add > 0 { *at_ms > local_add } else { true };
        if apply_remove {
            merged.tracks.remove(vid);
            merged.removed_tracks.insert(vid.clone(), local_rem.max(*at_ms));
        }
    }

    trim_tombstones(&mut merged.removed_tracks, MAX_PLAYLIST_TRACK_TOMBSTONES);
    merged.deleted_at_ms = merged.deleted_at_ms.max(incoming.deleted_at_ms);

    if !playlist_is_alive(&merged) {
        merged.local_id = None;
        merged.tracks.clear();
    }

    let state_changed = merged.meta_updated_at_ms != local.meta_updated_at_ms
        || merged.meta_hash != local.meta_hash
        || merged.tracks != local.tracks
        || merged.removed_tracks != local.removed_tracks
        || merged.deleted_at_ms != local.deleted_at_ms;
    (merged, apply_meta, state_changed)
}

fn build_item_messages_from(
    local_items: &[BrowseItem],
    ledger: &LibraryLedger,
    only_items: Option<&HashSet<String>>,
    only_removed: Option<&HashSet<String>>,
) -> Vec<Value> {
    let mut items_wire = Vec::new();
    for item in local_items {
        if !saved::savable(item.kind) {
            continue;
        }
        let canon = canonical_id(item.kind, &item.id);
        if !id_ok(&canon) {
            continue;
        }
        let key = item_key(item.kind, &item.id);
        if only_items.is_some_and(|set| !set.contains(&key)) {
            continue;
        }
        let at_ms = ledger.items.get(&key).copied().unwrap_or_else(|| now_ms().max(1));
        let mut obj = json!({
            "kind": item.kind,
            "id": canon,
            "title": item.title,
            "at_ms": at_ms,
        });
        if let Some(sub) = item.subtitle.as_deref().filter(|s| !s.trim().is_empty()) {
            obj["subtitle"] = sub.into();
        }
        if let Some(thumb) = item.thumbnail.as_deref().filter(|t| listen_protocol::google_image(t))
        {
            obj["thumbnail"] = thumb.into();
        }
        items_wire.push(obj);
    }
    let mut removed_wire = Vec::new();
    for (key, &at_ms) in &ledger.removed {
        if only_removed.is_some_and(|set| !set.contains(key)) {
            continue;
        }
        let Some((kind, id)) = key.split_once(':') else { continue };
        if !saved::savable(kind) || !id_ok(id) {
            continue;
        }
        removed_wire.push(json!({
            "kind": kind,
            "id": id,
            "at_ms": at_ms,
        }));
    }

    let mut msgs = Vec::new();
    if items_wire.is_empty() && removed_wire.is_empty() {
        return msgs;
    }
    let mut i_idx = 0;
    let mut r_idx = 0;
    while i_idx < items_wire.len() || r_idx < removed_wire.len() {
        let i_end = (i_idx + MAX_LIB_ITEMS).min(items_wire.len());
        let i_slice = items_wire[i_idx..i_end].to_vec();
        i_idx = i_end;
        let rem_budget = MAX_LIB_ITEMS.saturating_sub(i_slice.len()).max(1);
        let r_end = (r_idx + rem_budget).min(removed_wire.len());
        let r_slice = if i_slice.len() < MAX_LIB_ITEMS {
            let s = removed_wire[r_idx..r_end].to_vec();
            r_idx = r_end;
            s
        } else {
            Vec::new()
        };
        msgs.push(json!({
            "kind": "sync_library_items",
            "items": i_slice,
            "removed": r_slice,
        }));
    }
    msgs
}

fn push_playlist_messages(db: &Db, sync_id: &str, meta: &PlaylistMeta, msgs: &mut Vec<Value>) {
    let updated_at_ms = playlist_wire_updated_at(meta);
    let removed_wire: Vec<Value> = meta
        .removed_tracks
        .iter()
        .filter(|(id, &at)| at > 0 && video_id_ok(id))
        .map(|(id, &at)| json!({ "id": id, "at_ms": at }))
        .collect();

    if playlist_is_alive(meta) {
        let Some(local_id) = meta.local_id else { return };
        let Some(p) = db.local_playlist(local_id) else { return };
        let tracks: Vec<Value> = db
            .local_playlist_tracks(local_id)
            .into_iter()
            .filter_map(|(_, json, _)| {
                let s: innertube::SongItem = serde_json::from_str(&json).ok()?;
                let t = meta.tracks.get(&s.video_id)?;
                if t.added_at_ms <= 0 || t.pos_updated_at_ms <= 0 || !frac_key_ok(&t.pos) {
                    return None;
                }
                let song = song_to_wire(&json)?;
                Some(json!({
                    "at_ms": t.added_at_ms,
                    "pos": t.pos,
                    "pos_at_ms": t.pos_updated_at_ms,
                    "song": song,
                }))
            })
            .collect();
        if tracks.is_empty() {
            msgs.push(json!({
                "kind": "sync_library_playlist",
                "sync_id": sync_id,
                "title": p.title,
                "description": p.description,
                "meta_updated_at_ms": meta.meta_updated_at_ms,
                "updated_at_ms": updated_at_ms,
                "deleted_at_ms": meta.deleted_at_ms,
                "chunk": 0,
                "chunks": 1,
                "tracks": [],
                "removed_tracks": removed_wire,
            }));
        } else {
            let total_chunks = tracks.len().div_ceil(PLAYLIST_CHUNK);
            for (chunk_idx, slice) in tracks.chunks(PLAYLIST_CHUNK).enumerate() {
                let rem_field = if chunk_idx == 0 { removed_wire.as_slice() } else { &[][..] };
                msgs.push(json!({
                    "kind": "sync_library_playlist",
                    "sync_id": sync_id,
                    "title": p.title,
                    "description": p.description,
                    "meta_updated_at_ms": meta.meta_updated_at_ms,
                    "updated_at_ms": updated_at_ms,
                    "deleted_at_ms": meta.deleted_at_ms,
                    "chunk": chunk_idx,
                    "chunks": total_chunks,
                    "tracks": slice,
                    "removed_tracks": rem_field,
                }));
            }
        }
    } else if meta.deleted_at_ms > 0 {
        msgs.push(json!({
            "kind": "sync_library_playlist",
            "sync_id": sync_id,
            "title": "",
            "description": "",
            "meta_updated_at_ms": meta.meta_updated_at_ms,
            "updated_at_ms": updated_at_ms,
            "deleted_at_ms": meta.deleted_at_ms,
            "chunk": 0,
            "chunks": 1,
            "tracks": [],
            "removed_tracks": removed_wire,
        }));
    }
}

fn build_playlist_messages(db: &Db, ledger: &LibraryLedger) -> Vec<Value> {
    let mut msgs = Vec::new();
    for (sync_id, meta) in &ledger.playlists {
        push_playlist_messages(db, sync_id, meta, &mut msgs);
    }
    msgs
}

fn build_playlist_messages_for(db: &Db, ledger: &LibraryLedger, sync_ids: &[&str]) -> Vec<Value> {
    let mut msgs = Vec::new();
    for &sync_id in sync_ids {
        if let Some(meta) = ledger.playlists.get(sync_id) {
            push_playlist_messages(db, sync_id, meta, &mut msgs);
        }
    }
    msgs
}

fn browse_item_from_wire(v: &Value) -> Option<(String, String, BrowseItem, i64)> {
    let kind = v.get("kind")?.as_str()?;
    if !saved::savable(kind) {
        return None;
    }
    let raw_id = v.get("id")?.as_str()?;
    let canon = canonical_id(kind, raw_id);
    if !id_ok(&canon) {
        return None;
    }
    let at_ms = v.get("at_ms").and_then(Value::as_i64).unwrap_or(0);
    if at_ms <= 0 {
        return None;
    }
    let title = v.get("title").and_then(Value::as_str).unwrap_or(&canon).to_string();
    let subtitle = v
        .get("subtitle")
        .and_then(Value::as_str)
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(str::to_owned);
    let thumbnail = v
        .get("thumbnail")
        .and_then(Value::as_str)
        .map(str::trim)
        .filter(|t| listen_protocol::google_image(t))
        .map(str::to_owned);
    let item: BrowseItem = serde_json::from_value(json!({
        "kind": kind,
        "id": canon,
        "title": title,
        "subtitle": subtitle,
        "thumbnail": thumbnail,
    }))
    .ok()?;
    Some((kind.to_string(), canon, item, at_ms))
}

fn build_delta_messages(
    db: &Db,
    local_items: &[BrowseItem],
    ledger: &LibraryLedger,
    delta: &ReconcileDelta,
) -> Vec<Value> {
    let mut out = if delta.items.is_empty() && delta.removed.is_empty() {
        Vec::new()
    } else {
        build_item_messages_from(local_items, ledger, Some(&delta.items), Some(&delta.removed))
    };
    if !delta.playlists.is_empty() {
        let ids: Vec<&str> = delta.playlists.iter().map(String::as_str).collect();
        out.extend(build_playlist_messages_for(db, ledger, &ids));
    }
    out
}

fn parse_removed_tracks(v: &Value) -> Vec<(String, i64)> {
    v.get("removed_tracks")
        .and_then(Value::as_array)
        .into_iter()
        .flatten()
        .filter_map(|entry| {
            let id = entry.get("id")?.as_str()?.trim();
            if !video_id_ok(id) {
                return None;
            }
            let at_ms = entry.get("at_ms")?.as_i64().filter(|t| *t > 0)?;
            Some((id.to_string(), at_ms))
        })
        .collect()
}

impl LinkSession {
    fn send_library_msgs_except(&self, exclude: Option<&str>, msgs: &[Value]) {
        if msgs.is_empty() {
            return;
        }
        let targets: Vec<String> = self
            .listeners(|h| h.library, false)
            .into_iter()
            .filter(|id| exclude.is_none_or(|ex| id != ex) && self.sharing_library(id))
            .collect();
        for to in targets {
            for m in msgs {
                self.send_to(&to, m.clone());
            }
        }
    }

    /// Seed the library ledger once at startup so pre-existing items get epoch timestamps
    /// before any offline removal happens.
    pub fn seed_library(&self) {
        let _held = self.sync();
        let mut ledger = load_ledger(&self.db);
        reconcile(&self.db, &mut ledger, now_ms());
    }

    /// Push the full reconciled library to one peer (called after mutual opt-in).
    pub(super) fn send_library(&self, to: &str) {
        let (msgs, other_delta_msgs) = {
            let _held = self.sync();
            let mut ledger = load_ledger(&self.db);
            let delta = reconcile(&self.db, &mut ledger, now_ms());
            let local_items = saved::list(&self.db);
            let mut out = build_item_messages_from(&local_items, &ledger, None, None);
            out.extend(build_playlist_messages(&self.db, &ledger));
            let other_delta = if delta.is_empty() {
                Vec::new()
            } else {
                build_delta_messages(&self.db, &local_items, &ledger, &delta)
            };
            (out, other_delta)
        };
        for m in msgs {
            self.send_to(to, m);
        }
        self.send_library_msgs_except(Some(to), &other_delta_msgs);
    }

    /// Reconcile local library changes and push only the changed delta to mutually opted-in peers.
    pub fn sync_library_changed(&self) {
        let msgs = {
            let _held = self.sync();
            let mut ledger = load_ledger(&self.db);
            let delta = reconcile(&self.db, &mut ledger, now_ms());
            if delta.is_empty() {
                return;
            }
            build_delta_messages(&self.db, &saved::list(&self.db), &ledger, &delta)
        };
        self.send_library_msgs_except(None, &msgs);
    }

    /// Merge incoming `sync_library_items` into `native_saved` and the ledger.
    /// Integrity-first, then epoch: adds for items not tombstoned (or newer/equal to tombstone)
    /// are kept; removals only drop items when strictly newer than the local save epoch.
    pub(super) fn receive_library_items(&self, from: &str, a: &Value) {
        let (db_changed, relay_other, local_msgs) = {
            let _held = self.sync();
            let now = now_ms();
            let mut saved_changed = false;
            let mut relay_other = Vec::new();
            let mut local_msgs = Vec::new();
            if self
                .db
                .update_two_settings(saved::KEY, LIBRARY_LEDGER, |raw_s, raw_l| {
                    let mut list: Vec<BrowseItem> =
                        raw_s.and_then(|s| serde_json::from_str(s).ok()).unwrap_or_default();
                    let mut ledger: LibraryLedger =
                        raw_l.and_then(|s| serde_json::from_str(s).ok()).unwrap_or_default();
                    let mut local_delta = ReconcileDelta::default();
                    let before_rem = ledger.removed.len();
                    reconcile_saved_in_mem(&list, &mut ledger, now, &mut local_delta);
                    let trimmed = ledger.removed.len() < before_rem;
                    let mut remote_ledger_changed = false;

                    if let Some(items) = a.get("items").and_then(Value::as_array) {
                        for raw in items {
                            let Some((kind, canon, item, at_ms)) = browse_item_from_wire(raw)
                            else {
                                continue;
                            };
                            let key = item_key(&kind, &canon);
                            let local_removed = ledger.removed.get(&key).copied().unwrap_or(0);
                            let local_saved = ledger.items.get(&key).copied().unwrap_or(0);
                            let exists = find_saved_index(&list, &kind, &canon).is_some();
                            let accept =
                                (!exists && local_removed == 0) || exists || at_ms >= local_removed;
                            if accept {
                                if !exists {
                                    list.insert(0, item);
                                    saved_changed = true;
                                }
                                let next_ts = local_saved.max(at_ms);
                                if ledger.items.get(&key).copied() != Some(next_ts) {
                                    ledger.items.insert(key.clone(), next_ts);
                                    remote_ledger_changed = true;
                                }
                                if ledger.removed.remove(&key).is_some() {
                                    remote_ledger_changed = true;
                                }
                            }
                        }
                    }

                    if let Some(removed) = a.get("removed").and_then(Value::as_array) {
                        for raw in removed {
                            let Some(kind) = raw.get("kind").and_then(Value::as_str) else {
                                continue;
                            };
                            let Some(raw_id) = raw.get("id").and_then(Value::as_str) else {
                                continue;
                            };
                            let Some(at_ms) =
                                raw.get("at_ms").and_then(Value::as_i64).filter(|t| *t > 0)
                            else {
                                continue;
                            };
                            if !saved::savable(kind) {
                                continue;
                            }
                            let canon = canonical_id(kind, raw_id);
                            if !id_ok(&canon) {
                                continue;
                            }
                            let key = item_key(kind, &canon);
                            let local_saved = ledger.items.get(&key).copied().unwrap_or(0);
                            let local_removed = ledger.removed.get(&key).copied().unwrap_or(0);
                            let exists = find_saved_index(&list, kind, &canon).is_some();
                            let apply_remove =
                                if exists || local_saved > 0 { at_ms > local_saved } else { true };
                            if apply_remove {
                                let before = list.len();
                                list.retain(|item| {
                                    !(item.kind == kind
                                        && canonical_id(item.kind, &item.id) == canon)
                                });
                                if list.len() != before {
                                    saved_changed = true;
                                }
                                if ledger.items.remove(&key).is_some() {
                                    remote_ledger_changed = true;
                                }
                                let next_ts = local_removed.max(at_ms);
                                if ledger.removed.get(&key).copied() != Some(next_ts) {
                                    ledger.removed.insert(key, next_ts);
                                    remote_ledger_changed = true;
                                }
                            }
                        }
                    }

                    let remote_changed = saved_changed || remote_ledger_changed;
                    let ledger_changed =
                        !local_delta.is_empty() || trimmed || remote_ledger_changed;
                    if ledger_changed {
                        trim_tombstones(&mut ledger.removed, MAX_TOMBSTONES);
                    }
                    if remote_changed {
                        relay_other = build_item_messages_from(&list, &ledger, None, None);
                    }
                    if !local_delta.is_empty() {
                        local_msgs = build_item_messages_from(
                            &list,
                            &ledger,
                            Some(&local_delta.items),
                            Some(&local_delta.removed),
                        );
                    }
                    let new_saved =
                        saved_changed.then(|| serde_json::to_string(&list).ok()).flatten();
                    let new_ledger =
                        ledger_changed.then(|| serde_json::to_string(&ledger).ok()).flatten();
                    (new_saved, new_ledger)
                })
                .is_err()
            {
                (false, Vec::new(), Vec::new())
            } else {
                (saved_changed, relay_other, local_msgs)
            }
        };
        if db_changed {
            let _ = self.app.emit("link-sync-library", json!({}));
        }
        if !relay_other.is_empty() {
            self.send_library_msgs_except(Some(from), &relay_other);
            if !local_msgs.is_empty()
                && self.sharing_library(from)
                && self.listeners(|h| h.library, false).iter().any(|id| id == from)
            {
                for m in &local_msgs {
                    self.send_to(from, m.clone());
                }
            }
        } else if !local_msgs.is_empty() {
            self.send_library_msgs_except(None, &local_msgs);
        }
    }

    /// Reassemble (if chunked) and merge an incoming song-by-song `sync_library_playlist` message.
    pub(super) fn receive_library_playlist(&self, from: &str, a: &Value) {
        let Some(sync_id) = a
            .get("sync_id")
            .and_then(Value::as_str)
            .map(str::trim)
            .filter(|s| id_ok(s))
            .map(str::to_owned)
        else {
            return;
        };
        let meta_updated_at_ms =
            a.get("meta_updated_at_ms").and_then(Value::as_i64).unwrap_or(0).max(0);
        let updated_at_ms = a.get("updated_at_ms").and_then(Value::as_i64).unwrap_or(0).max(0);
        let deleted_at_ms = a.get("deleted_at_ms").and_then(Value::as_i64).unwrap_or(0).max(0);
        let remote_ts = updated_at_ms.max(deleted_at_ms).max(meta_updated_at_ms);
        if remote_ts <= 0 {
            return;
        }
        let chunk = a.get("chunk").and_then(Value::as_u64).unwrap_or(0) as usize;
        let chunks = a.get("chunks").and_then(Value::as_u64).unwrap_or(1) as usize;
        if chunks == 0 || chunks > MAX_CHUNKS || chunk >= chunks {
            return;
        }
        let tracks = a.get("tracks").and_then(Value::as_array).cloned().unwrap_or_default();
        let title = a.get("title").and_then(Value::as_str).unwrap_or("").to_string();
        let description = a.get("description").and_then(Value::as_str).unwrap_or("").to_string();
        let removed_tracks = parse_removed_tracks(a);

        let assembled = {
            let mut s = self.sync();
            if chunks == 1 {
                Some((
                    title,
                    description,
                    meta_updated_at_ms,
                    deleted_at_ms,
                    removed_tracks,
                    tracks,
                ))
            } else {
                let key = (from.to_string(), sync_id.clone(), updated_at_ms);
                if !s.playlist_chunks.contains_key(&key)
                    && s.playlist_chunks.len() >= MAX_CHUNK_BUFFERS
                {
                    if let Some(evict) = s.playlist_chunks.keys().next().cloned() {
                        s.playlist_chunks.remove(&evict);
                    }
                }
                let buf =
                    s.playlist_chunks.entry(key.clone()).or_insert_with(|| PlaylistChunkBuffer {
                        title: title.clone(),
                        description: description.clone(),
                        meta_updated_at_ms,
                        deleted_at_ms,
                        removed_tracks: Vec::new(),
                        chunks,
                        parts: BTreeMap::new(),
                    });
                if buf.chunks != chunks {
                    buf.parts.clear();
                    buf.chunks = chunks;
                }
                buf.meta_updated_at_ms = buf.meta_updated_at_ms.max(meta_updated_at_ms);
                buf.deleted_at_ms = buf.deleted_at_ms.max(deleted_at_ms);
                if chunk == 0 {
                    buf.title = title;
                    buf.description = description;
                    buf.removed_tracks = removed_tracks;
                } else {
                    if buf.title.is_empty() && !title.is_empty() {
                        buf.title = title;
                    }
                    if buf.description.is_empty() && !description.is_empty() {
                        buf.description = description;
                    }
                    if buf.removed_tracks.is_empty() && !removed_tracks.is_empty() {
                        buf.removed_tracks = removed_tracks;
                    }
                }
                buf.parts.insert(chunk, tracks);
                if buf.parts.len() == buf.chunks {
                    let done = s.playlist_chunks.remove(&key).unwrap();
                    let all_tracks = done.parts.into_values().flatten().collect::<Vec<Value>>();
                    Some((
                        done.title,
                        done.description,
                        done.meta_updated_at_ms,
                        done.deleted_at_ms,
                        done.removed_tracks,
                        all_tracks,
                    ))
                } else {
                    None
                }
            }
        };

        let Some((
            raw_title,
            description,
            meta_updated_at_ms,
            assembled_deleted_at_ms,
            removed_tracks,
            raw_tracks,
        )) = assembled
        else {
            return;
        };

        let (db_changed, relay_msgs, local_delta_msgs) = {
            let _held = self.sync();
            let mut ledger = load_ledger(&self.db);
            let mut local_delta = reconcile(&self.db, &mut ledger, now_ms());
            let flush_local = |db: &Db, ledger: &LibraryLedger, delta: &ReconcileDelta| {
                if delta.is_empty() {
                    Vec::new()
                } else {
                    build_delta_messages(db, &saved::list(db), ledger, delta)
                }
            };

            let clean_title = raw_title.trim();
            let final_title = if clean_title.is_empty() { "Synced playlist" } else { clean_title };
            let parsed_tracks: Vec<(String, i64, String, i64, String)> = raw_tracks
                .iter()
                .filter_map(|entry| {
                    let at_ms = entry.get("at_ms")?.as_i64().filter(|t| *t > 0)?;
                    let pos = entry.get("pos")?.as_str()?.trim();
                    if !frac_key_ok(pos) {
                        return None;
                    }
                    let pos_at_ms = entry
                        .get("pos_at_ms")
                        .and_then(Value::as_i64)
                        .filter(|t| *t > 0)
                        .unwrap_or(at_ms);
                    let song_val = entry.get("song")?;
                    let (id, json) = song_from_wire(song_val)?;
                    Some((id, at_ms, pos.to_string(), pos_at_ms, json))
                })
                .collect();

            let incoming = IncomingPlaylist {
                meta_updated_at_ms,
                meta_hash: if meta_updated_at_ms > 0 {
                    playlist_meta_hash(final_title, &description)
                } else {
                    String::new()
                },
                tracks: parsed_tracks,
                removed_tracks,
                deleted_at_ms: assembled_deleted_at_ms,
            };

            let local_meta = ledger.playlists.get(&sync_id).cloned().unwrap_or_default();
            let (mut merged, apply_meta, state_changed) =
                merge_playlist_state(&local_meta, &incoming);
            let local_unsynced_edit = local_delta.playlists.remove(&sync_id);

            if !state_changed {
                let mut out_local = flush_local(&self.db, &ledger, &local_delta);
                if local_unsynced_edit {
                    out_local.extend(build_playlist_messages_for(
                        &self.db,
                        &ledger,
                        &[sync_id.as_str()],
                    ));
                }
                (false, Vec::new(), out_local)
            } else if playlist_is_alive(&merged) {
                let existing_pl = local_meta.local_id.and_then(|lid| self.db.local_playlist(lid));
                let (next_title, next_desc) = if apply_meta || existing_pl.is_none() {
                    (final_title.to_string(), description.clone())
                } else {
                    let p = existing_pl.as_ref().unwrap();
                    (p.title.clone(), p.description.clone())
                };
                let mut song_map: HashMap<String, String> = HashMap::new();
                for (vid, _, _, _, json) in &incoming.tracks {
                    song_map.entry(vid.clone()).or_insert_with(|| json.clone());
                }
                if let Some(lid) = local_meta.local_id {
                    for (_, json, _) in self.db.local_playlist_tracks(lid) {
                        if let Ok(s) = serde_json::from_str::<innertube::SongItem>(&json) {
                            if video_id_ok(&s.video_id) {
                                // Prefer existing local song_json so local metadata isn't churned.
                                song_map.insert(s.video_id, json);
                            }
                        }
                    }
                }
                let ordered_ids = resolve_playlist_order(&merged.tracks);
                let ordered_songs: Vec<(String, String)> = ordered_ids
                    .into_iter()
                    .filter_map(|vid| {
                        let json = song_map.remove(&vid)?;
                        Some((vid, json))
                    })
                    .collect();
                let prev_ledger = ledger.clone();
                let now_s = (playlist_wire_updated_at(&merged) / 1000).max(1);
                let upserted = self.db.sync_upsert_local_playlist_with_ledger(
                    local_meta.local_id,
                    &next_title,
                    &next_desc,
                    &ordered_songs,
                    now_s,
                    LIBRARY_LEDGER,
                    |lid| {
                        merged.local_id = Some(lid);
                        ledger.playlists.insert(sync_id.clone(), merged.clone());
                        serde_json::to_string(&ledger).ok()
                    },
                );
                match upserted {
                    Ok(_) => {
                        let relay =
                            build_playlist_messages_for(&self.db, &ledger, &[sync_id.as_str()]);
                        (true, relay, flush_local(&self.db, &ledger, &local_delta))
                    }
                    Err(_) => {
                        (false, Vec::new(), flush_local(&self.db, &prev_ledger, &local_delta))
                    }
                }
            } else {
                merged.local_id = None;
                let prev_ledger = ledger.clone();
                ledger.playlists.insert(sync_id.clone(), merged);
                let applied = serde_json::to_string(&ledger).ok().and_then(|ledger_json| {
                    self.db
                        .sync_delete_local_playlist_with_ledger(
                            local_meta.local_id,
                            LIBRARY_LEDGER,
                            &ledger_json,
                        )
                        .ok()
                });
                match applied {
                    Some(removed) => {
                        let relay =
                            build_playlist_messages_for(&self.db, &ledger, &[sync_id.as_str()]);
                        (removed, relay, flush_local(&self.db, &ledger, &local_delta))
                    }
                    None => (false, Vec::new(), flush_local(&self.db, &prev_ledger, &local_delta)),
                }
            }
        };
        if db_changed {
            let _ = self.app.emit("link-sync-library", json!({}));
        }
        self.send_library_msgs_except(Some(from), &relay_msgs);
        self.send_library_msgs_except(None, &local_delta_msgs);
    }
}

#[cfg(test)]
mod tests {
    use std::collections::{BTreeMap, BTreeSet, VecDeque};

    use super::*;
    use crate::devicelink::sync::Heard;
    use listen_protocol::ClientMessage;

    fn make_session() -> (
        std::sync::Arc<LinkSession>,
        std::sync::Arc<std::sync::Mutex<Vec<String>>>,
        tokio::sync::mpsc::UnboundedReceiver<ClientMessage>,
    ) {
        struct Window(std::sync::Arc<std::sync::Mutex<Vec<String>>>);
        impl crate::host::Frontend for Window {
            fn emit_json(&self, event: &str, _: String) {
                self.0.lock().unwrap().push(event.into());
            }
        }
        let events = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
        let db = std::sync::Arc::new(Db::open(std::path::Path::new(":memory:")).unwrap());
        let (link, _) = LinkSession::new(crate::host::App::new(Window(events.clone())), db);
        let (tx, rx) = tokio::sync::mpsc::unbounded_channel();
        {
            let mut inner = link.lock();
            inner.joined = true;
            inner.outbound = Some(tx);
            inner.room.users = vec!["phoneA", "phoneB"]
                .into_iter()
                .map(|id| {
                    serde_json::from_value(json!({
                        "user_id": id,
                        "username": id,
                        "is_host": false,
                        "is_connected": true,
                    }))
                    .unwrap()
                })
                .collect();
        }
        (link, events, rx)
    }

    fn drain_sync(
        rx: &mut tokio::sync::mpsc::UnboundedReceiver<ClientMessage>,
    ) -> Vec<(String, Value)> {
        std::iter::from_fn(|| rx.try_recv().ok())
            .filter_map(|m| match m {
                ClientMessage::Remote { action, to: Some(to) } => Some((to, action)),
                _ => None,
            })
            .collect()
    }

    fn card(kind: &str, id: &str, title: &str, thumb: Option<&str>) -> BrowseItem {
        serde_json::from_value(json!({
            "kind": kind, "id": id, "title": title, "thumbnail": thumb,
        }))
        .unwrap()
    }

    #[test]
    fn bilateral_gating_between_pairs() {
        let (link, events, mut rx) = make_session();
        link.sync_set_library_sharing("phoneA", true);
        link.on_sync("phoneA", &json!({ "kind": "sync_hello", "v": 1, "library": true }));
        link.on_sync("phoneB", &json!({ "kind": "sync_hello", "v": 1, "library": false }));
        drain_sync(&mut rx);

        assert!(saved::set(&link.db, &card("album", "MPREb_1", "Alb 1", None), true));
        link.sync_library_changed();
        let sent = drain_sync(&mut rx);
        assert!(sent.iter().any(|(to, a)| to == "phoneA" && a["kind"] == "sync_library_items"));
        assert!(!sent.iter().any(|(to, _)| to == "phoneB"));

        link.on_sync(
            "phoneB",
            &json!({
                "kind": "sync_library_items",
                "items": [{ "kind": "album", "id": "MPREb_B", "title": "From B", "at_ms": 5000 }],
                "removed": [],
            }),
        );
        assert!(saved::list(&link.db).iter().all(|i| i.id != "MPREb_B"));

        link.on_sync(
            "phoneA",
            &json!({
                "kind": "sync_library_items",
                "items": [{ "kind": "album", "id": "MPREb_A", "title": "From A", "at_ms": 5000 }],
                "removed": [],
            }),
        );
        assert!(saved::list(&link.db).iter().any(|i| i.id == "MPREb_A"));
        assert!(events.lock().unwrap().iter().any(|e| e == "link-sync-library"));

        link.on_sync("phoneB", &json!({ "kind": "sync_hello", "v": 1, "library": true }));
        let sent = drain_sync(&mut rx);
        assert!(!sent.iter().any(|(to, a)| to == "phoneB" && a["kind"] == "sync_library_items"));
        let _ = Heard { history: false, searches: false, theme: false, library: false };
    }

    #[test]
    fn saved_items_normalize_vl_filter_images_and_respect_tombstones() {
        let (link, _, _) = make_session();
        link.sync_set_library_sharing("phoneA", true);

        assert!(saved::set(&link.db, &card("playlist", "VLPL123", "My PL", None), true));
        let base = now_ms() + 10_000;
        link.receive_library_items(
            "phoneA",
            &json!({
                "kind": "sync_library_items",
                "items": [{
                    "kind": "album",
                    "id": "MPREb_bad_img",
                    "title": "Bad Img",
                    "thumbnail": "https://evil.example/x.jpg",
                    "at_ms": base,
                }],
                "removed": [{ "kind": "playlist", "id": "PL123", "at_ms": base + 1000 }],
            }),
        );
        let list = saved::list(&link.db);
        assert!(list.iter().all(|i| canonical_id(i.kind, &i.id) != "PL123"));
        let alb = list.iter().find(|i| i.id == "MPREb_bad_img").unwrap();
        assert_eq!(alb.thumbnail, None, "non-google cover dropped");

        link.receive_library_items(
            "phoneA",
            &json!({
                "kind": "sync_library_items",
                "items": [{
                    "kind": "playlist",
                    "id": "PL123",
                    "title": "Old",
                    "at_ms": base + 500,
                }],
                "removed": [],
            }),
        );
        assert!(saved::list(&link.db).iter().all(|i| canonical_id(i.kind, &i.id) != "PL123"));

        link.receive_library_items(
            "phoneA",
            &json!({
                "kind": "sync_library_items",
                "items": [{
                    "kind": "playlist",
                    "id": "PL123",
                    "title": "Back",
                    "at_ms": base + 2000,
                }],
                "removed": [],
            }),
        );
        assert!(saved::list(&link.db).iter().any(|i| canonical_id(i.kind, &i.id) == "PL123"));
    }

    #[test]
    fn offline_remove_and_add_different_and_same_albums() {
        let (link, _, _) = make_session();
        link.sync_set_library_sharing("phoneA", true);

        assert!(saved::set(&link.db, &card("album", "MPREb_X", "Album X", None), true));
        link.seed_library();
        let seeded_ts = *load_ledger(&link.db).items.get("album:MPREb_X").unwrap();
        assert!(seeded_ts > 1, "new save must be seeded with current epoch, got {seeded_ts}");

        assert!(saved::set(&link.db, &card("album", "MPREb_Y", "Album Y", None), true));
        let t_add_y = now_ms() + 5_000;
        let mut ledger = load_ledger(&link.db);
        reconcile(&link.db, &mut ledger, t_add_y);
        assert_eq!(ledger.items.get("album:MPREb_Y").copied(), Some(t_add_y));

        let t_rm_x = t_add_y - 1_000;
        link.receive_library_items(
            "phoneA",
            &json!({
                "kind": "sync_library_items",
                "items": [],
                "removed": [{ "kind": "album", "id": "MPREb_X", "at_ms": t_rm_x }],
            }),
        );
        let list = saved::list(&link.db);
        assert!(list.iter().all(|i| i.id != "MPREb_X"));
        assert!(list.iter().any(|i| i.id == "MPREb_Y"));

        link.receive_library_items(
            "phoneA",
            &json!({
                "kind": "sync_library_items",
                "items": [],
                "removed": [{ "kind": "album", "id": "MPREb_Y", "at_ms": t_add_y - 500 }],
            }),
        );
        assert!(saved::list(&link.db).iter().any(|i| i.id == "MPREb_Y"));

        link.receive_library_items(
            "phoneA",
            &json!({
                "kind": "sync_library_items",
                "items": [],
                "removed": [{ "kind": "album", "id": "MPREb_Y", "at_ms": t_add_y }],
            }),
        );
        assert!(saved::list(&link.db).iter().any(|i| i.id == "MPREb_Y"));

        link.receive_library_items(
            "phoneA",
            &json!({
                "kind": "sync_library_items",
                "items": [],
                "removed": [{ "kind": "album", "id": "MPREb_Y", "at_ms": t_add_y + 1 }],
            }),
        );
        assert!(saved::list(&link.db).iter().all(|i| i.id != "MPREb_Y"));
    }

    #[test]
    fn incoming_library_merge_relays_to_other_enabled_peers() {
        let (link, _, mut rx) = make_session();
        {
            let mut inner = link.lock();
            inner.room.users.push(
                serde_json::from_value(json!({
                    "user_id": "phoneC",
                    "username": "phoneC",
                    "is_host": false,
                    "is_connected": true,
                }))
                .unwrap(),
            );
        }
        link.sync_set_library_sharing("phoneA", true);
        link.sync_set_library_sharing("phoneC", true);
        link.on_sync("phoneA", &json!({ "kind": "sync_hello", "v": 1, "library": true }));
        link.on_sync("phoneB", &json!({ "kind": "sync_hello", "v": 1, "library": true }));
        link.on_sync("phoneC", &json!({ "kind": "sync_hello", "v": 1, "library": true }));
        drain_sync(&mut rx);

        let ts = now_ms() + 10_000;
        link.on_sync(
            "phoneA",
            &json!({
                "kind": "sync_library_items",
                "items": [{ "kind": "album", "id": "MPREb_R", "title": "Relay", "at_ms": ts }],
                "removed": [],
            }),
        );
        let sent = drain_sync(&mut rx);
        assert!(sent.iter().any(|(to, a)| to == "phoneC" && a["kind"] == "sync_library_items"));
        assert!(!sent.iter().any(|(to, _)| to == "phoneA"));
        assert!(!sent.iter().any(|(to, _)| to == "phoneB"));
    }

    struct XorShift64(u64);

    impl XorShift64 {
        fn next(&mut self) -> u64 {
            let mut x = self.0;
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            self.0 = x;
            x
        }

        fn range(&mut self, n: usize) -> usize {
            (self.next() as usize) % n
        }

        fn signed(&mut self, bound: i64) -> i64 {
            let span = (bound as u64) * 2 + 1;
            (self.next() % span) as i64 - bound
        }
    }

    struct PeerNode {
        id: &'static str,
        link: std::sync::Arc<LinkSession>,
        rx: tokio::sync::mpsc::UnboundedReceiver<ClientMessage>,
        online: bool,
    }

    struct Mesh {
        peers: Vec<PeerNode>,
        queue: VecDeque<(String, String, Value)>,
    }

    impl Mesh {
        fn new(ids: &[&'static str]) -> Self {
            struct Noop;
            impl crate::host::Frontend for Noop {
                fn emit_json(&self, _: &str, _: String) {}
            }
            let mut peers = Vec::new();
            for &id in ids {
                let db = std::sync::Arc::new(Db::open(std::path::Path::new(":memory:")).unwrap());
                let (link, _) = LinkSession::new(crate::host::App::new(Noop), db);
                let (tx, mut rx) = tokio::sync::mpsc::unbounded_channel();
                {
                    let mut inner = link.lock();
                    inner.joined = true;
                    inner.outbound = Some(tx);
                    inner.room.users = ids
                        .iter()
                        .filter(|&&other| other != id)
                        .map(|&other| {
                            serde_json::from_value(json!({
                                "user_id": other,
                                "username": other,
                                "is_host": false,
                                "is_connected": false,
                            }))
                            .unwrap()
                        })
                        .collect();
                }
                for &other in ids {
                    if other != id {
                        link.sync_set_library_sharing(other, true);
                    }
                }
                while rx.try_recv().is_ok() {}
                peers.push(PeerNode { id, link, rx, online: false });
            }
            Self { peers, queue: VecDeque::new() }
        }

        fn peer(&self, id: &str) -> &PeerNode {
            self.peers.iter().find(|p| p.id == id).unwrap()
        }

        fn collect_outbound(&mut self) {
            for p in &mut self.peers {
                while let Ok(msg) = p.rx.try_recv() {
                    if !p.online {
                        continue;
                    }
                    if let ClientMessage::Remote { action, to: Some(to) } = msg {
                        self.queue.push_back((p.id.to_string(), to, action));
                    }
                }
            }
        }

        fn set_online(&mut self, id: &str, online: bool) {
            let idx = self.peers.iter().position(|p| p.id == id).unwrap();
            let was = self.peers[idx].online;
            self.peers[idx].online = online;
            let others_online: Vec<String> =
                self.peers.iter().filter(|p| p.id != id && p.online).map(|p| p.id.into()).collect();
            {
                let mut inner = self.peers[idx].link.lock();
                inner.joined = online;
                for u in &mut inner.room.users {
                    u.is_connected = online && others_online.contains(&u.user_id);
                }
            }
            if !online && was {
                self.peers[idx].link.sync().playlist_chunks.clear();
                self.peers[idx].link.sync_rejoined();
                for other in &others_online {
                    let other_peer = self.peer(other);
                    {
                        let mut inner = other_peer.link.lock();
                        for u in &mut inner.room.users {
                            if u.user_id == id {
                                u.is_connected = false;
                            }
                        }
                    }
                    other_peer.link.sync_peer_offline(id);
                }
                self.queue.retain(|(from, to, _)| from != id && to != id);
            } else if online && !was {
                for other in &others_online {
                    let other_peer = self.peer(other);
                    {
                        let mut inner = other_peer.link.lock();
                        for u in &mut inner.room.users {
                            if u.user_id == id {
                                u.is_connected = true;
                            }
                        }
                    }
                    self.peers[idx].link.sync_hello(other, true);
                }
                self.collect_outbound();
            }
        }

        fn connect_all_and_hello(&mut self) {
            let ids: Vec<&'static str> = self.peers.iter().map(|p| p.id).collect();
            for &id in &ids {
                self.set_online(id, true);
            }
            for &from in &ids {
                for &to in &ids {
                    if from != to {
                        self.peer(from).link.sync_hello(to, false);
                    }
                }
            }
            self.collect_outbound();
        }

        fn drain_ordered(&mut self, max_steps: usize) -> usize {
            let mut steps = 0;
            self.collect_outbound();
            while let Some((from, to, action)) = self.queue.pop_front() {
                assert!(steps < max_steps, "non-terminating sync loop after {steps} steps");
                steps += 1;
                let target = self.peer(&to);
                if target.online && self.peer(&from).online {
                    target.link.on_sync(&from, &action);
                }
                self.collect_outbound();
            }
            steps
        }

        fn drain_shuffled(&mut self, rng: &mut XorShift64, dup_pct: usize, max_steps: usize) {
            let mut steps = 0;
            self.collect_outbound();
            while !self.queue.is_empty() {
                assert!(steps < max_steps, "non-terminating shuffled sync after {steps} steps");
                let idx = rng.range(self.queue.len());
                let (from, to, action) = self.queue.remove(idx).unwrap();
                steps += 1;
                let target = self.peer(&to);
                if target.online && self.peer(&from).online {
                    target.link.on_sync(&from, &action);
                    if rng.range(100) < dup_pct {
                        target.link.on_sync(&from, &action);
                    }
                }
                self.collect_outbound();
            }
        }
    }

    fn canonical_saved_set(db: &Db) -> BTreeSet<(String, String)> {
        saved::list(db)
            .into_iter()
            .map(|i| (i.kind.to_string(), canonical_id(i.kind, &i.id)))
            .collect()
    }

    fn ledger_items_btree(db: &Db) -> BTreeMap<String, i64> {
        load_ledger(db).items.into_iter().collect()
    }

    fn ledger_removed_btree(db: &Db) -> BTreeMap<String, i64> {
        load_ledger(db).removed.into_iter().collect()
    }

    #[derive(Debug, PartialEq, Eq)]
    struct PlaylistState {
        alive: bool,
        meta_updated_at_ms: i64,
        deleted_at_ms: i64,
        title: String,
        description: String,
        shareable_ids: Vec<String>,
        tracks: BTreeMap<String, TrackMeta>,
        removed_tracks: BTreeMap<String, i64>,
    }

    fn playlist_state_map(db: &Db) -> BTreeMap<String, PlaylistState> {
        let ledger = load_ledger(db);
        let mut out = BTreeMap::new();
        for (sid, meta) in ledger.playlists {
            if playlist_is_alive(&meta) {
                let lid = meta.local_id.expect("alive ledger entry must have local_id");
                let p = db.local_playlist(lid).expect("ledger local_id must exist");
                let ids: Vec<String> = db
                    .local_playlist_tracks(lid)
                    .into_iter()
                    .filter_map(|(_, j, _)| {
                        let s: innertube::SongItem = serde_json::from_str(&j).ok()?;
                        video_id_ok(&s.video_id).then_some(s.video_id)
                    })
                    .collect();
                out.insert(
                    sid,
                    PlaylistState {
                        alive: true,
                        meta_updated_at_ms: meta.meta_updated_at_ms,
                        deleted_at_ms: meta.deleted_at_ms,
                        title: p.title,
                        description: p.description,
                        shareable_ids: ids,
                        tracks: meta.tracks.into_iter().collect(),
                        removed_tracks: meta.removed_tracks.into_iter().collect(),
                    },
                );
            } else {
                out.insert(
                    sid,
                    PlaylistState {
                        alive: false,
                        meta_updated_at_ms: meta.meta_updated_at_ms,
                        deleted_at_ms: meta.deleted_at_ms,
                        title: String::new(),
                        description: String::new(),
                        shareable_ids: Vec::new(),
                        tracks: BTreeMap::new(),
                        removed_tracks: meta.removed_tracks.into_iter().collect(),
                    },
                );
            }
        }
        out
    }

    fn assert_peers_converged(mesh: &Mesh) {
        let ref_db = &mesh.peers[0].link.db;
        let ref_saved = canonical_saved_set(ref_db);
        let ref_items = ledger_items_btree(ref_db);
        let ref_rem = ledger_removed_btree(ref_db);
        let ref_pls = playlist_state_map(ref_db);
        for p in &mesh.peers[1..] {
            assert_eq!(canonical_saved_set(&p.link.db), ref_saved, "saved mismatch on {}", p.id);
            assert_eq!(ledger_items_btree(&p.link.db), ref_items, "items mismatch on {}", p.id);
            assert_eq!(ledger_removed_btree(&p.link.db), ref_rem, "removed mismatch on {}", p.id);
            assert_eq!(playlist_state_map(&p.link.db), ref_pls, "playlists mismatch on {}", p.id);
        }
    }

    fn set_offline_state(db: &Db, t: i64, adds: &[(&str, &str)], removes: &[(&str, &str)]) {
        for &(kind, id) in adds {
            assert!(saved::set(db, &card(kind, id, id, None), true));
        }
        for &(kind, id) in removes {
            saved::set(db, &card(kind, id, id, None), false);
        }
        let mut ledger = load_ledger(db);
        reconcile(db, &mut ledger, t);
    }

    #[test]
    fn simultaneous_start_different_and_same_album_all_orderings() {
        let modes = ["phone_first", "desktop_first", "interleaved", "duplicated"];
        let base = now_ms() + 100_000;

        let cases: &[(&str, i64, i64, bool, bool, bool, bool)] = &[
            ("diff_add_after_rm", base + 1000, base + 2000, true, false, false, true),
            ("diff_add_before_rm", base + 2000, base + 1000, true, false, false, true),
            ("same_add_after_rm", base + 1000, base + 2000, false, false, true, false),
            ("same_rm_after_add", base + 2000, base + 1000, false, false, false, false),
            ("same_exact_tie", base + 2000, base + 2000, false, false, true, false),
            ("same_seeded_untouched_comp", base + 1000, base, false, true, false, false),
        ];

        for &(label, t_rm, t_add, diff_album, seed_both, expect_x, expect_y) in cases {
            for mode in modes {
                let mut mesh = Mesh::new(&["desktop", "phone"]);
                let d_db = mesh.peer("desktop").link.db.clone();
                let p_db = mesh.peer("phone").link.db.clone();

                set_offline_state(&d_db, base, &[("album", "MPREb_X")], &[]);
                set_offline_state(&p_db, base, &[("album", "MPREb_X")], &[]);

                set_offline_state(&p_db, t_rm, &[], &[("album", "MPREb_X")]);
                if diff_album {
                    set_offline_state(&d_db, t_add, &[("album", "MPREb_Y")], &[]);
                } else if !seed_both {
                    let rm_before = (base + 1).min(t_add - 1);
                    set_offline_state(&d_db, rm_before, &[], &[("album", "MPREb_X")]);
                    set_offline_state(&d_db, t_add, &[("album", "MPREb_X")], &[]);
                }

                mesh.connect_all_and_hello();
                match mode {
                    "phone_first" => {
                        mesh.queue
                            .make_contiguous()
                            .sort_by_key(|(f, _, _)| if f == "phone" { 0 } else { 1 });
                        mesh.drain_ordered(200);
                    }
                    "desktop_first" => {
                        mesh.queue.make_contiguous().sort_by_key(|(f, _, _)| {
                            if f == "desktop" {
                                0
                            } else {
                                1
                            }
                        });
                        mesh.drain_ordered(200);
                    }
                    "interleaved" => {
                        let mut rng = XorShift64(0xdead_beef_cafe_1234);
                        mesh.drain_shuffled(&mut rng, 0, 200);
                    }
                    "duplicated" => {
                        let mut rng = XorShift64(0x1234_5678_9abc_def0);
                        mesh.drain_shuffled(&mut rng, 80, 400);
                    }
                    _ => unreachable!(),
                }

                assert_peers_converged(&mesh);
                let got = canonical_saved_set(&d_db);
                assert_eq!(
                    got.contains(&("album".into(), "MPREb_X".into())),
                    expect_x,
                    "{label}/{mode}: wrong X state: {got:?}"
                );
                assert_eq!(
                    got.contains(&("album".into(), "MPREb_Y".into())),
                    expect_y,
                    "{label}/{mode}: wrong Y state: {got:?}"
                );
            }
        }
    }

    #[test]
    fn concurrent_local_edit_not_swallowed_by_incoming_sync_or_hello() {
        {
            let (link, _, mut rx) = make_session();
            link.sync_set_library_sharing("phoneA", true);
            link.on_sync("phoneA", &json!({ "kind": "sync_hello", "v": 1, "library": true }));
            drain_sync(&mut rx);

            assert!(saved::set(&link.db, &card("album", "MPREb_LOCAL", "Local", None), true));
            let older = 1;
            link.receive_library_items(
                "phoneA",
                &json!({
                    "kind": "sync_library_items",
                    "items": [],
                    "removed": [{ "kind": "album", "id": "MPREb_LOCAL", "at_ms": older }],
                }),
            );
            let sent = drain_sync(&mut rx);
            assert!(
                sent.iter().any(|(to, a)| {
                    to == "phoneA"
                        && a["kind"] == "sync_library_items"
                        && a["items"]
                            .as_array()
                            .is_some_and(|arr| arr.iter().any(|i| i["id"] == "MPREb_LOCAL"))
                }),
                "phoneA must receive local item instead of having delta swallowed: {sent:?}"
            );
        }

        {
            let (link, _, mut rx) = make_session();
            link.sync_set_library_sharing("phoneA", true);
            link.on_sync("phoneA", &json!({ "kind": "sync_hello", "v": 1, "library": true }));
            drain_sync(&mut rx);

            let lid = link.db.create_local_playlist("Mine", 10).unwrap();
            link.seed_library();
            let sid = load_ledger(&link.db).playlists.keys().next().unwrap().clone();
            link.db.edit_local_playlist(lid, Some("Mine Edited"), Some("local desc"), 20).unwrap();

            link.receive_library_playlist(
                "phoneA",
                &json!({
                    "kind": "sync_library_playlist",
                    "sync_id": sid,
                    "title": "Stale",
                    "description": "",
                    "meta_updated_at_ms": 1,
                    "updated_at_ms": 1,
                    "deleted_at_ms": 0,
                    "chunk": 0,
                    "chunks": 1,
                    "tracks": [],
                    "removed_tracks": [],
                }),
            );
            let sent = drain_sync(&mut rx);
            assert!(
                sent.iter().any(|(to, a)| {
                    to == "phoneA"
                        && a["kind"] == "sync_library_playlist"
                        && a["sync_id"] == sid
                        && a["title"] == "Mine Edited"
                }),
                "rejected incoming playlist must not swallow local edit: {sent:?}"
            );

            link.db.edit_local_playlist(lid, Some("Mine v2"), None, 30).unwrap();
            link.receive_library_playlist(
                "phoneA",
                &json!({
                    "kind": "sync_library_playlist",
                    "sync_id": "other-pl-uuid",
                    "title": "Other",
                    "description": "",
                    "meta_updated_at_ms": now_ms() + 10_000,
                    "updated_at_ms": now_ms() + 10_000,
                    "deleted_at_ms": 0,
                    "chunk": 0,
                    "chunks": 1,
                    "tracks": [],
                    "removed_tracks": [],
                }),
            );
            let sent = drain_sync(&mut rx);
            assert!(
                sent.iter().any(|(to, a)| {
                    to == "phoneA"
                        && a["kind"] == "sync_library_playlist"
                        && a["sync_id"] == sid
                        && a["title"] == "Mine v2"
                }),
                "accepted incoming other playlist must not swallow local edit: {sent:?}"
            );
        }

        {
            let (link, _, mut rx) = make_session();
            link.sync_set_library_sharing("phoneA", true);
            link.sync_set_library_sharing("phoneB", true);
            link.on_sync("phoneA", &json!({ "kind": "sync_hello", "v": 1, "library": true }));
            link.on_sync("phoneB", &json!({ "kind": "sync_hello", "v": 1, "library": true }));
            drain_sync(&mut rx);

            assert!(saved::set(&link.db, &card("album", "MPREb_SEND", "Send", None), true));
            link.send_library("phoneA");
            let sent = drain_sync(&mut rx);
            assert!(
                sent.iter().any(|(to, a)| {
                    to == "phoneB"
                        && a["kind"] == "sync_library_items"
                        && a["items"]
                            .as_array()
                            .is_some_and(|arr| arr.iter().any(|i| i["id"] == "MPREb_SEND"))
                }),
                "phoneB must receive local delta reconciled during send_library(phoneA): {sent:?}"
            );
        }
    }

    #[test]
    fn multithreaded_sqlite_and_link_session_hammer() {
        let (link, _, _rx) = make_session();
        link.sync_set_library_sharing("phoneA", true);
        link.on_sync("phoneA", &json!({ "kind": "sync_hello", "v": 1, "library": true }));
        let barrier = std::sync::Arc::new(std::sync::Barrier::new(4));

        let t1 = {
            let link = link.clone();
            let barrier = barrier.clone();
            std::thread::spawn(move || {
                barrier.wait();
                for i in 0..150usize {
                    let id = match i % 3 {
                        0 => format!("MPREb_T{}", i % 10),
                        1 => format!("VLPL_T{}", i % 10),
                        _ => format!("PL_T{}", i % 10),
                    };
                    let kind = if i % 3 == 0 { "album" } else { "playlist" };
                    let save = i % 2 == 0;
                    saved::set(&link.db, &card(kind, &id, &id, None), save);
                    link.sync_library_changed();
                }
            })
        };

        let t2 = {
            let link = link.clone();
            let barrier = barrier.clone();
            std::thread::spawn(move || {
                barrier.wait();
                let base = now_ms();
                for i in 0..150i64 {
                    let id = if i % 2 == 0 {
                        format!("MPREb_T{}", i % 10)
                    } else {
                        format!("MPREb_R{}", i % 8)
                    };
                    let msg = if i % 3 == 0 {
                        json!({
                            "kind": "sync_library_items",
                            "items": [],
                            "removed": [{ "kind": "album", "id": id, "at_ms": base + i }],
                        })
                    } else {
                        json!({
                            "kind": "sync_library_items",
                            "items": [{ "kind": "album", "id": id, "title": id, "at_ms": base + i }],
                            "removed": [],
                        })
                    };
                    link.on_sync("phoneA", &msg);
                }
            })
        };

        let t3 = {
            let link = link.clone();
            let barrier = barrier.clone();
            std::thread::spawn(move || {
                barrier.wait();
                let mut created = Vec::new();
                for i in 0..120i64 {
                    match i % 4 {
                        0 => {
                            if let Ok(lid) = link.db.create_local_playlist(&format!("L{i}"), i + 1)
                            {
                                created.push(lid);
                            }
                        }
                        1 => {
                            if let Some(&lid) = created.last() {
                                let vid = format!("vid_{}", i % 5);
                                let j = json!({ "video_id": vid, "title": "Song", "artists": "" })
                                    .to_string();
                                let _ = link.db.add_local_playlist_tracks(lid, &[(vid, j)], i + 1);
                            }
                        }
                        2 => {
                            if let Some(&lid) = created.last() {
                                let _ = link.db.edit_local_playlist(
                                    lid,
                                    Some(&format!("E{i}")),
                                    Some("d"),
                                    i + 1,
                                );
                            }
                        }
                        _ => {
                            if created.len() > 2 {
                                let lid = created.remove(0);
                                let _ = link.db.delete_local_playlist(lid);
                            }
                        }
                    }
                    link.sync_library_changed();
                }
            })
        };

        let t4 = {
            let link = link.clone();
            let barrier = barrier.clone();
            std::thread::spawn(move || {
                barrier.wait();
                let base = now_ms();
                for i in 0..120i64 {
                    let sid = format!("hammer-pl-{}", i % 6);
                    let ts = base + i;
                    if i % 5 == 0 {
                        link.on_sync(
                            "phoneA",
                            &json!({
                                "kind": "sync_library_playlist",
                                "sync_id": sid,
                                "title": format!("Mix {i}"),
                                "description": "partial",
                                "meta_updated_at_ms": ts,
                                "updated_at_ms": ts,
                                "deleted_at_ms": 0,
                                "chunk": 0,
                                "chunks": 2,
                                "tracks": [{ "at_ms": ts, "pos": "V", "pos_at_ms": ts, "song": { "id": "vid_p", "title": "P", "artists": [], "duration_s": 10, "video": false } }],
                                "removed_tracks": [],
                            }),
                        );
                        link.sync_peer_offline("phoneA");
                    } else if i % 7 == 0 {
                        link.on_sync(
                            "phoneA",
                            &json!({
                                "kind": "sync_library_playlist",
                                "sync_id": sid,
                                "title": "",
                                "description": "",
                                "meta_updated_at_ms": 0,
                                "updated_at_ms": ts + 1,
                                "deleted_at_ms": ts + 1,
                                "chunk": 0,
                                "chunks": 1,
                                "tracks": [],
                                "removed_tracks": [],
                            }),
                        );
                    } else {
                        let vid = format!("vid_{}", i % 5);
                        let pos = frac_keys_n(None, None, 5)[(i % 5) as usize].clone();
                        link.on_sync(
                            "phoneA",
                            &json!({
                                "kind": "sync_library_playlist",
                                "sync_id": sid,
                                "title": format!("Mix {i}"),
                                "description": "ok",
                                "meta_updated_at_ms": ts,
                                "updated_at_ms": ts,
                                "deleted_at_ms": 0,
                                "chunk": 0,
                                "chunks": 1,
                                "tracks": [{ "at_ms": ts, "pos": pos, "pos_at_ms": ts, "song": { "id": vid, "title": "S", "artists": [], "duration_s": 60, "video": false } }],
                                "removed_tracks": [],
                            }),
                        );
                    }
                }
            })
        };

        t1.join().unwrap();
        t2.join().unwrap();
        t3.join().unwrap();
        t4.join().unwrap();

        link.sync_library_changed();
        let list = saved::list(&link.db);
        let ledger = load_ledger(&link.db);
        let mut seen = HashSet::new();
        for item in &list {
            let key = item_key(item.kind, &item.id);
            assert!(seen.insert(key.clone()), "duplicate canonical key in native_saved: {key}");
            assert!(ledger.items.contains_key(&key), "missing ledger.items entry for {key}");
            assert!(!ledger.removed.contains_key(&key), "key in both saved and removed: {key}");
        }
        for (sid, meta) in &ledger.playlists {
            if let Some(lid) = meta.local_id {
                assert!(
                    link.db.local_playlist(lid).is_some(),
                    "dangling local_id {lid} for sync_id {sid}"
                );
            }
        }

        let (peer, _, mut peer_rx) = make_session();
        peer.sync_set_library_sharing("desktop", true);
        let msgs = {
            let _held = link.sync();
            let ledger = load_ledger(&link.db);
            let mut out = build_item_messages_from(&saved::list(&link.db), &ledger, None, None);
            out.extend(build_playlist_messages(&link.db, &ledger));
            out
        };
        for m in msgs {
            peer.on_sync("desktop", &m);
        }
        let _ = drain_sync(&mut peer_rx);
        assert_eq!(canonical_saved_set(&peer.db), canonical_saved_set(&link.db));
        assert_eq!(ledger_items_btree(&peer.db), ledger_items_btree(&link.db));
        assert_eq!(ledger_removed_btree(&peer.db), ledger_removed_btree(&link.db));
        assert_eq!(playlist_state_map(&peer.db), playlist_state_map(&link.db));
    }

    #[test]
    fn playlist_concurrent_adds_rename_remove_reorder_and_delete_resurrect() {
        let base = now_ms() + 100_000;
        let song = |vid: &str| {
            (vid.to_string(), json!({ "video_id": vid, "title": vid, "artists": "" }).to_string())
        };
        let sync_two = |mesh: &mut Mesh| {
            mesh.connect_all_and_hello();
            let mut rng = XorShift64(0x5017_c0de_1234_5678);
            mesh.drain_shuffled(&mut rng, 40, 500);
            assert_eq!(mesh.drain_ordered(100), 0, "expected quiescence");
            assert_peers_converged(mesh);
        };
        let shareable_ids = |db: &Db, sid: &str| -> Vec<String> {
            playlist_state_map(db).get(sid).unwrap().shareable_ids.clone()
        };

        // 1. Offline concurrent adds: Phone adds S3@T1, Desktop adds S4@T2 -> BOTH kept!
        {
            let mut mesh = Mesh::new(&["desktop", "phone"]);
            let d_db = mesh.peer("desktop").link.db.clone();
            let p_db = mesh.peer("phone").link.db.clone();

            let d_lid = d_db.create_local_playlist("Shared", 1).unwrap();
            d_db.add_local_playlist_tracks(d_lid, &[song("S1"), song("S2")], 1).unwrap();
            let mut d_ledger = load_ledger(&d_db);
            reconcile(&d_db, &mut d_ledger, base);
            let sid = d_ledger.playlists.keys().next().unwrap().clone();
            sync_two(&mut mesh);
            let p_lid = load_ledger(&p_db).playlists[&sid].local_id.unwrap();

            // Go offline and mutate both sides.
            mesh.set_online("desktop", false);
            mesh.set_online("phone", false);
            p_db.add_local_playlist_tracks(p_lid, &[song("S3")], 2).unwrap();
            let mut p_ledger = load_ledger(&p_db);
            reconcile(&p_db, &mut p_ledger, base + 1000);
            d_db.add_local_playlist_tracks(d_lid, &[song("S4")], 3).unwrap();
            let mut d_ledger = load_ledger(&d_db);
            reconcile(&d_db, &mut d_ledger, base + 2000);

            sync_two(&mut mesh);
            assert_eq!(shareable_ids(&d_db, &sid), vec!["S1", "S2", "S3", "S4"]);

            // 2. Rename on Phone@T4 + add S5 on Desktop@T3 -> new title AND S5 kept!
            mesh.set_online("desktop", false);
            mesh.set_online("phone", false);
            d_db.add_local_playlist_tracks(d_lid, &[song("S5")], 4).unwrap();
            reconcile(&d_db, &mut load_ledger(&d_db), base + 3000);
            p_db.edit_local_playlist(p_lid, Some("Renamed"), Some("New Desc"), 5).unwrap();
            reconcile(&p_db, &mut load_ledger(&p_db), base + 4000);
            sync_two(&mut mesh);
            let st = &playlist_state_map(&d_db)[&sid];
            assert_eq!(st.title, "Renamed");
            assert_eq!(st.description, "New Desc");
            assert_eq!(st.shareable_ids, vec!["S1", "S2", "S3", "S4", "S5"]);

            // 3. Phone removes S1@T5, Desktop adds S6@T6 -> S1 gone, S6 kept!
            mesh.set_online("desktop", false);
            mesh.set_online("phone", false);
            let s1_row = p_db.local_playlist_row_for_video(p_lid, "S1").unwrap();
            p_db.remove_local_playlist_tracks(p_lid, &[s1_row], 6).unwrap();
            reconcile(&p_db, &mut load_ledger(&p_db), base + 5000);
            d_db.add_local_playlist_tracks(d_lid, &[song("S6")], 7).unwrap();
            reconcile(&d_db, &mut load_ledger(&d_db), base + 6000);
            sync_two(&mut mesh);
            assert_eq!(shareable_ids(&d_db, &sid), vec!["S2", "S3", "S4", "S5", "S6"]);

            // 4. Explicit reorder on Phone [S3, S2, S4, S5, S6]@T7 + Desktop appends S7@T8.
            mesh.set_online("desktop", false);
            mesh.set_online("phone", false);
            let rows_by_vid = |db: &Db, lid: i64| -> Vec<i64> {
                ["S3", "S2", "S4", "S5", "S6"]
                    .iter()
                    .map(|v| db.local_playlist_row_for_video(lid, v).unwrap())
                    .collect()
            };
            p_db.order_local_playlist(p_lid, &rows_by_vid(&p_db, p_lid), 8).unwrap();
            reconcile(&p_db, &mut load_ledger(&p_db), base + 7000);
            d_db.add_local_playlist_tracks(d_lid, &[song("S7")], 9).unwrap();
            reconcile(&d_db, &mut load_ledger(&d_db), base + 8000);
            sync_two(&mut mesh);
            assert_eq!(shareable_ids(&d_db, &sid), vec!["S3", "S2", "S4", "S5", "S6", "S7"]);

            // 5. Phone deletes playlist@T9, Desktop adds S8@T10 -> stays alive with S8!
            mesh.set_online("desktop", false);
            mesh.set_online("phone", false);
            p_db.delete_local_playlist(p_lid).unwrap();
            reconcile(&p_db, &mut load_ledger(&p_db), base + 9000);
            d_db.add_local_playlist_tracks(d_lid, &[song("S8")], 10).unwrap();
            reconcile(&d_db, &mut load_ledger(&d_db), base + 10_000);
            sync_two(&mut mesh);
            assert!(playlist_state_map(&d_db)[&sid].alive);
            assert!(playlist_state_map(&p_db)[&sid].alive);
            assert!(shareable_ids(&d_db, &sid).contains(&"S8".to_string()));

            // 6. Phone deletes again@T11 > T10 -> deleted on both peers!
            let p_lid2 = load_ledger(&p_db).playlists[&sid].local_id.unwrap();
            mesh.set_online("desktop", false);
            mesh.set_online("phone", false);
            p_db.delete_local_playlist(p_lid2).unwrap();
            reconcile(&p_db, &mut load_ledger(&p_db), base + 11_000);
            sync_two(&mut mesh);
            assert!(!playlist_state_map(&d_db)[&sid].alive);
            assert!(!playlist_state_map(&p_db)[&sid].alive);
        }

        // Same-song add vs remove (T1 < T2, T1 > T2, exact tie T1 == T2).
        let base_meta = PlaylistMeta {
            local_id: Some(1),
            meta_updated_at_ms: 1000,
            meta_hash: playlist_meta_hash("T", ""),
            tracks: HashMap::from([(
                "S1".into(),
                TrackMeta { added_at_ms: 2000, pos: "V".into(), pos_updated_at_ms: 2000 },
            )]),
            removed_tracks: HashMap::new(),
            deleted_at_ms: 0,
        };
        let mk_rm = |at: i64| IncomingPlaylist {
            meta_updated_at_ms: 0,
            meta_hash: String::new(),
            tracks: Vec::new(),
            removed_tracks: vec![("S1".into(), at)],
            deleted_at_ms: 0,
        };
        assert!(merge_playlist_state(&base_meta, &mk_rm(1999)).0.tracks.contains_key("S1"));
        assert!(merge_playlist_state(&base_meta, &mk_rm(2000)).0.tracks.contains_key("S1"));
        assert!(!merge_playlist_state(&base_meta, &mk_rm(2001)).0.tracks.contains_key("S1"));
    }

    #[test]
    fn local_playlist_chunks_local_preservation_and_offline_cleanup() {
        let (link, _, _) = make_session();
        let all_keys = frac_keys_n(None, None, 165);
        let track = |id: &str, pos: &str, at: i64| {
            json!({
                "at_ms": at,
                "pos": pos,
                "pos_at_ms": at,
                "song": {
                    "id": id,
                    "title": id,
                    "artists": [{ "name": "Art", "id": "UC1" }],
                    "duration_s": 120,
                    "video": false,
                }
            })
        };

        // Out-of-order 2-chunk playlist arrives (chunk 1 before chunk 0).
        let chunk1_tracks: Vec<Value> =
            (150..165).map(|i| track(&format!("vid_{i}"), &all_keys[i], 1000)).collect();
        let chunk0_tracks: Vec<Value> =
            (0..150).map(|i| track(&format!("vid_{i}"), &all_keys[i], 1000)).collect();
        link.receive_library_playlist(
            "phoneA",
            &json!({
                "kind": "sync_library_playlist",
                "sync_id": "big-pl",
                "title": "",
                "description": "",
                "meta_updated_at_ms": 1000,
                "updated_at_ms": 1000,
                "deleted_at_ms": 0,
                "chunk": 1,
                "chunks": 2,
                "tracks": chunk1_tracks,
                "removed_tracks": [],
            }),
        );
        assert!(link.db.local_playlists().is_empty());

        link.receive_library_playlist(
            "phoneA",
            &json!({
                "kind": "sync_library_playlist",
                "sync_id": "big-pl",
                "title": "Big Mix",
                "description": "165 songs",
                "meta_updated_at_ms": 1000,
                "updated_at_ms": 1000,
                "deleted_at_ms": 0,
                "chunk": 0,
                "chunks": 2,
                "tracks": chunk0_tracks,
                "removed_tracks": [],
            }),
        );
        let lid = link.db.local_playlists()[0].id;
        assert_eq!(link.db.local_playlist_tracks(lid).len(), 165);

        // Add a local file track; updating the playlist preserves it.
        let local_json =
            json!({ "video_id": "LOCAL:/music/a.mp3", "title": "Local", "artists": "" })
                .to_string();
        link.db
            .add_local_playlist_tracks(lid, &[("LOCAL:/music/a.mp3".into(), local_json)], 2)
            .unwrap();
        link.receive_library_playlist(
            "phoneA",
            &json!({
                "kind": "sync_library_playlist",
                "sync_id": "big-pl",
                "title": "Big Mix v2",
                "description": "updated",
                "meta_updated_at_ms": 2000,
                "updated_at_ms": 2000,
                "deleted_at_ms": 0,
                "chunk": 0,
                "chunks": 1,
                "tracks": [],
                "removed_tracks": [{ "id": "vid_0", "at_ms": 2000 }],
            }),
        );
        let rows = link.db.local_playlist_tracks(lid);
        assert_eq!(rows.len(), 165);
        assert!(rows.iter().any(|(_, j, _)| j.contains("LOCAL:/music/a.mp3")));
        assert!(rows.iter().all(|(_, j, _)| !j.contains("\"vid_0\"")));

        // Buffer cap + peer offline cleanup.
        for i in 0..45i64 {
            link.receive_library_playlist(
                "phoneA",
                &json!({
                    "kind": "sync_library_playlist",
                    "sync_id": format!("cap-a-{i}"),
                    "title": "A",
                    "description": "",
                    "meta_updated_at_ms": 1000 + i,
                    "updated_at_ms": 1000 + i,
                    "deleted_at_ms": 0,
                    "chunk": 0,
                    "chunks": 2,
                    "tracks": [],
                    "removed_tracks": [],
                }),
            );
            assert!(link.sync().playlist_chunks.len() <= MAX_CHUNK_BUFFERS);
        }
        link.receive_library_playlist(
            "phoneB",
            &json!({
                "kind": "sync_library_playlist",
                "sync_id": "keep-b",
                "title": "From B",
                "description": "",
                "meta_updated_at_ms": 5000,
                "updated_at_ms": 5000,
                "deleted_at_ms": 0,
                "chunk": 0,
                "chunks": 2,
                "tracks": [],
                "removed_tracks": [],
            }),
        );
        link.sync_peer_offline("phoneA");
        let s = link.sync();
        assert!(!s.playlist_chunks.keys().any(|(from, _, _)| from == "phoneA"));
        assert!(s.playlist_chunks.keys().any(|(from, _, _)| from == "phoneB"));
    }

    #[test]
    fn three_peer_chaos_convergence_with_clock_skew_reordering_and_duplicates() {
        let mut mesh = Mesh::new(&["desktop", "phoneA", "phoneB"]);
        let mut rng = XorShift64(0xc0ff_ee20_2612_3101);
        let mut logical_now = now_ms() + 100_000;
        let ids = ["desktop", "phoneA", "phoneB"];
        let mut local_owners: HashMap<(String, String), String> = HashMap::new();
        let mut ever_deleted_sid: HashSet<String> = HashSet::new();

        for round in 0..64usize {
            logical_now += 1_000;
            let target_id = ids[rng.range(ids.len())];
            let online = rng.range(100) < 70;
            mesh.set_online(target_id, online);

            let actor_id = ids[rng.range(ids.len())];
            let skewed_now = logical_now + rng.signed(60_000);
            let actor_db = mesh.peer(actor_id).link.db.clone();
            match rng.range(5) {
                0 | 1 => {
                    let slot = rng.range(12);
                    let (kind, id) = match slot % 4 {
                        0 => ("album", format!("MPREb_C{slot}")),
                        1 => ("artist", format!("UC_C{slot}")),
                        2 => ("playlist", format!("VLPL_C{slot}")),
                        _ => ("playlist", format!("PL_C{slot}")),
                    };
                    let save = rng.range(2) == 0;
                    saved::set(&actor_db, &card(kind, &id, &id, None), save);
                }
                2 => {
                    let lid = actor_db
                        .create_local_playlist(
                            &format!("Chaos {round}"),
                            (skewed_now / 1000).max(1),
                        )
                        .unwrap();
                    let count = if round % 15 == 0 { 165 } else { rng.range(4) + 1 };
                    let songs: Vec<(String, String)> = (0..count)
                        .map(|i| {
                            let vid = format!("vid_r{round}_{i}");
                            (
                                vid.clone(),
                                json!({ "video_id": vid, "title": vid, "artists": "" }).to_string(),
                            )
                        })
                        .collect();
                    actor_db
                        .add_local_playlist_tracks(lid, &songs, (skewed_now / 1000).max(1))
                        .unwrap();
                    let local_vid = format!("LOCAL:/{actor_id}/r{round}.mp3");
                    let local_json =
                        json!({ "video_id": local_vid, "title": "Local", "artists": "" })
                            .to_string();
                    actor_db
                        .add_local_playlist_tracks(
                            lid,
                            &[(local_vid.clone(), local_json)],
                            (skewed_now / 1000).max(1),
                        )
                        .unwrap();
                    let mut ledger = load_ledger(&actor_db);
                    let delta = reconcile(&actor_db, &mut ledger, skewed_now);
                    let created_sid = ledger
                        .playlists
                        .iter()
                        .find_map(|(sid, meta)| (meta.local_id == Some(lid)).then(|| sid.clone()))
                        .expect("newly created playlist must be in ledger");
                    local_owners.insert((actor_id.to_string(), created_sid), local_vid);
                    let msgs =
                        build_delta_messages(&actor_db, &saved::list(&actor_db), &ledger, &delta);
                    if mesh.peer(actor_id).online {
                        mesh.peer(actor_id).link.send_library_msgs_except(None, &msgs);
                    }
                    continue;
                }
                3 => {
                    let pls = actor_db.local_playlists();
                    if !pls.is_empty() {
                        let p = &pls[rng.range(pls.len())];
                        match rng.range(3) {
                            0 => {
                                let _ = actor_db.edit_local_playlist(
                                    p.id,
                                    Some(&format!("Edited {round}")),
                                    Some(&format!("Desc {actor_id} {round}")),
                                    (skewed_now / 1000).max(1),
                                );
                            }
                            1 => {
                                let vid = format!("vid_add_{round}");
                                let j = json!({ "video_id": vid, "title": vid, "artists": "" })
                                    .to_string();
                                let _ = actor_db.add_local_playlist_tracks(
                                    p.id,
                                    &[(vid, j)],
                                    (skewed_now / 1000).max(1),
                                );
                            }
                            _ => {
                                let rows: Vec<i64> = actor_db
                                    .local_playlist_tracks(p.id)
                                    .into_iter()
                                    .map(|(rid, _, _)| rid)
                                    .rev()
                                    .collect();
                                if rows.len() > 1 {
                                    let _ = actor_db.order_local_playlist(
                                        p.id,
                                        &rows,
                                        (skewed_now / 1000).max(1),
                                    );
                                }
                            }
                        }
                    }
                }
                _ => {
                    let pls = actor_db.local_playlists();
                    if !pls.is_empty() {
                        let p = &pls[rng.range(pls.len())];
                        let deleted_sid = load_ledger(&actor_db)
                            .playlists
                            .into_iter()
                            .find_map(|(sid, meta)| (meta.local_id == Some(p.id)).then_some(sid));
                        if actor_db.delete_local_playlist(p.id).is_ok() {
                            if let Some(sid) = deleted_sid {
                                ever_deleted_sid.insert(sid.clone());
                                local_owners.remove(&(actor_id.to_string(), sid));
                            }
                        }
                    }
                }
            }

            if rng.range(4) != 0 {
                let mut ledger = load_ledger(&actor_db);
                let delta = reconcile(&actor_db, &mut ledger, skewed_now);
                let msgs =
                    build_delta_messages(&actor_db, &saved::list(&actor_db), &ledger, &delta);
                if mesh.peer(actor_id).online {
                    mesh.peer(actor_id).link.send_library_msgs_except(None, &msgs);
                }
            }

            mesh.drain_shuffled(&mut rng, 25, 4_000);
        }

        mesh.connect_all_and_hello();
        mesh.drain_shuffled(&mut rng, 20, 10_000);
        let extra = mesh.drain_ordered(500);
        assert_eq!(extra, 0, "expected quiescence after convergence");

        assert_peers_converged(&mesh);

        for p in &mesh.peers {
            let ledger = load_ledger(&p.link.db);
            for (sid, meta) in &ledger.playlists {
                let Some(lid) = meta.local_id else { continue };
                let tracks: Vec<String> = p
                    .link
                    .db
                    .local_playlist_tracks(lid)
                    .into_iter()
                    .filter_map(|(_, j, _)| {
                        serde_json::from_str::<innertube::SongItem>(&j).ok().map(|s| s.video_id)
                    })
                    .collect();
                for vid in &tracks {
                    if vid.starts_with("LOCAL:") {
                        let prefix = format!("LOCAL:/{}/", p.id);
                        assert!(
                            vid.starts_with(&prefix),
                            "peer {} leaked foreign local track {} in {}",
                            p.id,
                            vid,
                            sid
                        );
                    }
                }
                if !ever_deleted_sid.contains(sid) {
                    if let Some(expected_local) = local_owners.get(&(p.id.to_string(), sid.clone()))
                    {
                        assert!(
                            tracks.contains(expected_local),
                            "peer {} lost its own local track {} in {}",
                            p.id,
                            expected_local,
                            sid
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn cross_platform_playlist_fnv_vectors() {
        assert_eq!(playlist_meta_hash("Road trip", ""), "36ee1a38a7afa094");
        assert_eq!(playlist_meta_hash("Café Mix 🎵", "Música & chill — 2026"), "0babf7c3b3dcb44d");
    }

    #[test]
    fn cross_platform_fractional_indexing_vectors() {
        assert_eq!(frac_between(None, None), "V");
        assert_eq!(frac_between(None, Some("V")), "F");
        assert_eq!(frac_between(Some("V"), None), "k");
        assert_eq!(frac_between(Some("0"), Some("1")), "0V");
        assert_eq!(frac_between(Some("a0V"), Some("a1")), "a0k");
        assert_eq!(frac_between(Some("a"), Some("aV")), "aF");
        assert_eq!(frac_keys_n(None, None, 0), Vec::<String>::new());
        assert_eq!(frac_keys_n(None, None, 1), vec!["V"]);
        assert_eq!(frac_keys_n(None, None, 3), vec!["F", "V", "k"]);
        assert_eq!(frac_keys_n(None, None, 4), vec!["7", "F", "V", "k"]);
        assert!(frac_key_ok("V"));
        assert!(frac_key_ok("0V"));
        assert!(!frac_key_ok(""));
        assert!(!frac_key_ok("a0"));
        assert!(!frac_key_ok("a-b"));
        // Degenerate reversed bounds append safely after `before`.
        let fallback = frac_between(Some("k"), Some("F"));
        assert!(fallback.as_str() > "k");
        assert!(frac_key_ok(&fallback));
    }

    #[test]
    fn playlist_concurrent_independent_and_conflicting_reorders() {
        let base = 1_765_200_000_000i64;
        let keys = frac_keys_n(None, None, 4); // [S1, S2, S3, S4]
        let mk_base = || PlaylistMeta {
            local_id: Some(1),
            meta_updated_at_ms: base,
            meta_hash: playlist_meta_hash("Reorder", ""),
            tracks: HashMap::from([
                (
                    "S1".into(),
                    TrackMeta { added_at_ms: base, pos: keys[0].clone(), pos_updated_at_ms: base },
                ),
                (
                    "S2".into(),
                    TrackMeta { added_at_ms: base, pos: keys[1].clone(), pos_updated_at_ms: base },
                ),
                (
                    "S3".into(),
                    TrackMeta { added_at_ms: base, pos: keys[2].clone(), pos_updated_at_ms: base },
                ),
                (
                    "S4".into(),
                    TrackMeta { added_at_ms: base, pos: keys[3].clone(), pos_updated_at_ms: base },
                ),
            ]),
            removed_tracks: HashMap::new(),
            deleted_at_ms: 0,
        };
        let incoming_of = |m: &PlaylistMeta| IncomingPlaylist {
            meta_updated_at_ms: m.meta_updated_at_ms,
            meta_hash: m.meta_hash.clone(),
            tracks: m
                .tracks
                .iter()
                .map(|(k, t)| {
                    (k.clone(), t.added_at_ms, t.pos.clone(), t.pos_updated_at_ms, String::new())
                })
                .collect(),
            removed_tracks: m.removed_tracks.iter().map(|(k, &v)| (k.clone(), v)).collect(),
            deleted_at_ms: m.deleted_at_ms,
        };

        // 1. Independent moves: Device A moves S4 before S1; Device B moves S1 after S4.
        let mut dev_a = mk_base();
        let before_s1 = frac_between(None, Some(&keys[0]));
        dev_a.tracks.get_mut("S4").unwrap().pos = before_s1;
        dev_a.tracks.get_mut("S4").unwrap().pos_updated_at_ms = base + 1000;

        let mut dev_b = mk_base();
        let after_s4 = frac_between(Some(&keys[3]), None);
        dev_b.tracks.get_mut("S1").unwrap().pos = after_s4;
        dev_b.tracks.get_mut("S1").unwrap().pos_updated_at_ms = base + 2000;

        let merged_ab = merge_playlist_state(&dev_a, &incoming_of(&dev_b)).0;
        let merged_ba = merge_playlist_state(&dev_b, &incoming_of(&dev_a)).0;
        assert_eq!(merged_ab.tracks, merged_ba.tracks);
        assert_eq!(resolve_playlist_order(&merged_ab.tracks), vec!["S4", "S2", "S3", "S1"]);

        // 2. Conflicting move of the same track S2: zero duplicates, newer pos_at_ms wins; tie -> higher pos.
        let mut c1 = mk_base();
        let pos_early = frac_between(None, Some(&keys[0]));
        c1.tracks.get_mut("S2").unwrap().pos = pos_early;
        c1.tracks.get_mut("S2").unwrap().pos_updated_at_ms = base + 1000;

        let mut c2 = mk_base();
        let pos_late = frac_between(Some(&keys[3]), None);
        c2.tracks.get_mut("S2").unwrap().pos = pos_late.clone();
        c2.tracks.get_mut("S2").unwrap().pos_updated_at_ms = base + 2000;

        let mc1 = merge_playlist_state(&c1, &incoming_of(&c2)).0;
        let mc2 = merge_playlist_state(&c2, &incoming_of(&c1)).0;
        assert_eq!(mc1.tracks.len(), 4);
        assert_eq!(mc1.tracks, mc2.tracks);
        assert_eq!(mc1.tracks["S2"].pos, pos_late);

        // Exact timestamp tie broken deterministically by pos ascending/lexicographical max.
        let mut tie1 = mk_base();
        let tie_lo = frac_between(None, Some(&keys[0]));
        tie1.tracks.get_mut("S2").unwrap().pos = tie_lo;
        tie1.tracks.get_mut("S2").unwrap().pos_updated_at_ms = base + 5000;

        let mut tie2 = mk_base();
        let tie_hi = frac_between(Some(&keys[3]), None);
        tie2.tracks.get_mut("S2").unwrap().pos = tie_hi.clone();
        tie2.tracks.get_mut("S2").unwrap().pos_updated_at_ms = base + 5000;

        let mt1 = merge_playlist_state(&tie1, &incoming_of(&tie2)).0;
        let mt2 = merge_playlist_state(&tie2, &incoming_of(&tie1)).0;
        assert_eq!(mt1.tracks, mt2.tracks);
        assert_eq!(mt1.tracks["S2"].pos, tie_hi);
    }

    #[test]
    fn playlist_concurrent_arbitrary_position_inserts() {
        let base = 1_765_200_000_000i64;
        let keys = frac_keys_n(None, None, 2); // [A, B]
        let mk_base = || PlaylistMeta {
            local_id: Some(1),
            meta_updated_at_ms: base,
            meta_hash: playlist_meta_hash("Inserts", ""),
            tracks: HashMap::from([
                (
                    "A".into(),
                    TrackMeta { added_at_ms: base, pos: keys[0].clone(), pos_updated_at_ms: base },
                ),
                (
                    "B".into(),
                    TrackMeta { added_at_ms: base, pos: keys[1].clone(), pos_updated_at_ms: base },
                ),
            ]),
            removed_tracks: HashMap::new(),
            deleted_at_ms: 0,
        };
        let incoming_of = |m: &PlaylistMeta| IncomingPlaylist {
            meta_updated_at_ms: m.meta_updated_at_ms,
            meta_hash: m.meta_hash.clone(),
            tracks: m
                .tracks
                .iter()
                .map(|(k, t)| {
                    (k.clone(), t.added_at_ms, t.pos.clone(), t.pos_updated_at_ms, String::new())
                })
                .collect(),
            removed_tracks: Vec::new(),
            deleted_at_ms: 0,
        };

        // Device 1 inserts HEAD before A; Device 2 inserts MID between A & B; Device 3 inserts TAIL after B.
        let mut p1 = mk_base();
        p1.tracks.insert(
            "HEAD".into(),
            TrackMeta {
                added_at_ms: base + 1000,
                pos: frac_between(None, Some(&keys[0])),
                pos_updated_at_ms: base + 1000,
            },
        );
        let mut p2 = mk_base();
        p2.tracks.insert(
            "MID".into(),
            TrackMeta {
                added_at_ms: base + 2000,
                pos: frac_between(Some(&keys[0]), Some(&keys[1])),
                pos_updated_at_ms: base + 2000,
            },
        );
        let mut p3 = mk_base();
        p3.tracks.insert(
            "TAIL".into(),
            TrackMeta {
                added_at_ms: base + 3000,
                pos: frac_between(Some(&keys[1]), None),
                pos_updated_at_ms: base + 3000,
            },
        );

        let m12 = merge_playlist_state(&p1, &incoming_of(&p2)).0;
        let m123 = merge_playlist_state(&m12, &incoming_of(&p3)).0;
        let m32 = merge_playlist_state(&p3, &incoming_of(&p2)).0;
        let m321 = merge_playlist_state(&m32, &incoming_of(&p1)).0;
        assert_eq!(m123.tracks, m321.tracks);
        assert_eq!(resolve_playlist_order(&m123.tracks), vec!["HEAD", "A", "MID", "B", "TAIL"]);
    }
}
