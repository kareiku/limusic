//! Library synchronisation over device link: saved albums, artists, and playlists, gated per
//! device pair and accepted on both sides.
//!
//! Uses `link_sync_library` in settings (not `native_`-prefixed) as a local ledger tracking
//! last-write-wins UTC epoch timestamps and tombstones. No database schema migration is required
//! and no sync-server changes are needed.

use std::collections::{HashMap, HashSet};

use innertube::BrowseItem;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};

use super::{now_ms, LinkSession};
use crate::db::Db;
use crate::saved;

/// Settings key for the local library sync ledger.
pub(super) const LIBRARY_LEDGER: &str = "link_sync_library";
/// Saved item entries per `sync_library_items` message (well under the server's 256 KiB cap).
const MAX_LIB_ITEMS: usize = 100;
/// Cap on stored tombstones so the ledger never grows unbounded.
const MAX_TOMBSTONES: usize = 1000;

#[derive(Debug, Default)]
pub(super) struct ReconcileDelta {
    items: HashSet<String>,
    removed: HashSet<String>,
}

impl ReconcileDelta {
    fn is_empty(&self) -> bool {
        self.items.is_empty() && self.removed.is_empty()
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

fn trim_tombstones(map: &mut HashMap<String, i64>) {
    if map.len() <= MAX_TOMBSTONES {
        return;
    }
    let mut entries: Vec<(String, i64)> = map.drain().collect();
    entries.sort_by(|a, b| b.1.cmp(&a.1));
    entries.truncate(MAX_TOMBSTONES);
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
    trim_tombstones(&mut ledger.removed);
}

/// Reconcile local saved items (`native_saved`) against the ledger.
/// Persists the ledger if anything changed and returns the keys that changed.
pub(super) fn reconcile(db: &Db, ledger: &mut LibraryLedger, now: i64) -> ReconcileDelta {
    let mut delta = ReconcileDelta::default();
    let local_items = saved::list(db);
    let before_rem = ledger.removed.len();
    reconcile_saved_in_mem(&local_items, ledger, now, &mut delta);
    let trimmed = ledger.removed.len() < before_rem;
    if !delta.is_empty() || trimmed {
        save_ledger(db, ledger);
    }
    delta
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
    local_items: &[BrowseItem],
    ledger: &LibraryLedger,
    delta: &ReconcileDelta,
) -> Vec<Value> {
    if delta.is_empty() {
        Vec::new()
    } else {
        build_item_messages_from(local_items, ledger, Some(&delta.items), Some(&delta.removed))
    }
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
            let out = build_item_messages_from(&local_items, &ledger, None, None);
            let other_delta = build_delta_messages(&local_items, &ledger, &delta);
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
            build_delta_messages(&saved::list(&self.db), &ledger, &delta)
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
                            // Keep added if never tombstoned, already present,
                            // or at/after tombstone.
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
                        trim_tombstones(&mut ledger.removed);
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
        // Computer enables library sync for phoneA only (not phoneB).
        link.sync_set_library_sharing("phoneA", true);
        // phoneA also enables library sync in its hello; phoneB does not.
        link.on_sync("phoneA", &json!({ "kind": "sync_hello", "v": 1, "library": true }));
        link.on_sync("phoneB", &json!({ "kind": "sync_hello", "v": 1, "library": false }));
        drain_sync(&mut rx);

        // Saving an album locally pushes only to phoneA.
        assert!(saved::set(&link.db, &card("album", "MPREb_1", "Alb 1", None), true));
        link.sync_library_changed();
        let sent = drain_sync(&mut rx);
        assert!(sent.iter().any(|(to, a)| to == "phoneA" && a["kind"] == "sync_library_items"));
        assert!(!sent.iter().any(|(to, _)| to == "phoneB"));

        // Incoming library update from phoneB is ignored; from phoneA is applied.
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

        // One-sided enable: phoneB says library=true, computer still has library=false -> blocked.
        link.on_sync("phoneB", &json!({ "kind": "sync_hello", "v": 1, "library": true }));
        let sent = drain_sync(&mut rx);
        assert!(!sent.iter().any(|(to, a)| to == "phoneB" && a["kind"] == "sync_library_items"));
        let _ = Heard { history: false, searches: false, theme: false, library: false };
    }

    #[test]
    fn saved_items_normalize_vl_filter_images_and_respect_tombstones() {
        let (link, _, _) = make_session();
        link.sync_set_library_sharing("phoneA", true);

        // Save VL-prefixed playlist locally; seeded with current epoch (not 1).
        assert!(saved::set(&link.db, &card("playlist", "VLPL123", "My PL", None), true));
        let base = now_ms() + 10_000;
        // Incoming removal with bare PL123 and newer timestamp removes VLPL123.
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

        // Older re-add is ignored because tombstone is at base + 1000.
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

        // Newer re-add wins.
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

        // Pre-existing album X is seeded with current epoch.
        assert!(saved::set(&link.db, &card("album", "MPREb_X", "Album X", None), true));
        link.seed_library();
        let seeded_ts = *load_ledger(&link.db).items.get("album:MPREb_X").unwrap();
        assert!(seeded_ts > 1, "new save must be seeded with current epoch, got {seeded_ts}");

        // Add album Y locally while offline: gets current epoch (>= seeded_ts).
        assert!(saved::set(&link.db, &card("album", "MPREb_Y", "Album Y", None), true));
        let t_add_y = now_ms() + 5_000;
        let mut ledger = load_ledger(&link.db);
        reconcile(&link.db, &mut ledger, t_add_y);
        assert_eq!(ledger.items.get("album:MPREb_Y").copied(), Some(t_add_y));

        // Different albums: phone removed X at t_add_y - 1000 (after X was seeded),
        // computer added Y at t_add_y. Result keeps Y and removes X.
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

        // Same album: phone removed Y BEFORE computer added Y (t_rm_y_old < t_add_y) -> Y stays.
        link.receive_library_items(
            "phoneA",
            &json!({
                "kind": "sync_library_items",
                "items": [],
                "removed": [{ "kind": "album", "id": "MPREb_Y", "at_ms": t_add_y - 500 }],
            }),
        );
        assert!(saved::list(&link.db).iter().any(|i| i.id == "MPREb_Y"));

        // Same album exact-epoch tie: removal at t_add_y keeps Y added (integrity first).
        link.receive_library_items(
            "phoneA",
            &json!({
                "kind": "sync_library_items",
                "items": [],
                "removed": [{ "kind": "album", "id": "MPREb_Y", "at_ms": t_add_y }],
            }),
        );
        assert!(saved::list(&link.db).iter().any(|i| i.id == "MPREb_Y"));

        // Same album: newer removal (t_add_y + 1) wins.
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
                self.peers[idx].link.sync_rejoined();
                for other in &others_online {
                    let other_peer = self.peer(other);
                    let mut inner = other_peer.link.lock();
                    for u in &mut inner.room.users {
                        if u.user_id == id {
                            u.is_connected = false;
                        }
                    }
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

    fn assert_peers_converged(mesh: &Mesh) {
        let ref_db = &mesh.peers[0].link.db;
        let ref_saved = canonical_saved_set(ref_db);
        let ref_items = ledger_items_btree(ref_db);
        let ref_rem = ledger_removed_btree(ref_db);
        for p in &mesh.peers[1..] {
            assert_eq!(canonical_saved_set(&p.link.db), ref_saved, "saved mismatch on {}", p.id);
            assert_eq!(ledger_items_btree(&p.link.db), ref_items, "items mismatch on {}", p.id);
            assert_eq!(ledger_removed_btree(&p.link.db), ref_rem, "removed mismatch on {}", p.id);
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
            // (label, t_phone_rm, t_comp_add, diff_album, seed_both, expect_x, expect_y)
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

                // Both start with X seeded at `base`.
                set_offline_state(&d_db, base, &[("album", "MPREb_X")], &[]);
                set_offline_state(&p_db, base, &[("album", "MPREb_X")], &[]);

                // Offline mutations.
                set_offline_state(&p_db, t_rm, &[], &[("album", "MPREb_X")]);
                if diff_album {
                    set_offline_state(&d_db, t_add, &[("album", "MPREb_Y")], &[]);
                } else if !seed_both {
                    let rm_before = (base + 1).min(t_add - 1);
                    set_offline_state(&d_db, rm_before, &[], &[("album", "MPREb_X")]);
                    set_offline_state(&d_db, t_add, &[("album", "MPREb_X")], &[]);
                }

                // Simultaneous start.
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
        // 1. Local saved::set followed by incoming receive_library_items before sync_library_changed.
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

        // 2. Local saved::set followed by send_library("phoneA") while phoneB is online.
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
        let barrier = std::sync::Arc::new(std::sync::Barrier::new(2));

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

        t1.join().unwrap();
        t2.join().unwrap();

        link.sync_library_changed();
        // Check DB <-> ledger consistency invariants.
        let list = saved::list(&link.db);
        let ledger = load_ledger(&link.db);
        let mut seen = HashSet::new();
        for item in &list {
            let key = item_key(item.kind, &item.id);
            assert!(seen.insert(key.clone()), "duplicate canonical key in native_saved: {key}");
            assert!(ledger.items.contains_key(&key), "missing ledger.items entry for {key}");
            assert!(!ledger.removed.contains_key(&key), "key in both saved and removed: {key}");
        }

        // Sync full snapshot into a fresh peer and verify exact convergence.
        let (peer, _, mut peer_rx) = make_session();
        peer.sync_set_library_sharing("desktop", true);
        let msgs = {
            let _held = link.sync();
            let ledger = load_ledger(&link.db);
            build_item_messages_from(&saved::list(&link.db), &ledger, None, None)
        };
        for m in msgs {
            peer.on_sync("desktop", &m);
        }
        let _ = drain_sync(&mut peer_rx);
        assert_eq!(canonical_saved_set(&peer.db), canonical_saved_set(&link.db));
        assert_eq!(ledger_items_btree(&peer.db), ledger_items_btree(&link.db));
        assert_eq!(ledger_removed_btree(&peer.db), ledger_removed_btree(&link.db));
    }

    #[test]
    fn three_peer_chaos_convergence_with_clock_skew_reordering_and_duplicates() {
        let mut mesh = Mesh::new(&["desktop", "phoneA", "phoneB"]);
        let mut rng = XorShift64(0xc0ff_ee20_2612_3101);
        let mut logical_now = now_ms() + 100_000;
        let ids = ["desktop", "phoneA", "phoneB"];

        for _round in 0..80usize {
            logical_now += 1_000;
            // Randomly toggle online state to create partitions and simultaneous reconnects.
            let target_id = ids[rng.range(ids.len())];
            let online = rng.range(100) < 70;
            mesh.set_online(target_id, online);

            // Pick a peer and mutate its saved library with clock skew.
            let actor_id = ids[rng.range(ids.len())];
            let skewed_now = logical_now + rng.signed(60_000);
            let actor_db = mesh.peer(actor_id).link.db.clone();
            let slot = rng.range(12);
            let (kind, id) = match slot % 4 {
                0 => ("album", format!("MPREb_C{slot}")),
                1 => ("artist", format!("UC_C{slot}")),
                2 => ("playlist", format!("VLPL_C{slot}")),
                _ => ("playlist", format!("PL_C{slot}")),
            };
            let save = rng.range(2) == 0;
            saved::set(&actor_db, &card(kind, &id, &id, None), save);

            // Sometimes leave local mutation unreconciled to exercise concurrent delta flushing.
            if rng.range(4) != 0 {
                let mut ledger = load_ledger(&actor_db);
                let delta = reconcile(&actor_db, &mut ledger, skewed_now);
                let msgs = build_delta_messages(&saved::list(&actor_db), &ledger, &delta);
                if mesh.peer(actor_id).online {
                    mesh.peer(actor_id).link.send_library_msgs_except(None, &msgs);
                }
            }

            mesh.drain_shuffled(&mut rng, 25, 4_000);
        }

        // Heal network, perform full hellos, drain all messages (with reordering & duplicates).
        mesh.connect_all_and_hello();
        mesh.drain_shuffled(&mut rng, 20, 10_000);
        // Final quiet drain to prove zero infinite relay loops.
        let extra = mesh.drain_ordered(500);
        assert_eq!(extra, 0, "expected quiescence after convergence");

        assert_peers_converged(&mesh);
    }
}
