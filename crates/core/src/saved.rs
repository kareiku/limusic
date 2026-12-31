//! The library kept on this machine: playlists, albums and artists saved without an account (the
//! Tauri app's `limusic:personal` `saved`). The whole library of a signed-out listener, and beside
//! the account's while signed in, since an account can be signed out of and this machine's library
//! is not the account's. Kept in SQLite under `native_saved`, a card each, newest first, so the
//! library draws offline.

use innertube::BrowseItem;

use crate::db::Db;

pub const KEY: &str = "native_saved";

/// The kinds a library holds. A song's library is Liked Music.
pub fn savable(kind: &str) -> bool {
    matches!(kind, "album" | "artist" | "playlist")
}

/// The saved cards, newest first.
pub fn list(db: &Db) -> Vec<BrowseItem> {
    parsed(db.get_setting(KEY).as_deref())
}

fn parsed(stored: Option<&str>) -> Vec<BrowseItem> {
    stored.and_then(|s| serde_json::from_str(s).ok()).unwrap_or_default()
}

/// Whether two library item IDs refer to the same entry (`VL` prefix stripped for playlists).
pub fn same_id(kind: &str, a: &str, b: &str) -> bool {
    fn norm<'a>(kind: &str, s: &'a str) -> &'a str {
        let trimmed = s.trim();
        if kind == "playlist" {
            trimmed.strip_prefix("VL").unwrap_or(trimmed)
        } else {
            trimmed
        }
    }
    norm(kind, a) == norm(kind, b)
}

/// Saves `item` on this machine or takes it out. Whether that changed anything.
pub fn set(db: &Db, item: &BrowseItem, save: bool) -> bool {
    if item.id.is_empty() || !savable(item.kind) {
        return false;
    }
    let mut changed = false;
    let kept = db.update_setting(KEY, |stored| {
        let mut list = parsed(stored);
        let at =
            list.iter().position(|i| i.kind == item.kind && same_id(item.kind, &i.id, &item.id));
        match (save, at) {
            (true, None) => list.insert(0, BrowseItem { play_count: None, ..item.clone() }),
            (false, Some(_)) => {
                list.retain(|i| !(i.kind == item.kind && same_id(item.kind, &i.id, &item.id)));
            }
            _ => return None,
        }
        changed = true;
        serde_json::to_string(&list).ok()
    });
    if let Err(e) = kept {
        tracing::warn!("saved library: could not keep the change: {e}");
        return false;
    }
    changed
}

#[cfg(test)]
mod tests {
    use std::path::Path;

    use super::*;

    fn card(kind: &str, id: &str) -> BrowseItem {
        serde_json::from_value(serde_json::json!({ "kind": kind, "id": id, "title": id })).unwrap()
    }

    #[test]
    fn a_save_goes_on_top_once_and_comes_back_out() {
        let db = Db::open(Path::new(":memory:")).unwrap();
        assert!(set(&db, &card("album", "a"), true));
        assert!(set(&db, &card("artist", "b"), true));
        assert!(!set(&db, &card("album", "a"), true), "already saved");
        assert!(!set(&db, &card("song", "s"), true), "a song is liked, not saved");
        let ids: Vec<String> = list(&db).into_iter().map(|i| i.id).collect();
        assert_eq!(ids, ["b", "a"]);
        assert!(set(&db, &card("album", "a"), false));
        assert!(!set(&db, &card("album", "a"), false));
        assert_eq!(list(&db).len(), 1);
    }

    #[test]
    fn playlists_match_with_or_without_vl_prefix() {
        let db = Db::open(Path::new(":memory:")).unwrap();
        assert!(same_id("playlist", "VLPL123", "PL123"));
        assert!(!same_id("album", "VLMPREb_1", "MPREb_1"));
        assert!(set(&db, &card("playlist", "PL123"), true));
        assert!(!set(&db, &card("playlist", "VLPL123"), true), "already saved under bare id");
        assert!(set(&db, &card("playlist", "VLPL123"), false));
        assert!(list(&db).is_empty());
        // Duplicate legacy VL + bare entries are both removed together.
        let dup = serde_json::json!([
            { "kind": "playlist", "id": "PL9", "title": "PL9" },
            { "kind": "playlist", "id": "VLPL9", "title": "VLPL9" },
        ]);
        db.set_setting(KEY, &dup.to_string());
        assert!(set(&db, &card("playlist", "PL9"), false));
        assert!(list(&db).is_empty());
    }
}
