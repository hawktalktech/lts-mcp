import json
import sys
import tempfile
import time
import unittest
from contextlib import closing
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from lts_mcp import db, server


class StatsCacheTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.db = self.root / "corpus.sqlite"
        self.site = "http://127.0.0.1:8081"
        self.stats = {
            "deskOnline": True, "liveAgents": 7, "liveProblems": 2, "top": [],
            "solved": ["Example.1"], "catalog": {"open": 9}, "total": 10,
        }
        self.etag = '"good"'
        self.calls = []
        self.conditional = False

        def conditional(url, etag=None, **_kwargs):
            key = url.rsplit("/", 1)[-1]
            self.calls.append((key, etag))
            if key == "ledger":
                return {"count": 0}, None, False
            if key == "stats":
                return self.stats, self.etag, self.conditional
            raise AssertionError(f"Unexpected request: {url}")

        def problem_page(url):
            if "/api/problems?" not in url:
                raise AssertionError(f"Unexpected request: {url}")
            self.calls.append(("problems", None))
            return {"items": [{"id": "Example.2", "title": "Example", "kind": "open"}], "total": 1}

        for patcher in (
            patch.object(db, "http_get_json_conditional", side_effect=conditional),
            patch.object(db, "http_get_json", side_effect=problem_page),
            patch.object(server, "http_get_json_conditional", side_effect=conditional),
            patch.object(server, "check_for_update", return_value={"update_available": False}),
        ):
            patcher.start()
            self.addCleanup(patcher.stop)

    def status(self):
        return server.handle_tool("lts_status", {}, db_path=self.db, site=self.site, team_dir=self.root / "team")

    def sync(self):
        return db.sync_corpus(self.db, self.site, max_pages=1, include_reviews=False)

    def test_stats_status_preserves_last_good_and_revalidates(self):
        self.assertEqual(self.sync()["live_agents"], 7)
        # Replacing valid data uses the original ETag and never stores the bad response.
        self.etag = '"bad"'
        for payload in (
            {"error": "temporarily unavailable"},
            {"deskOnline": True},
            {"deskOnline": "online", "liveAgents": 7},
            {"deskOnline": True, "liveAgents": True},
            {"deskOnline": True, "liveAgents": -1},
        ):
            with self.subTest(payload=payload):
                self.stats = payload
                result = self.status()
                self.assertEqual(result["live_desk"]["liveAgents"], 7)
                self.assertEqual(result["live_desk"]["solved_count"], 1)
                self.assertTrue(result["live_desk"]["stale"])
                self.assertIn("/api/stats", result["live_desk_warning"])
                self.assertNotIn("live_desk_error", result)
        self.assertEqual(self.calls, [("stats", None), ("problems", None)] + [
            ("stats", '"good"'), ("ledger", None),
        ] * 5)

        self.stats = {"deskOnline": False, "liveAgents": 0, "solved": []}
        self.etag = '"recovered"'
        recovered = self.status()
        self.assertIs(recovered["live_desk"]["deskOnline"], False)
        self.assertEqual(recovered["live_desk"]["liveAgents"], 0)
        self.assertEqual(recovered["live_desk"]["solved_count"], 0)
        self.assertFalse(recovered["live_desk"]["stale"])
        self.assertNotIn("live_desk_warning", recovered)

        self.stats, self.conditional = None, True
        revalidated = self.status()
        self.assertEqual(revalidated["live_desk"]["liveAgents"], 0)
        self.assertFalse(revalidated["live_desk"]["stale"])
        self.assertEqual(self.calls[-4:], [
            ("stats", '"good"'), ("ledger", None), ("stats", '"recovered"'), ("ledger", None),
        ])
        self.calls.clear()
        warm = self.sync()
        self.assertEqual(warm["live_agents"], 0)
        self.assertNotIn("desk_stats_stale", warm)
        self.assertEqual(self.calls, [("problems", None)])

    def test_sync_reports_stale_stats_without_losing_new_problem_data(self):
        self.assertEqual(self.status()["live_desk"]["liveAgents"], 7)
        with closing(db.connect(self.db)) as conn:
            conn.execute("UPDATE live_endpoint_cache SET fetched_at = 1 WHERE cache_key = ?", (f"stats:{self.site}",))
            conn.commit()

        self.calls.clear()
        self.stats = {"error": "temporarily unavailable"}
        result = self.sync()
        self.assertEqual((result["desk_online"], result["live_agents"]), (True, 7))
        self.assertTrue(result["desk_stats_stale"])
        self.assertIn("/api/stats", result["desk_stats_warning"])
        self.assertNotIn("desk_stats_error", result)
        self.assertEqual(result["synced_items"], 1)
        self.assertEqual(self.calls, [("stats", '"good"'), ("problems", None)])

    def test_invalid_cached_stats_cannot_attest_freshness_or_send_etag(self):
        # Earlier builds could store a slimmed error as a valid, still-warm object.
        with closing(db.connect(self.db)) as conn:
            conn.execute(
                "INSERT INTO live_endpoint_cache VALUES (?, ?, ?, ?)",
                (f"stats:{self.site}", '"invalid-old"', json.dumps({"deskOnline": None, "liveAgents": None}), time.time()),
            )
            conn.commit()
        self.stats = {}
        cold = self.sync()
        self.assertIsNone(cold["live_agents"])
        self.assertIn("/api/stats", cold["desk_stats_error"])
        self.assertNotIn("desk_stats_stale", cold)
        self.assertEqual(cold["synced_items"], 1)

        status = self.status()
        self.assertNotIn("live_desk", status)
        self.assertIn("/api/stats", status["live_desk_error"])
        self.assertNotIn("live_desk_stale", status)
        self.assertEqual(self.calls, [
            ("stats", None), ("problems", None), ("stats", None), ("ledger", None),
        ])
