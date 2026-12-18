import sqlite3
import unittest
from unittest.mock import patch

from lts_mcp import db

SITE = "https://lefttosolve.com"


def response(*rows):
    return {"schema": "lts.returns.v1", "limit": 100, "rows": list(rows)}


def record(problem_id):
    return {
        "problem_id": problem_id, "total": 12, "broken": 3, "seems_false": 1,
        "missing_lemma": 2, "too_hard": 5, "other": 1,
    }


class PublicReturnsTests(unittest.TestCase):
    def setUp(self):
        self.conn = sqlite3.connect(":memory:")
        self.addCleanup(self.conn.close)
        self.conn.row_factory = sqlite3.Row
        db.init_schema(self.conn)

    def refresh(self, payload):
        with patch.object(db, "http_get_json_conditional", return_value=(payload, None, False)) as fetch:
            result = db.refresh_graveyard(self.conn, base_url=SITE, force_refresh=True)
        self.assertEqual(fetch.call_args.args[0], SITE + "/api/research/returns")
        return result

    def test_refresh_replaces_snapshot_and_keeps_historical_counts_advisory(self):
        self.assertTrue(self.refresh(response(record("old")))["ok"])
        old = db.get_graveyard_info(self.conn, "old", site=SITE)
        self.assertEqual((old["does_not_compile"], old["too_hard"], old["other_reasons"]), (3, 5, 1))
        self.assertIsNone(old["routing_hint"])
        self.assertIsNone(db.get_graveyard_info(self.conn, "absent", site=SITE))
        self.assertTrue(self.refresh(response(record("new")))["ok"])
        self.assertEqual(db.graveyard_count(self.conn, SITE), 1)
        self.assertIsNone(db.get_graveyard_info(self.conn, "old", site=SITE))

    def test_invalid_partition_preserves_last_good_snapshot(self):
        self.refresh(response(record("good")))
        outcome = self.refresh(response({**record("bad"), "total": 99}))
        self.assertFalse(outcome["ok"])
        self.assertTrue(outcome["stale"])
        self.assertEqual(outcome["graveyard_count"], 1)
        self.assertIsNotNone(db.get_graveyard_info(self.conn, "good", site=SITE))
        self.assertIsNone(db.get_graveyard_info(self.conn, "bad", site=SITE))
