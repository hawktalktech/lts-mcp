import json
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from lts_mcp.server import McpSession, dispatch_rpc


class TestLoadPack(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.db = Path(self.tmp.name) / "x.db"
        self.team = Path(self.tmp.name) / "team"

    def tearDown(self):
        self.tmp.cleanup()

    def rpc(self, session, method, params=None, req_id=1):
        return dispatch_rpc(
            {"jsonrpc": "2.0", "id": req_id, "method": method, "params": params or {}},
            db_path=self.db, team_dir=self.team, role="core", session=session,
        )

    def test_load_pack_notification_and_list(self):
        session = McpSession("core")
        init = self.rpc(session, "initialize")
        self.assertTrue(init["result"]["capabilities"]["tools"]["listChanged"])
        before = {t["name"] for t in self.rpc(session, "tools/list")["result"]["tools"]}
        self.assertNotIn("lts_wiki_search", before)
        resp = self.rpc(session, "tools/call", {"name": "lts_load_pack", "arguments": {"packs": ["prover"]}})
        payload = json.loads(resp["result"]["content"][0]["text"])
        self.assertTrue(payload["ok"])
        self.assertEqual(payload["newly_loaded"], ["prover"])
        self.assertTrue(any("lts_wiki_search" in sig for m in payload["manifest"] for sig in m["tools"]))
        self.assertEqual(session.notifications[0]["method"], "notifications/tools/list_changed")
        after = {t["name"] for t in self.rpc(session, "tools/list")["result"]["tools"]}
        self.assertIn("lts_wiki_search", after)
        # Idempotent reload: no duplicate tools, no new notification.
        session.notifications.clear()
        resp2 = self.rpc(session, "tools/call", {"name": "lts_load_pack", "arguments": {"packs": "prover"}})
        payload2 = json.loads(resp2["result"]["content"][0]["text"])
        self.assertEqual(payload2["newly_loaded"], [])
        self.assertEqual(session.notifications, [])
        names = [t["name"] for t in session.tools()]
        self.assertEqual(len(names), len(set(names)))

    def test_status_shows_packs(self):
        session = McpSession("core")
        resp = self.rpc(session, "tools/call", {"name": "lts_status", "arguments": {"live": False}})
        payload = json.loads(resp["result"]["content"][0]["text"])
        self.assertEqual(payload["packs"]["active_packs"], ["core"])
        self.assertIn("prover", payload["packs"]["available_packs"])
        self.assertGreater(payload["packs"]["estimated_tool_tokens"], 0)


if __name__ == "__main__":
    unittest.main()
