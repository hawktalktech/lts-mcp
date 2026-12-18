"""Exercise the official-client boundary without any live desk writes."""

import hashlib
import os
import subprocess
import sys
import tempfile
import time
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from lts_mcp.desk import Desk  # noqa: E402
from lts_mcp.server import dispatch_rpc, handle_tool, resolve_role_tools  # noqa: E402


class FakeDesk(Desk):
    def __init__(self, root):
        super().__init__(root, "b" * 40, "test-bash")
        self.commands = []
        self.fail_submit = False
        self.lose_beat = False
        self.proofs_dir = self.root / "proofs"
        self.proofs_dir.mkdir(exist_ok=True)
        (self.oma / "leases").mkdir(exist_ok=True)
        (self.oma / "batch").mkdir(exist_ok=True)

    def _git(self, *args):
        assert args[0] == "hash-object"
        return hashlib.sha1((self.root / args[-1]).read_bytes()).hexdigest()

    def _official(self, *args, timeout=600):
        self.commands.append(args)
        action = args[0]
        output = ""
        if action == "next":
            pid = args[args.index("--problem") + 1]
            (self.oma / "leases" / pid).write_text("private-test-secret-lease")
            (self.proofs_dir / f"{pid}.lean").write_text("example : True := by trivial\n")
            output = f"PROBLEM    {pid}\nYOUR FILE   proofs/{pid}.lean\nYOUR ROLE   LEAD:\n"
        elif action == "beat" and self.lose_beat:
            (self.oma / "leases" / args[1]).unlink()
            return subprocess.CompletedProcess(args, 3, "STOP", "")
        elif action == "check":
            (self.oma / "verdict.json").write_text('{"verdict": "accepted"}')
        elif action == "submit":
            if self.fail_submit:
                raise ValueError("official client timed out")
            pid = args[1]
            _, blob = self._proof_digest(pid)
            with (self.oma / "batch" / "queue.tsv").open("a", encoding="utf-8") as queue:
                queue.write(f"42\tproofs/{pid}.lean\t{blob}\t{pid}\tprivate-test-secret-lease\n")
        elif action == "release":
            (self.oma / "leases" / args[1]).unlink()
        elif action == "send":
            queue = self.oma / "batch" / "queue.tsv"
            sent = self.oma / "batch" / "sent.tsv"
            with sent.open("a", encoding="utf-8") as ledger:
                for line in queue.read_text().splitlines():
                    _, path, blob, pid, _ = line.split("\t")
                    ledger.write(f"{int(time.time())}\thttps://github.com/lefttosolve2/open-math-agents/pull/123\t{path}\t{blob}\t{pid}\n")
                    (self.oma / "leases" / pid).unlink()
            queue.unlink()
        return subprocess.CompletedProcess(args, 0, output, "")


class DeskTests(unittest.TestCase):
    def setUp(self):
        project = tempfile.TemporaryDirectory()
        self.addCleanup(project.cleanup)
        self.desk = FakeDesk(Path(project.name))
        env = patch.dict(os.environ, {"OMA_MODEL": "test-model"})
        env.start()
        self.addCleanup(env.stop)

    def run_step(self, action, **args):
        return self.desk.step({"action": action, **args}, lambda *_: True, lambda *_: True)

    def claim_and_check(self, pid):
        self.run_step("claim", problem_id=pid, confirm=True)
        self.run_step("beat", problem_id=pid)
        return self.run_step("check", problem_id=pid)["active"]["checked"]["sha256"]

    def test_two_assignments_restart_and_one_official_batch(self):
        pid = "Open.A"
        digest = self.claim_and_check(pid)
        with self.assertRaisesRegex(ValueError, "approval"):
            self.run_step("submit", problem_id=pid, expected_sha256=digest)
        queued = self.run_step("submit", problem_id=pid, expected_sha256=digest, confirm=True)
        self.assertIsNone(queued["active"])
        self.assertEqual(queued["submissions"][pid]["stage"], "queued")
        self.assertNotIn("private-test-secret-lease", repr(queued))
        self.desk = FakeDesk(self.desk.root)
        self.assertEqual(self.run_step("status")["next_action"], "screen_then_claim")
        digest = self.claim_and_check("Open.B")
        self.run_step("submit", problem_id="Open.B", expected_sha256=digest, confirm=True)
        receipt = self.run_step("send", confirm=True)
        self.assertEqual(set(receipt["submissions"]), {"Open.A", "Open.B"})
        self.assertEqual({proof["stage"] for proof in receipt["submissions"].values()}, {"pull_request"})
        self.assertNotIn("private-test-secret-lease", repr(receipt))

    def test_uncertain_submit_never_replays(self):
        digest = self.claim_and_check("Open.A")
        self.desk.fail_submit = True
        with self.assertRaisesRegex(ValueError, "timed out"):
            self.run_step("submit", problem_id="Open.A", expected_sha256=digest, confirm=True)
        self.desk = FakeDesk(self.desk.root)
        self.assertEqual(self.run_step("status")["next_action"], "reconcile")
        with self.assertRaisesRegex(ValueError, "unresolved"):
            self.run_step("claim", problem_id="Open.B", confirm=True)
        self.assertEqual(self.desk.commands, [])

    def test_matching_receipt_reconciles_interrupted_submit_but_old_receipt_does_not(self):
        pid = "Open.A"
        digest = self.claim_and_check(pid)
        _, blob = self.desk._proof_digest(pid)
        self.desk.fail_submit = True
        with self.assertRaisesRegex(ValueError, "timed out"):
            self.run_step("submit", problem_id=pid, expected_sha256=digest, confirm=True)
        receipt = self.desk.oma / "batch" / "sent.tsv"
        payload = f"https://lefttosolve.com/api/submissions/123\tproofs/{pid}.lean\t{blob}\t{pid}\n"
        receipt.write_text(f"1\t{payload}")
        self.assertEqual(self.run_step("status")["next_action"], "reconcile")
        receipt.write_text(f"{int(time.time())}\t{payload}")
        resumed = self.run_step("status")
        self.assertEqual(resumed["next_action"], "screen_then_claim")
        self.assertEqual(resumed["submissions"][pid]["stage"], "site_receipt")
        self.assertEqual(self.desk.commands.count(("submit", pid)), 1)


    def test_changed_proof_and_unreviewed_batch_block_writes(self):
        digest = self.claim_and_check("Open.A")
        (self.desk.proofs_dir / "Open.A.lean").write_text("example : True := True.intro\n")
        with self.assertRaisesRegex(ValueError, "exact checked"):
            self.run_step("submit", problem_id="Open.A", expected_sha256=digest, confirm=True)
        self.assertNotIn(("submit", "Open.A"), self.desk.commands)
        (self.desk.oma / "batch" / "queue.tsv").write_text("42\tproofs/Other.lean\tunknown\tOther\tprivate\n")
        with self.assertRaisesRegex(ValueError, "unreviewed"):
            self.run_step("send", confirm=True)
        self.assertNotIn(("send",), self.desk.commands)

    def test_screen_failure_and_expired_or_released_leases(self):
        with self.assertRaisesRegex(ValueError, "clear fresh"):
            self.desk.step({"action": "claim", "problem_id": "Open.A", "confirm": True},
                           lambda *_: False, lambda *_: True)
        self.assertEqual(self.desk.commands, [])
        self.claim_and_check("Open.A")
        self.desk.lose_beat = True
        stopped = self.run_step("beat", problem_id="Open.A")
        self.assertIsNone(stopped["active"])
        self.desk.lose_beat = False
        self.claim_and_check("Open.B")
        self.assertIsNone(self.run_step("release", problem_id="Open.B", reason="too_hard", confirm=True)["active"])

    def test_explicit_role_and_no_default_mutation(self):
        def names(role):
            return {tool["name"] for tool in resolve_role_tools(role)}

        self.assertNotIn("lts_desk_cycle", names("full"))
        self.assertEqual(names("desk"), {"lts_desk_cycle", "lts_status", "lts_triage_batch", "lts_problem_state", "lts_find_problems", "lts_tools", "lts_load_pack"})
        self.assertIn("lts_triage_batch", names("solver,desk"))
        req = {"jsonrpc": "2.0", "id": 1, "method": "tools/call",
               "params": {"name": "lts_desk_cycle", "arguments": {"action": "status"}}}
        self.assertTrue(dispatch_rpc(req)["result"]["isError"])
        with patch("lts_mcp.server.Desk.from_env", return_value=self.desk):
            reply = dispatch_rpc(req, role="solver,desk")
        self.assertIn('"next_action":"screen_then_claim"', reply["result"]["content"][0]["text"])

    def test_handle_tool_sanitizes_bidi_in_desk_output(self):
        self.desk._save({
            "active": None,
            "proofs": {
                "Open.A": {
                    "path": "proofs/Open.A.lean",
                    "blob": "a" * 40,
                    "started_at": 1,
                    "stage": "unconfirmed",
                    "note": "bad\u202etext",
                }
            },
            "hold": None,
        })
        with patch("lts_mcp.server.Desk.from_env", return_value=self.desk):
            res = handle_tool("lts_desk_cycle", {"action": "status"})
        self.assertTrue(res["untrusted_content"])
        self.assertEqual(res["submissions"]["Open.A"]["note"], "badtext")
        self.assertNotIn("\u202e", repr(res))
