"""Offline coverage for opt-in file inspection, including batches with generic titles."""

import sys
import tempfile
import unittest
import urllib.error
from pathlib import Path
from unittest.mock import patch
from urllib.parse import parse_qs, urlsplit

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from lts_mcp import server


class CompetingFilesTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.db = Path(tmp.name) / "test.sqlite"
        self.pid = "P.R3.H1"
        self.search = {"total_count": 1, "items": [{"number": 7, "title": "[batch] 3 files"}]}
        self.files = [{"filename": f"proofs/{self.pid}.lean"}]
        self.calls = []

    def get(self, url, timeout):
        self.calls.append(url)
        if "/search/issues?" in url:
            self.assertIn('in:title,body "P.R3.H1"', parse_qs(urlsplit(url).query)["q"][0])
            return self.search
        if "/files?" in url:
            page = int(parse_qs(urlsplit(url).query)["page"][0])
            return self.files[100 * (page - 1):100 * page]
        return {"number": int(url.rsplit("/", 1)[1]), "state": "open", "changed_files": len(self.files),
                "base": {"ref": "main", "sha": "base"}, "head": {"sha": "head"}}

    def check(self, get=None, **args):
        with patch.object(server, "http_get_json", side_effect=self.get), \
                patch.object(server.pr_files, "http_get_json", side_effect=get or self.get):
            return server.handle_tool("lts_check_competing_prs",
                                      {"problem_id": self.pid, "inspect_files": True, **args}, db_path=self.db)

    def test_batch_on_second_page_and_exact_paths(self):
        self.files = [{"filename": f"proofs/P.R3.H{i + 10}.lean"} for i in range(100)] + [
            {"filename": "reductions/P.R3.H1.R2.lean", "patch": "do not return this"},
            {"filename": "proofs/P.R3.H1.R2.H1.lean"},
            {"filename": "statements/P.R3.H1.lean"},
            {"filename": "proofs/Moved.lean", "status": "renamed", "previous_filename": "proofs/P.R3.H1.lean"},
        ]
        result = self.check(pr_numbers=[7])
        self.assertTrue(result["verified"])
        self.assertTrue(result["untrusted_content"])
        self.assertEqual(len(self.calls), 5)
        self.assertEqual(result["competing_prs"][0]["matching_paths"], [
            "proofs/P.R3.H1.lean", "reductions/P.R3.H1.R2.lean", "statements/P.R3.H1.lean"])
        self.assertNotIn("do not return this", str(result))

    def test_short_gzip_read_keeps_other_inspections(self):
        import gzip

        from lts_mcp.db import http_get_json

        def get(url, timeout):
            if "/8/files?" in url:
                with patch("urllib.request.urlopen") as fetch:
                    response = fetch.return_value.__enter__.return_value
                    response.headers = {"Content-Encoding": "gzip"}
                    response.read.return_value = gzip.compress(b"[]")[:-4]
                    return http_get_json(url, timeout=timeout)
            return self.get(url, timeout)

        result = self.check(get, pr_numbers=[7, 8, 9])
        self.assertFalse(result["verified"])
        self.assertEqual(result["unverified_pr_numbers"], [8])
        self.assertEqual([pr["number"] for pr in result["competing_prs"]], [7, 9])

    def test_supplied_batch_without_search_hit(self):
        self.search = {"total_count": 0, "items": []}
        result = self.check(pr_numbers=[12])
        self.assertTrue(result["verified"])
        self.assertEqual(result["competing_prs"][0]["number"], 12)

    def test_unrelated_hit(self):
        self.files = [{"filename": "proofs/P.R3.H10.lean"}]
        result = self.check()
        self.assertTrue(result["verified"])
        self.assertFalse(result["has_competing_pr"])

    def test_incomplete_pages_changed_refs_and_rate_limits(self):
        for case in ("short", "head", "base", "closed", "limited", "too_many"):
            def get(url, timeout):
                data = self.get(url, timeout)
                if case == "limited":
                    raise urllib.error.HTTPError(url, 429, "slow down", {}, None)
                if isinstance(data, list):
                    return [] if case == "short" else data
                if case in ("head", "base") and self.calls.count(url) == 2:
                    data[case]["sha"] = "changed"
                if case == "closed":
                    data["state"] = "closed"
                if case == "too_many":
                    data["changed_files"] = 301
                return data

            with self.subTest(case=case):
                self.calls.clear()
                result = self.check(get)
                self.assertFalse(result["verified"])
                self.assertEqual(result["unverified_pr_numbers"], [7])
                self.assertIn("blocked_reason", result)

    def test_search_overflow_and_budget(self):
        self.search = {"total_count": 9, "items": [{"number": i} for i in range(1, 8)]}
        result = self.check()
        self.assertFalse(result["verified"])
        self.assertEqual(len(result["inspected_prs"]), 6)
        self.assertEqual(result["unverified_pr_numbers"], [7])

    def test_bad_inputs_do_not_make_requests(self):
        for bad in ([True], [0], ["1"], [1] * 7, "1"):
            with self.assertRaises(ValueError):
                self.check(pr_numbers=bad)
        with self.assertRaises(ValueError):
            self.check(inspect_files=False, pr_numbers=[1])
        self.assertFalse(self.calls)
