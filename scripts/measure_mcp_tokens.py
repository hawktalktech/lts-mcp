#!/usr/bin/env python3
"""Measure standing tools/list token footprint per pack from actual JSON.

Estimate: chars/4. Fails if core exceeds 2,500 estimated tokens.
"""
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from lts_mcp.server import resolve_pack_tools  # noqa: E402

CORE_BUDGET = 2500


def measure() -> dict[str, dict[str, int]]:
    out = {}
    for pack in ("core", "prover", "review", "team", "science", "ops", "desk", "full"):
        tools = resolve_pack_tools(None if pack == "full" else pack)
        raw = json.dumps({"tools": tools}, separators=(",", ":"))
        out[pack] = {"tools": len(tools), "est_tokens": len(raw) // 4, "bytes": len(raw)}
    return out


def main() -> int:
    data = measure()
    print("| Pack | Tools | Est. standing tokens |")
    print("|---|---:|---:|")
    for pack, row in data.items():
        print(f"| `{pack}` | {row['tools']} | {row['est_tokens']} |")
    if data["core"]["est_tokens"] > CORE_BUDGET:
        print(f"core exceeds {CORE_BUDGET} token budget", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
