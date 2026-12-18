---
id: lts-verifier-comparator
kind: workflow
pack: prover
status: verified
max_tokens: 3000
triggers:
  tags: [verifier, comparator, kernel, axioms]
  imports: []
  errors: [sorryAx, kernel, comparator]
name: lts-verifier-comparator
description: Hardened verification for standalone Lean comparator, NanoDa, and MathDB pipelines — definition_names hole-only rule, negative False→True fixtures, producer/consumer CI splits, NanoDa stack limits, and inner-verdict checks.
---

# LTS Verifier & Comparator Discipline

Use this skill when working on standalone `comparator.json` workspaces, `NanoDa` exports, `match-axioms`, or Lean verification CI pipelines.

## 1. `definition_names` Hole-Only Rule & Negative Fixture

- **`definition_names` is strictly for solution holes** (e.g. `Solution.f` or user-supplied witness definitions).
- **Fixed `Challenge` predicates MUST undergo full body comparison.** Never add fixed `Challenge` predicates to `definition_names` — doing so silently bypasses specification checking.
- **Mandatory Negative Fixture (`False → True`):** Every comparator test suite must include a negative fixture that mutates a fixed `Challenge` predicate from `False` to `True` (or weakens a spec) and asserts:
  - `exit == 1`
  - Exact error substring `"Const does not match"` in output.

## 2. Producer / Parallel-Consumer CI Split

Avoid redundant Lean exports and re-parses in CI:
1. **Producer stage (once):** Export the Lean environment once → package as a `.tar` + **SHA256 checkpoint** artifact.
2. **Parallel consumer stage:** Fan out independent consumers against the exact SHA256-verified `.tar`:
   - `match-axioms` (parse-once mode)
   - `NanoDa`
   - `Lean kernel` replay

Never run independent full `lake build` / export steps per consumer job.

## 3. NanoDa `exit 134` Stack Overflow Fix

- `NanoDa` can abort with `exit 134` (`SIGABRT` / stack overflow) on deep proof terms.
- **Do NOT rely on `RUST_MIN_STACK`** — it only affects spawned worker threads and **does NOT raise the main-thread stack**.
- **Required fix:** Wrap the `NanoDa` invocation in a subshell with an explicit main-thread stack increase:
  ```bash
  (ulimit -s 262144 && exec nanoda ...)
  ```
- Keep `ulimit` inside POSIX-guarded paths or subshells so cross-platform test runners on Windows do not break.

## 4. Inner Verdict & Process-Group Safety

- **Never trust an outer wrapper `exit 0`.** CI runners, timeouts, and Python/shell wrappers can mask truncated or aborted verifier runs.
- **Fail-closed verdict check:** Require **both**:
  - Inner `exit_code == 0`
  - `stop_reason == null` (or `None`)
- When running `LTS_VERIFY_CMD` or heavy `lean`/`lake` subprocesses locally, launch in a new POSIX session (`start_new_session=True`) and reap the entire process group (`os.killpg`) on timeout so 5–9 GB zombie `lean` processes do not linger.
