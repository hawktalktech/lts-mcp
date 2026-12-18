---
id: lts-paper-and-pr-audit
kind: workflow
pack: review
status: verified
max_tokens: 3000
triggers:
  tags: [audit, pr, paper, fidelity, review]
  imports: []
  errors: [unfaithful, mismatch]
name: lts-paper-and-pr-audit
description: Whole-paper Lean-to-LaTeX fidelity audits, 3-reviewer open-problem checklists, config-vs-runtime operator discipline, PR base vs commit-delta review, ordered patch hunks, event-driven CI snapshots, and cross-platform test guards.
---

# LTS Paper & PR Audit

Use this skill when auditing Lean-to-LaTeX papers, reviewing multi-module open-problem PRs, applying multi-hunk patches, or reporting CI/operator status.

## 1. Whole-Paper Lean ↔ LaTeX Audit

Never audit a paper from its abstract or theorem statements alone. Cross-check **every** Lean module against the LaTeX manuscript:
- **Cutoffs & constants:** Verify every numerical bound, threshold, $N_0$, and exponent matches identically between Lean definitions and LaTeX prose/tables.
- **Primality & domain filters:** Check `Nat.Prime`, positivity (`> 0` vs `≥ 0`), parity, and `Finset` filter predicates for silent off-by-one or vacuous-range mismatches.
- **SPDX & provenance headers:** Confirm SPDX license headers and attribution match repo policy across all new/modified `.lean` and `.tex` files.

### 3-Reviewer Cross-Verification Checklist (Multi-Module Open-Problem Closes)
Before signing off on any multi-module open-problem close:
1. **Reviewer 1 (Spec & Vacuity):** Confirm `Challenge` / `OMA.solution` matches `source_ref` (quantifiers, domains, endpoints, signs) and passes the Vacuity & Trivial-Model Probe.
2. **Reviewer 2 (Axioms & Kernel):** Confirm zero `sorry`, `admit`, `sorryAx`, discovery tactics (`exact?`/`apply?`/`rw?`/`simp?`), or unverified axioms; confirm `type_of%` / `*_eq` bridges are intact.
3. **Reviewer 3 (LaTeX & Artifacts):** Confirm all paper constants, cutoffs, and filters match the verified Lean code and CI artifact SHA256s.

## 2. PR Review, Patching & Operator Status Hygiene

- **PR Base Diff vs. Latest-Commit Delta:** Always distinguish the full PR diff against the base branch (`base..HEAD`) from the latest incremental commit (`HEAD~1..HEAD`). Never approve a PR by inspecting only the latest commit delta.
- **Config-vs-Runtime Separation:** In operator status updates, **strictly separate** configured values (e.g., *"workflow timeout is configured at 30m"*) from observed runtime truth (e.g., *"job ran for 12m40s and exited 0"*). Never report a configured timeout or setting as verified runtime behavior.
- **Strictly Increasing Physical-Offset Patch Hunks:** When editing or patching files, inspect bounded verified slices (`sha256` + `next_offset`) so you never patch against truncated reads, and emit patch hunks in **strictly increasing physical-offset order** with non-overlapping context.
- **Event-Driven CI (`lts_ci_snapshot`):** Use `lts_ci_snapshot` (single ~1 KB call returning active workflow SHA, configured timeout, per-job/step elapsed time, artifact SHA256s, and non-auto-cancelling concurrency warnings) instead of minute-by-minute CI polling loops.

## 3. Cross-Platform & Packaging Guards

- **Windows UTF-8:** Inject `PYTHONUTF8=1` and `PYTHONIOENCODING=utf-8` on Python subprocesses so Lean Unicode symbols (`∀`, `∃`, `ℕ`, `«...»`) never crash under `cp1252`.
- **OS-Guarded POSIX Tests:** Gate `ulimit` and executable-bit (`100755` vs `100644` via `git ls-files --stage`) checks behind POSIX platform guards (`sys.platform != "win32"`) so test suites pass cleanly on Windows and Linux/macOS alike.
