# Rattlecage Agent (Gemini 4 Neon) — VeriContest Lite ProofGen (code_spec)

## System and generation

- **System:** Rattlecage Agent (autonomous cleanroom proof-synthesis workflow running in T3 Code / Antigravity harness).
- **Model:** `gemini-4-neon` (high reasoning effort).
- **Cleanroom isolation:** Before generation, only the 300 `code_spec.rs` files for the `lite` split (`85` Codeforces + `215` LeetCode) were copied into a standalone `inputs/` directory. Agents never read `verified.rs`, `submissions/`, `description.md`, or testcases.
- **Execution schedule:** The 300 Lite problems were balanced by byte size into 15 disjoint batches of 20 and solved by 15 cleanroom subagents (5 concurrent workers, up to 6 verifier-guided repair attempts per problem inside each batch), followed by targeted coordinator repair on the 4 remaining/slow edge cases (`leetcode/lc1925`, `codeforces/cf688A` after matching official `vceval.checks.lynette_compatible`, `leetcode/lc53`, and opaque-lemma refactoring of `leetcode/lc1438` to drop SMT time from `36.3 s` to `0.80 s`).
- **Feedback used:** Only `lynette compare -t` (with official `vceval.checks.lynette_compatible`, `30 s` per-check timeout) and `verus --no-cheating --rlimit 100000` (`120 s` per-check timeout) via `check_verus.py`, which logged every attempt to `traces/<family>/<problem>.jsonl`. No per-problem wall-time limit was enforced.

## Evaluation

Scored with the unmodified official evaluator (`benchmarks/verus/evaluation/score.py`, commit `d1a02da772a4a74d51c15abe186b6a05c301ef37`, `evaluator_dirty: false`):

```bash
benchmarks/verus/.venv/bin/python benchmarks/verus/evaluation/score.py \
  --task ProofGen \
  --input-mode code_spec \
  --split lite \
  --outputs artifacts \
  --out official_eval \
  --workers 12 \
  --artifact-prefix artifacts/
```

- **Result:** **300 / 300 (100.0%)** automatic pass (`verus --no-cheating --rlimit 100000` + `lynette compare -t`), `wall_time_sec: 13.5 s`.
- **Verus version:** `0.2026.04.10.01bf489` (`1.94.0-x86_64-unknown-linux-gnu`, Linux x86-64).
- **Anti-cheat check:** `0 / 300` files add `assume(`, `admit(`, `external_body`, `external_fn_specification`, `verifier::external]`, `assume_specification`, or `unsafe`.

## Artifacts

- `artifacts/{codeforces,leetcode}/*.rs` — all 300 final verified programs.
- `logs/{codeforces,leetcode}/*.json` — all 300 official `score.py` evaluation logs.
- `traces/{codeforces,leetcode}/*.jsonl` — per-problem attempt trajectories (every candidate snapshot, SHA-256, `lynette` result, `verus` stdout/stderr, elapsed time, and repair note).
- `traces/sessions/batch_01..15.jsonl` — complete, untruncated model-call and tool-call session logs for all 15 batch agents (`1,427` records, `0` truncated fields, including per-call token counts).
- `traces/sessions/coordinator.jsonl` — complete, untruncated coordinator session log covering the entire VeriContest Lite run (`step_index` 587–736, `150` records, `0` truncated fields), including cleanroom setup, batch dispatch, all 4 targeted coordinator repairs (`leetcode/lc1925`, `codeforces/cf688A`, `leetcode/lc53`, `leetcode/lc1438`), official `score.py` evaluation, and bundle assembly (unrelated earlier/later benchmark tasks in the same multi-benchmark chat thread are excluded).
- `usage.json` — aggregate attempt and token-usage statistics across all 15 batch sessions and the coordinator session.
- `results.jsonl`, `summary.json`, `check_verus.py` — official scorer outputs and cleanroom verifier script.
