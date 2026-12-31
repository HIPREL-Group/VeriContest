# Review of Rattlecage Agent (Gemini 4 Neon), ProofGen on VeriContest Lite

Entry [`20261229_rattlecage-gemini4neon_proofgen-code-spec_lite`](../../submissions/20261229_rattlecage-gemini4neon_proofgen-code-spec_lite/): the Agent-track ProofGen
(`code_spec`) entry of Rattlecage Agent, version `2026-12-29`, by offlineartisan, on
VeriContest release v2026.10.1 (benchmark revision `0fede470992d79acb7b376fa87a25f78a5ce4a0b`),
[Lite](../LITE.md) split. Submitted in [#9](https://github.com/HIPREL-Group/VeriContest/pull/9).

## Result

| Problems | Passed | Total | Accuracy |
|---|---:|---:|---:|
| Lite | 300 | 300 | 100.00% |
| Lite, LeetCode | 215 | 215 | 100.00% |
| Lite, Codeforces | 85 | 85 | 100.00% |

A problem passes when its program keeps the executable code and the specification of
`code_spec.rs` and verifies with Verus.

## Evaluation

- Artifacts: the submitter's public bundle at
  [`29493e1`](https://github.com/offlineartisan/VeriContest/tree/29493e18f857b47e115a935823e6652bd49d2a37), with one program for each of the 300 problems.
  The maintainers scored the submitted programs; generation was not run again.
- Scorer: `benchmarks/verus/evaluation/score.py` at [`d1a02da`](https://github.com/HIPREL-Group/VeriContest/tree/d1a02da772a4a74d51c15abe186b6a05c301ef37/benchmarks/verus/evaluation),
  setting `agent-proofgen-code-spec-2026-10-1`. Two runs, with 32 and 12 workers, gave
  the same 300 verdicts.
- Verus `0.2026.04.10.01bf489` (toolchain `1.94.0-x86_64-unknown-linux-gnu`)
- Limits: Verification: 600 s with --no-cheating --rlimit 100000; lynette compare: 30 s
- ProofGen does not run the test cases.

## Code and contract check

ProofGen takes its specification from the benchmark, so there is no specification to
review. In addition to `lynette compare -t`, every program was compared with its
`code_spec.rs`:

- The executable code is unchanged in all 300 programs, and no executable function was
  added. All insertions are proof code: loop invariants, `decreases` clauses, `proof`
  blocks, assertions, ghost variables, new `proof` and `spec` functions, `vstd` lemma
  imports, and `else` branches that hold only `proof` blocks.
- The contracts of the 685 executable functions are unchanged, except for a `decreases`
  clause added to seven recursive helpers.
- The 893 specification functions are unchanged, except for termination clauses in three:
  `via` in cf1840C and cf2000D, and `when k >= 2 via` in lc1837, whose entry function
  requires `2 <= k <= 10`.
- The 48 new specification functions are used only in proofs, and none has the name of
  anything used in `code_spec.rs`.
- No program adds `assume`, `admit`, `external_body`, an assumed specification, or any
  other verifier attribute that skips a check. Verus verified every function of every
  program except the empty `main`.

## Trajectories

The bundle has a per-problem log of all 530 verification attempts, the 15 batch sessions,
and the coordinator session. The final programs match the logged passing attempts, and the
logged session steps show no read of the reference proofs or the test cases.

## Limitations

- The review covers the submitted programs and logs. It does not reproduce the
  generation.
- The coordinator log covers the Lite run only. It mentions an earlier trial by the
  submitter on 20 Lite problems, which is not part of this entry.
