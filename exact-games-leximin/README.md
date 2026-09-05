# When does the leximin core allocation pay every richer group its worth?

A classification by group sizes for zero-normalized exact games.

**Status: PROVED** (the proofs are in the paper; the programs corroborate them on finite parameter grids and do not enter any proof). Reviewed by AI models only (Codex and Claude referee passes); no human referee has read it.

## The result
At each cut of the leximin core allocation into poorer and richer players, the richer group gets at least its worth. This paper takes exact games with zero singleton worths and fixes a cut with m poorer and h richer players. Some such game pays the richer group strictly more than its worth at that cut if and only if:
- m ≥ 4 when h = 1;
- m ≥ 3 when h ∈ {2, 3};
- m ≥ 2 when h ≥ 4.

So the exact partition property of Llerena–Mauri holds in every such game with at most four players and can fail with five. The paper also characterizes the block sizes (p, q) for two overpaid richer players (p, q ≥ 1 and p + q ≥ 4). An appendix relates the excess payment at a cut to coalitional monotonicity.

## Contents
- `paper/`: the anonymized manuscript and `manuscript.pdf` (20 pages), rebuilt with no undefined references.
- `supplement/`: exact-arithmetic verifiers (`src/`, `verifiers/`), an independently written checker (`independent_check/`, z3 LRA + `fractions`), the archived outputs and `SHA256SUMS`.
- `checks/`: the 26 Nov 2026 re-run (`exact_driver.log` plus one log/JSON per program).

## What was checked (26 Nov 2026)
| Program | Result |
|---|---|
| `SHA256SUMS` of the original upload ZIP contents | all 26 files OK |
| `verify_unique_richest_family.py` (Prop. 6.1, through 12 players) | verified |
| `verify_two_poorer_rich_family.py` (Prop. 6.2) | verified |
| `verify_three_poorer_boundary_family.py` (Prop. 6.3) | verified |
| `verifiers/part/families_closed.py` (Props. 7.5, 7.6) | ALL CHECKS PASSED |
| `verifiers/cc/verify_monotonicity_example.py` (Example A.5) | counterexample genuine |
| `independent_check/check_manuscript_claims.py` | FAILURES: 0 |
| `independent_check/check_large_core.py` | OVERALL: PASS |
| `run_checks.sh` overall | PASS, 203 s (Python 3.10.14, z3 and scipy from the local environment) |

## Reproduce
```sh
cd supplement && pip install -r requirements.txt && sh run_checks.sh   # about 4–6 minutes
```

## Not included / not done
- No third-party papers. Studený–Kratochvíl (2022) and Llerena–Mauri (2017) are cited only.
- No Lean formalization. The impossibility results are proved by a dual argument in the paper, and a formalization would add little over the exact replays.

## Changes in this copy
The byline, address and e-mail were removed. The AI declaration was shortened to one sentence. In the supplement, the name was removed from `LICENSE` and `README.md` and `SHA256SUMS` was updated for those two files.

## Licence and credits
Code is MIT (`LICENSE`); text and data are CC BY 4.0 (`LICENSE-TEXT`). Prepared with AI assistance (Claude Code, Anthropic; Codex, OpenAI); not independently refereed.
