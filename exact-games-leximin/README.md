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
- `paper/`: the manuscript (`manuscript.tex`) and `manuscript.pdf` (20 pages), rebuilt with no undefined references.
- `supplement/`: exact-arithmetic verifiers (`src/`, `verifiers/`), an independently written checker (`independent_check/`, z3 LRA + `fractions`), the archived outputs and `SHA256SUMS`.
- `checks/`: the 26 Nov 2026 re-run (`exact_driver.log` plus one log/JSON per program).
- `lean/`: the Lean formalization (see below), with `STATEMENTS.md` and `STATEMENTS_EARLIER.md` (Lean name to paper map), `STATEMENT_REVIEW.md` (a model review of the statements), `Audit.lean` and `BUILD_AND_AXIOMS.txt`.

## What was checked (26 Nov 2026)
| Program | Result |
|---|---|
| `SHA256SUMS` of the original supplement ZIP contents | all 26 files OK |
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

## Lean
Formalized for all parameters: Propositions 6.1–6.3, 7.5 and 7.6 (the realizing families, including integrality and, for Section 6, indecomposability); Theorem 2.4 "if" for every pair; Theorem 2.5 in full; Lemmas 3.1–3.3, 4.1, 5.1, 5.3, 7.2, 7.3; Corollary 4.4; Propositions 5.2, 7.1, 7.4; Example 2.7; Example A.5; Lemma A.2(i) and Propositions A.3–A.4. Lean 4.32.1 + Mathlib; no `sorry`, `admit` or `native_decide`, and every listed result depends only on the standard axioms `propext`, `Classical.choice` and `Quot.sound` (`lean/BUILD_AND_AXIOMS.txt`). The statements were compared with the paper in a model review (`lean/STATEMENT_REVIEW.md`, verdict YES-WITH-STATED-GAPS); no human has checked them.

Gaps. (1) Theorem 2.4 "only if" is proved for every pair except (m,h)=(2,3): Proposition 5.5 is formalized only for |H|=2. Lemma 4.2, Theorem 4.3, Proposition 4.5, Corollary 4.6 and Lemma 5.4 are not formalized (Mathlib has no finite Farkas lemma). (2) As stated in Lean, the "only if" directions of Theorems 2.4 and 2.5 assume the game is integer-valued (and, for 2.4, indecomposable). The underlying lemmas hold for all zero-normalized exact games. (3) Theorem 2.2 (Llerena–Mauri) is not proved. Its Lorenz half is an explicit hypothesis of Lemma 2.3 and of Corollary 2.6's "not an exact partition game" and Lorenz clauses. The Dutta–Ray clause of Corollary 2.6 is not stated. (4) The existence of the leximin core allocation is assumed, not proved. (5) Not formalized: Lemma A.2(ii) and the introduction's large-core vertex enumerations. (6) Lean's game type does not fix v(∅)=0. The realizing games are lower envelopes, where v(∅)=0 holds by definition.

Build:
```sh
cd lean && lake exe cache get && lake build
lake env lean Audit.lean   # prints the axioms of every main theorem
```

## Not included / not done
- No third-party papers. Studený–Kratochvíl (2022) and Llerena–Mauri (2017) are cited only.

## Changes in this copy
The byline, address and e-mail were removed. The AI declaration was shortened to one sentence. In the supplement, the name was removed from `LICENSE` and `README.md` and `SHA256SUMS` was updated for those two files.

## Licence and credits
Code is MIT (`LICENSE`); text and data are CC BY 4.0 (`LICENSE-TEXT`). Prepared with AI assistance (Claude Code, Anthropic; Codex, OpenAI); not independently refereed.
