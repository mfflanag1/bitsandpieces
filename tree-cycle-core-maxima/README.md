# Protecting individual core maxima in multi-sided assignment markets: cycles, trees and subsidies

**Status: PROVED** (proofs in the paper). The supplement corroborates finite cases and no statement depends on it. Reviewed by AI models only (Codex and Claude referee passes); no human referee has read it.

## The result
The setting is multi-sided assignment markets: sectors of equal size joined by a graph, teams with one player per sector, and team worth equal to the sum of the pair values along the graph's edges. The question is what fraction of every player's core maximum a single core allocation can guarantee.

- **Cycles.** If the graph contains a cycle, the guaranteed fraction can be arbitrarily small, even with nonempty core and pair values in {0, 1, 2}. In the triangle market with 3q+1 players per sector it equals 1/(2q+3).
- **Trees.** If the graph is a tree with K sectors, the leximin core allocation gives every player at least 1/K of their core maximum, and 1/K cannot be improved.
- **Paths.** On a path, one core allocation pays a player their marginal contribution and pays every player outside that player's sector at least their payoff at a prescribed core allocation of the market without that player.
- **Subsidies.** With three sectors, the outside subsidy needed to pay everyone one third of their core maximum is less than one third of the grand coalition's worth in every market, and one third is the supremum.

## Contents
- `paper/`: the anonymized manuscript and `manuscript.pdf` (28 pages), rebuilt with no undefined references.
- `supplement/`: supplementary material (`part_A_graphs_trees/`, `part_B_subsidy/`), README, `SHA256SUMS`.
- `checks/`: the 26 Nov 2026 logs, `SUMMARY.json` (part A) and `fresh-check.json` (part B).

## What was checked (26 Nov 2026)
| Check | Result |
|---|---|
| `SHA256SUMS` of the original upload ZIP contents | all 36 files OK |
| Part A, `bash build.sh --smt`: graph dichotomy for 13 (G, q) pairs, triangle simplex for q ≤ 8 with Z3 for q ≤ 4, 120 tree clippings | PASS, all three stages (18.5 s) |
| Part B, `verify.py`: subsidy identities, Proposition 6.9 for ℓ ≤ 12 (3,603,804 triple checks), 12 negative controls | PASS (1.2 s) |

## Reproduce
```sh
cd supplement/part_A_graphs_trees && bash build.sh --smt
cd ../part_B_subsidy && python3 -B -O verification/verify.py --output fresh-check.json
```

## Not included / not done
- No third-party papers. Atay–Núñez (2019) and the others are cited only.
- **Lean formalization** (`lean/`, Lean 4.32.1 + Mathlib; kernel-checked; only the axioms propext, Classical.choice and Quot.sound; no sorry or native_decide). Build it with `lake exe cache get && lake build`.
  - **Certified:** the triangle-market family M_q and the subsidy family M^ℓ for all q, ℓ ≥ 0, and Lemma B.1. There are 18 main theorems (`lean/TreeCycle/Pilot/Main.lean`); the map to the paper is in `lean/PILOT/STATEMENTS_GENERAL.md`. The earlier instance files for q, ℓ ≤ 3 are also included.
  - An independent statement review checked every definition and theorem against the paper (`lean/PILOT/STATEMENT_REVIEW.md`). Its verdict: faithful, with these gaps:
    1. Payoffs, protection levels and subsidies range over ℚ. For M_q and M^ℓ, a standard density argument shows this is equivalent to the real statement, but that argument is not formalized. Lemma B.1 is certified only for rational P, w and pair values.
    2. prop:target: every leximin point pays c_{L₀} exactly 1/(3(q+1)). The existence and rationality of the leximin allocation are cited (Vazirani, Lemma 3), not formalized.
    3. Lemma B.1(a): the exchange inequality (M♮-concavity) of g and of Z ↦ g(E∖Z) is proved for all three valuation types. The step to "fully substitutable" (HKK Def. C.1, via Fujishige–Yang 2003) is cited.
    4. prop:simplex is not certified. Only one direction is proved: solutions of (eq:simplex) give core allocations. The bijection and the dimension 4q+2 are not.
    5. Not covered: thm:class(a) for cycles other than the triangle, thm:class(c), the "Application of Prop. C.2" paragraph, and rem:fractional beyond ℓ = 1.

## Changes in this copy
The byline, address and e-mail were removed. The AI statement was shortened to one sentence. In the supplement, the name was removed from `LICENSE` and `README.txt` and `SHA256SUMS` was updated.

## Licence and credits
Code is MIT (`LICENSE`); text is CC BY 4.0 (`LICENSE-TEXT`). Prepared with AI assistance (Claude Code, Anthropic; Codex, OpenAI); not independently refereed.
