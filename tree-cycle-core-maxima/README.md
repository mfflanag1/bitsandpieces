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
- **[Protected path entry in Lean](lean-path-entry/).** Standalone Lean 4.32.2 replay of the full path-entry theorem, with arbitrary entrant sector and prescribed old core payoffs. This does not replace the original Lean 4.32.1 project or formalize the separate subsidy theorem.
- **Lean formalization** (`lean/`). Lean 4.32.1 + Mathlib. Kernel-checked, with axioms `propext`, `Classical.choice` and `Quot.sound` only, and no sorry or native_decide. Build with `lake exe cache get && lake build`.
  - **Certified, for all q, ℓ ≥ 0 and over ℝ:**
    - lem:triangle;
    - prop:target, including existence of the leximin allocation (`TreeCycle.Gaps.Main.triangle_targetR`);
    - prop:rho-triangle, with eq:ideals and thm:class(b);
    - prop:family, with eq:familyvalues;
    - thm:class(a), for every finite graph containing a cycle, including c(G) = R(G) = 0;
    - the example half of thm:class(c): c(G) ≤ R(G) ≤ 1/K for every connected G with K ≥ 2;
    - prop:simplex, over ℚ;
    - Lemma B.1.

    ρ and s are stated as an attaining point plus a bound for every core-maximum vector. The main theorems are in `lean/TreeCycle/Pilot/Main.lean` and `lean/TreeCycle/Gaps/Main.lean`. The mappings to the paper are `lean/PILOT/STATEMENTS_GENERAL.md` and `lean/TreeCycle/Gaps/STATEMENTS.md`.
  - **Independent statement reviews** (`lean/PILOT/STATEMENT_REVIEW.md`, `lean/PILOT/STATEMENT_REVIEW_GAPS.md`) found the statements faithful, with these gaps:
    1. thm:class(c) lower bound (prop:leximin with lem:tree-core, lem:cut, lem:clip, prop:sector): not formalized.
    2. prop:simplex: certified for the rational core only; the real core is not parametrised.
    3. Lemma B.1: certified only for rational P, w and path matrices.
    4. B.1(a): M♮-concavity is proved; the step to "fully substitutable" (HKK Def. C.1, via Fujishige–Yang 2003) is cited.
    5. Not covered: the "Application of Proposition C.2" paragraph, and rem:fractional beyond ℓ = 1.

## Changes in this copy
The byline, address and e-mail were removed. The AI statement was shortened to one sentence. In the supplement, the name was removed from `LICENSE` and `README.txt` and `SHA256SUMS` was updated.

## Licence and credits
Code is MIT (`LICENSE`); text is CC BY 4.0 (`LICENSE-TEXT`). Prepared with AI assistance (Claude Code, Anthropic; Codex, OpenAI); not independently refereed.
