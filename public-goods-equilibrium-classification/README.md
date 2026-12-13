# Complexity of equilibrium in binary public-goods games

Fix a response sequence T: ℕ → {0,1}. On a finite simple undirected graph, every vertex uses the same strict response: it is active exactly when \(T\) at the number of active neighbors is 1. The decision problem asks whether an equilibrium exists with at least one active vertex. The pattern is fixed; the graph is the input.

## Classification

| Fixed response sequence | Complexity of nontrivial equilibrium existence |
|---|---|
| Nondecreasing or nonincreasing, or either of the two pure alternating sequences | In P |
| Eventually 1, nonmonotone | NP-complete, many-one |
| Eventually alternating with at least one deviation from the pure alternating sequence | NP-complete, many-one |
| Eventually periodic with minimal tail period at least 3 | NP-complete, many-one |
| Not eventually periodic | NP-complete on a bounded-degree input class depending on \(T\), many-one; in particular unrestricted NP-hard |
| Eventually 0, nonmonotone | Prior NP-completeness under polynomial-time Turing reductions |

For any fixed \(T\), the unrestricted decision problem is decidable exactly when the unary bit language \(\{1^k:T(k)=1\}\) is decidable. It belongs to NP exactly when that unary language is in NP and coNP. In particular, the bounded-degree result does not assert unrestricted NP membership for noncomputable patterns.

[Matan Gilboa, ICALP 2024](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ICALP.2024.73) proves the eventual-zero result and states the general infinite-pattern classification as open. The table preserves the difference between that paper's general Turing reduction and the many-one reductions here. No priority claim is made. This package does not address directed graphs, heterogeneous patterns, or indifference between actions.

## Proofs and checks

- [Eventually one](eventually-one/PROOF.md): degree-five SAT gadgets, high girth, and a switch that rules out spurious nontrivial profiles.
- [Periodic tails](periodic-tail/PROOF.md): neutral constraints for all minimal periods at least three, arbitrary finite prefixes, and the parity algorithms.
- [Alternating tails with defects](alternating-defects/PROOF.md): a finite defect implements an exact-one or exact-two constraint; the two leading-one exceptions get explicit gadgets.
- [Nonperiodic patterns and the NP-membership boundary](nonperiodic-and-membership/PROOF.md): bounded reader counts and reductions in both directions to the unary bit tests.
- [Period-three degree bounds](period-three-degree-bounds/PROOF.md): sharper restrictions for the six nonconstant words of period three.
- [Lean: eventually-one reduction](lean-cofinite/README.md): checks the actual graph construction, high girth, the degree-five base bound, the switch and guard branches, and the exact satisfiability-to-equilibrium equivalence. It does not formalize polynomial running time, NP-completeness, or the other rows of the table.

From a fresh extraction, run `bash replay.sh` (Node and SHA-256 tools). It verifies the manifest and exact finite fixtures. These fixtures audit the constructions; the unrestricted claims follow from the proofs, not from a scan. For Lean, follow the pinned dependency instructions in its README and run `bash replay.sh --lean` to include the separate kernel checks.
