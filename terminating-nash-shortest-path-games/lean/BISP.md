# Bi-SP Conjecture 5: Lean formalization

Run `lake build` and `lake env lean AxiomCheck.lean` from this Lean project. The module is `ResultsNash.BiSP`; the file `bisp_axioms_output.txt` records its two theorem audits.

Source statement: Boros, Elbassioni, Gurvich, Vyalyi, [arXiv:2410.09257v4 §1.2, Conjecture 5](https://arxiv.org/html/2410.09257v4#S1.SS2). The finite part of their set P_i is formally the union over fixed valid opponent-only choices of minimum-cost simple paths to a terminal in the remaining digraph. The infinity symbol is omitted intentionally since Conjecture 5 asks for a finite common path.

- `TerminatingNash.biSP_conjecture5` proves the intersection is nonempty for strictly positive real costs and a terminal reachable from the designated start in the finite directed multigraph. No `Nonempty E` assumption: if there are no arcs, the common path is the empty path and opponent strategies are vacuous.
- `TerminatingNash.terminalNE_iff_common_finiteShortestPath` proves both directions of the equivalence in the original full-profile model, with `Nonempty E` needed only to make that model's full function to E possible. This equivalence is not restricted to positive costs because it compares only terminal finite deviations and finite paths in this formal model.
- No history-dependent-deviation or positive-cycle extension is claimed here. The optional path starts at the fixed designated vertex; there is no universal uniform strategy claim.

Test environment: Lean v4.32.2, compiler commit f3b06c705e6c85f5314019d5d3baab0fec5b580c, Mathlib 905b95818eb32af7874a58b427f50c1711a5e96c, Brouwer dependency harfe/fixed-point-theorems-lean4 9571dd7e0ff0af9c9e9becb2738a309cf48387c1. Both theorems checked against the compiled first approval build and use only propext, Classical.choice, Quot.sound. See bisp_axioms_output.txt.
