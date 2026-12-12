# Terminal Nash equilibria in two-person positive shortest path games

**Claim.** Take a finite two-person shortest path game in which every move has strictly positive cost for both players, and suppose some terminal is reachable from the initial position `s`. Then the game has a Nash equilibrium in pure stationary strategies whose play from `s` reaches a terminal.

This is Conjecture 2, and equivalently the Bi-SP Conjecture 5, of Boros, Elbassioni, Gurvich and Vyalyi, [arXiv:2410.09257](https://arxiv.org/abs/2410.09257). Version 4 (May 2025) states it as open. The journal version is *Dynamic Games and Applications* (2026), doi:10.1007/s13235-026-00699-x. The authors proved it only when at least one player cannot cut the terminals from `s`.

| Part | Status |
|---|---|
| Theorem (paper proof, `note.pdf`) | **PROVED**. The proof originated with an AI system and has had AI review only; no human referee. |
| Lean formalization | **KERNEL-CHECKED**. `TerminatingNash.main_unconditional` proves the terminating Nash theorem without the previous discounted-equilibrium hypothesis. It uses a pinned external Lean proof of Brouwer's theorem. See the scope and replay below. |
| Random-game checks | **CHECKED-NUMERICALLY**. The final Nash test is exact rational arithmetic. The equilibrium search that feeds it is floating point. |

## The proof in three steps

1. Take a stationary equilibrium of the `γ`-discounted game on the vertices that can reach a terminal.
2. Prove that both players' discounted costs are at most `C·Σ_{k≤n} K^k`, where `K` is the largest ratio between the two players' costs on any single arc. The bound holds uniformly in `γ`, even when both players can block termination.
3. Let `γ → 1`. The limiting potentials satisfy the conditions of BEGV Lemma 9, with (L3) weakened to `≥ 0`, which is all their proof uses. Rounding them gives the equilibrium.

## Model review (by Claude, an AI model; not a human referee)

We read the proof against the BEGV model: terminals are the vertices with no outgoing arcs, lassos cost `+∞`, and strategies and deviations are pure stationary. Every step holds.

- **Discounted fixed point.** The Nash-map argument is the standard one. Equivalently, it is the classical Fink–Takahashi theorem.
- **Discount-free bound.** It holds. We re-derived it by a minimum/maximum principle from the first-step equations alone, and the Lean proof uses that derivation.
- **Rounding.** Two kinds of arcs are used: on the play, an arc nonpositive for both players; off the play, an arc nonnegative for the non-owner.
  - Acyclicity follows from player 1's strict potential decrease.
  - The deviation argument covers all stationary deviations, and also history-dependent ones via loop erasure.

Corrections and clarifications relative to the AI draft:

1. **Nonnegative-cycle extension: not claimed.** The draft's extension to nonnegative cycle costs assumes that every lasso costs `+∞`. BEGV instead give zero-cost cycles cost `0`, and NE-free examples exist under their convention. The note claims only the positive-cycle extension.
2. **"Arbitrary start vertices" is not open in the uniform sense; it is false.** A uniform profile that is an equilibrium from every start need not exist (Boros–Franciosa–Gurvich–Vyalyi, IJGT 2024, §6). Our equilibrium depends on `s`.
3. **"More players" is false in general.** There are NE-free three-person positive games (Gurvich–Oudalov 2014). The two-player hypothesis is used exactly once, in choosing an arc nonpositive for the single non-owner.
4. **Unchecked side claim.** The draft's PPAD-membership remark is not reviewed and is not claimed.

## Contents

- `note.tex`, `note.pdf`: the revised note, with statement, proof, relation to BEGV, open questions and a verification summary.
- `lean/`: Lean 4.32.2 + Mathlib 4.32.2.
  - Files: `ResultsNash/Rounding.lean`, `ResultsNash/Limit.lean`, `ResultsNash/JointFixed.lean`, and `ResultsNash/Unconditional.lean`.
  - `STATEMENTS.md` maps each Lean name to the mathematics.
  - `axioms_output.txt`: every listed theorem uses only `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry` and no `native_decide`.
  - Main results:
    - `rounding`: the rounding lemma.
    - `LimitData.toRoundingData`: the averaging step.
    - `DiscEq.bound`: the bound independent of `γ`.
    - `limitData_of_discounted`: the limit `γ → 1`.
    - `main`: the original conditional interface, retained for compatibility.
    - `main_unconditional`: the same theorem under the original graph and cost hypotheses only.
- `checks/check_construction.py`: random small games (2–6 nonterminals, out-degree ≤ 3, loops and parallel arcs allowed). For each game it:
  1. computes discounted equilibria numerically;
  2. checks the bound;
  3. solves the limit identities;
  4. rounds as in the proof;
  5. verifies, by exact brute force over every stationary deviation, that the result is a terminating NE.
- `checks/fixtures/`: six small games.
  - `calibration`, `cycle_small`, `portal_example`, `robust_small` and `rank_small` come from this project's earlier search files.
  - `bfgv_gamma6s` is our reconstruction of the BFGV Figure 6 game, with all costs ×100. As BFGV state, it has no uniform pure NE.
- `checks/out_*.json`: outputs of the runs below.

## Results of the checks (26 Nov 2026)

| Run | Games | Result |
|---|---|---|
| `fixtures` | 6 | Limit rounding is a terminal NE from **every** live start in all 6. On `bfgv_gamma6s` (no uniform NE) the limit profile is mixed, and each start gets its own terminal NE. |
| `hard 600 20261126` (both players can cut `s` from the terminals: the open case) | 600 | 600/600 completed limits. Limit rounding was a terminal NE from every live start in all 600 (85 with a mixed limit profile). Bound (5) held at all 2,296 discounted equilibria computed. Finite-discount rounding was NE at all 1,699 points with γ ≥ 0.99. 104 of 2,400 polishing attempts did not converge. |
| `random 600 20261127` | 600 (464 with `s` live; 36 of these have both players able to cut) | 463/464 completed limits. Rounding was a terminal NE from every live start in all 463 (82 mixed). Bound held at all 1,742 equilibria. 111 polishing attempts did not converge. |

In every run:

- no failure was recorded;
- bound (5) held at every computed discounted equilibrium;
- every limit rounding was an exact terminal NE.

Some floating-point polishing attempts did not converge. Those points are skipped and counted under `polish_failed`. This is a limitation of the numerical solver, not a counterexample.

## Reproduce

```sh
cd checks
python3 check_construction.py fixtures fixtures/*.json
python3 check_construction.py hard 600 20261126     # a few minutes
python3 check_construction.py random 600 20261127
cd ../lean && lake build && lake env lean AxiomCheck.lean
```

Requirements: Python 3 with numpy, scipy and mpmath. The Lean build uses the pinned Mathlib and [fixed-point-theorems](https://github.com/harfe/fixed-point-theorems-lean4/tree/9571dd7e0ff0af9c9e9becb2738a309cf48387c1) dependencies in `lake-manifest.json`. The older `note.pdf` describes the earlier conditional build.

## Literature and priority

The manuscript now traces proper Nash-solvability to Boros and Gurvich and the explicit strong Bi-SP conjecture to Gurvich. It compares the fixed-start result with total-reward, absorbing and quantitative reachability theorems. The search found no earlier proof for general finite digraphs in the stated pure stationary strategies. [Theorem-by-theorem comparison, primary sources and search limits](PRIORITY.md)

## Open checks

- **Bi-SP corollary and Remarks 6–7.** These are short paper arguments and are not formalized.
- **Human read.** No human expert has read the proof.

## Provenance and AI use

The proof originated with an AI system ("Dot"), an AI research session working on 24–25 Nov 2026; its model is not documented. Prepared with AI assistance (Anthropic Claude: Claude Opus 5.5; OpenAI Codex: gpt-6.2-astra) under the author's direction; not independently refereed. These models reviewed the proof (the 25 Nov Codex audit; the 26 Nov Claude review) and wrote the Lean formalization, the checks and this note.

Author: Maxwell Flanagan. Licences: code MIT (`LICENSE`); text and data CC BY 4.0 (`LICENSE-TEXT`).
