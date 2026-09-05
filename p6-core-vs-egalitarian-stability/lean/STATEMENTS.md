# Lean statements: "Core stability does not imply egalitarian stability"

Lean 4.32.1 + Mathlib (v4.32.1 tag, pinned in `lake-manifest.json`). Library `ResultsWave1`, namespace `P6`.

- **Build:** `lake build` (about one minute once Mathlib is built).
- **Axioms:** `lake env lean PrintAxioms.lean`. Output is in `axioms_output.txt`: all 45 listed results depend only on `propext`, `Classical.choice` and `Quot.sound`.
- **No** `sorry`, `admit`, `native_decide` or new axioms.

Finite computations (worths, the rounds of the procedure, the claims) are checked by `decide +kernel`, which evaluates in the Lean kernel.

## Conventions

- **Players.** Players are `Fin n`, and **paper player `i` is index `i - 1`**. For example, the paper's coalition `15` is `{0, 4}`.
- **Games and allocations.** A game is a function `Finset (Fin n) → ℝ`, and allocations are `Fin n → ℝ`, as in the paper.
- **Rational inputs.** The example games are entered over `ℚ` and read over `ℝ` through `castGame`. `egalitarianStable_cast` proves that egalitarian stability is the same over `ℚ` and over `ℝ`, so the kernel computations over `ℚ` transfer to the real games.
- **The procedure** (Section 2.2) is defined in `Procedure.lean`, exactly as in the note:
  - `chi` is the claim χ, and `mx` is the maximum `m_i = max_{T∋i} χ_i(T)`.
  - `adm` is the admissible collection `A^k`: nonempty `S` with `Σ_{i∈S} χ_i(S) = v(S)` and `χ_i(S) = m_i` for all `i ∈ S`.
  - `step` performs one round: `P^k = ⋃ A^k`, and `γ_i := m_i` for the newly fixed players.
  - `round v k` is the state after round `k`, and `admColl v k` is `A^k`.
  - `IsTerminal v k` says that `k` is the first round `k ≥ 1` with `P^k = N`.
  - `EgalitarianStable v` says that `N ∈ A^{k̄}`.
  - `claims v k̄` is `γ̂`.
- **Section 2.1 definitions** are in `Game.lean`: `UpperCore`, `Core`, `Imputation`, `Dominates`, `HasStableCore`, `IsExact`, `LargeCore`, `IsMonotone`, `IsSuperadditive`, and `translate w c` (that is, `w + c`).

## Statement map

| Lean name | Paper | Fidelity |
|---|---|---|
| `not_stable_of_claims_sum_gt` | Lemma 1 | as stated |
| `not_stable_of_claims_sum_ne` | Lemma 1 | slightly stronger: `γ̂(N) ≠ v(N)` suffices |
| `mem_core_translate`, `mem_imputation_translate`, `dominates_translate`, `isExact_translate`, `hasStableCore_translate` | Lemma 2 | Core, imputations and domination are translated exactly. Exactness and stable cores are proved in the direction `w ⇒ w + c`; the converse is the same lemma applied with `-c` |
| `existence` | Proposition 1 | full statement (`n ≥ 1`): monotone, `q(N) > 0`, not egalitarian stable; stable core, exactness and superadditivity carry over |
| `gen2_exact`, `gen2_monotone`, `gen2_superadditive`, `left_mem_core`, `right_mem_core` | Lemma 3 | **weakened** to `|Q| = 2`, which covers every use in the note (`v`, `w`, `v_t`, `u`) |
| `v_exact`, `v_monotone`, `v_superadditive`, `A_mem_core`, `B_mem_core`, `v_univ` | text after (1) | as stated |
| `xt_mem_core`, `core_v` | (2), Proposition 2 | as stated: `Core(v) = {x_t : 0 ≤ t ≤ 1}` |
| `pair_bounds` | Lemma 4 | **restated**, in the form used in the proof of Theorem 1: an imputation not dominated by any core allocation satisfies the five pair inequalities. The proof builds the dominating `x_t` of Lemma 4 |
| `v_stableCore` | Theorem 1 (stable core) | as stated; the direct proof of the note |
| `main` | **Theorem 1** | as stated: exact, monotone, superadditive, stable core, not egalitarian stable |
| `round1_maxima` | §4.2 round-1 maxima | `(3/2, 5/4, 4/3, 5/4, 3/2, 3/2)` |
| `admColl_one`, `round1_fixed` | Table 1, round 1 | `A^1 = {15, 56}`; players 1, 5 and 6 are fixed at 3/2 |
| `round2_maxima` | §4.2 round 2 | maxima 1/2, 1 and 1/2, attained at `12`, `135` and `14` |
| `admColl_two` | Table 1, round 2 | `A^2 = {12, 14, 15, 56, 135, 1256, 1456}` |
| `isTerminal_two`, `claims_v`, `claims_v_sum`, `univ_not_mem_admColl_two` | (3) | two rounds; `γ̂ = (3/2, 1/2, 1, 1/2, 3/2, 3/2)`; `γ̂(N) = 13/2 > 6`; `N ∉ A^2` |
| `vq_not_egalitarianStable`, `v_not_egalitarianStable` | (3) with Lemma 1 | as stated |
| `claims_mem_upperCore`, `v_not_largeCore` | paragraph after (3) | `γ̂ ∈ UC(v)` is checked directly for this game (the note cites DBH 2017 for the general fact); the core of `v` is not large |
| `u_exact`, `u_trace`, `u_isTerminal_one`, `u_not_egalitarianStable` | §2.3 (the five-player game of Mauri Masdeu) | `u(N) = -1`; `A^1 = {1, 12, 13, 124, 125}`; one round; `γ̂ = 0`; exact and not egalitarian stable. The note claims nothing new here |
| `v_eq_translate_w`, `w_trace`, `w_egalitarianStable`, `w_exact`, `w_stableCore` | proof of Corollary 2 | round 1 fixes players 5 and 6 at 1 through `56`; round 2 admits `N`; claims `(1/2, 1/2, 1/2, 1/2, 1, 1)` |
| `corollary2` | **Corollary 2** | instance form: `w` is exact, has a stable core and is egalitarian stable; `w + c` is exact, has a stable core and is not egalitarian stable |
| `translate_neg_core_stable`, `v_minus_xt` | remark after Corollary 2 | general: for `x ∈ Core(g)`, the game `g - x` is egalitarian stable |
| `vt_properties` | Proposition 3, first sentence | all `t ≥ 0`: `v_t` is exact, monotone, superadditive and has a stable core |
| `ray_zero`, `ray_one_third`, `ray_two_thirds`, `ray_four_fifths`, `ray_one`, `ray_three_halves`, `ray_three`; `RaySample.stable_iff`; `ray_groups` | Proposition 3, claims formula | **weakened to spot checks** at `t ∈ {0, 1/3, 2/3, 4/5, 1, 3/2, 3}`. At each point: the terminal round, the displayed claims, and "egalitarian stable iff `t = 0`". `ray_groups` checks the round groups `56∣13∣24`, `56∣1∣234` and `15∣36∣24` at one point of each open interval. `vtq_cast` identifies the rational and real `v_t` |

## Not formalized

- **Corollary 1 (sharpness: six is the minimum).** It is not a finite statement. It rests on two cited theorems:
  - Estévez-Fernández (2012): with at most five players, a stable core is large;
  - Dietzenbacher (2021, Theorem 3.5): a large core implies egalitarian stability.

  Neither is formalized here.
- **Proposition 3 for all `t ≥ 0`.** This is parametric; the note itself relies on a computer check over 37 intervals. Only the spot checks above are certified.
- **Prior-literature statements:**
  - invariance under constant shifts (opening of Section 5);
  - `Â = {S : γ̂(S) = v(S)}`;
  - DBH Lemma 3.2;
  - that `w` is the game of Shellshear and Sudhölter up to relabelling;
  - the existence of six-player stable, non-large games of van Gellekom et al.

  (The game `v` itself is a formally verified example of a stable, non-large core: `v_stableCore` and `v_not_largeCore`.)
