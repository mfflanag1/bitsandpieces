# What a proof of binary Goldbach at a prescribed even number must use

**A parity barrier and the cost of erasing a centre.** Author: Maxwell Flanagan. Draft of 25 November 2026.

Fix a large even integer N. The paper studies sets F of exactly π(N) integers below N, no two of which sum to N ("pair-free"), that imitate the primes below N. Any statistic on which such an F agrees with the primes cannot by itself certify a Goldbach pair at N. Nothing here proves or disproves anything about Goldbach's conjecture. The results delimit what a proof must contain.

## Main statements

Numbering follows `paper/obstruction.pdf`. L = log N, U = 𝔖(N)N/L², and d = d(N) is the number of Goldbach pairs of N.

1. **Barrier (Thm 3.1, Cor 4.1).** For every large even N there are pair-free sets of size π(N) that agree with the primes in every reduced residue class and every initial segment, to every modulus level N^σ with σ < 1/2 and every power-of-log accuracy. On these sets every element with rough reflection N − a has λ(N − a) = +1. They differ from the primes in at most (2e^{−γ} + o(1)) g U log log N places, for any g → ∞.
2. **Minimum prime edits (§5).**
   - Thm 5.2: at the Bombieri–Vinogradov level, a class-matched pair-free set at a centre with d ≥ δU must delete ≫ d/log(2/δ) primes beyond one per pair.
   - Prop 5.5 (wheel): an explicit construction attains the combinatorial minimum of d deletions and d insertions at every even n ≥ 516.
   - Prop 5.7: the Titchmarsh divisor sum Σ_F τ(N − a) shifts by at least 2(d + b) − 3 − s − Σ_{H'}(τ(N − t) − 2).
   - Cor 5.8 (`cor:titch`): assuming the Assing–Blomer–Li asymptotic (Input ABL), Σ_F τ(N − a) ≥ 𝓜(N) + δ²U/2.
3. **Quarter-power threshold (Thm 6.1).** Reflected divisor statistics weighted by logarithms can be preserved row by row by an erasure of all Goldbach pairs exactly up to the quarter power N^{1/4}. At the quarter power this fails at a positive proportion of centres.
4. **Finite rigidity (§7).** Let K(t) = Σ_{d | t, d ≤ √N} c_d be a divisor polynomial with c₁ = 1.
   - Thm 7.1: on eight explicit rows at N = 142590, 143010 and 148470, max |K| ≥ 1/10, and this is sharp.
   - Remark 7.2(1): with a ninth, prime row, the bound is 1/11.
   - Remark 7.3: at the two dyadic centres N = 2²³ and 2²⁴ there are twelve rows each, with sharp constants 1/17 and 1/15.
5. **Dyadic fibre range (Prop 8.1).** For N = 2^k ≥ 8 the pair counts compatible with a fibre profile form exactly an interval [L_f, U_f]. For the odd primes this interval is [91, 963] at 2^16 and [642, 9684] at 2^20.
6. **Sparse weighting (Thm 9.1).** A fixed {0,1,2}-weighting of the primes, with total edit o(x), erases infinitely many centres while matching centred progression counts to level N^{1−σ}.

## Status

| Category | Result | Lean name(s) / remark |
|---|---|---|
| **Lean-certified** | Prop 8.1 (dyadic fibre range), for every N with 8 ∣ N | `DyadicRange.range_iff_pow_two`, `range_iff`, `upper_sub_lower`, `pairCount_eq_card_powersetCard`, `pairCount_eq_sum` |
| **Lean-certified** | Thm 7.1, eight rows at three centres, bound 1/10, sharp; Remark 7.2(1), nine targets, bound 1/11, sharp | `EightRow.rigidity_N`, `sharp_N`, `nine_N`, `nine_sharp_N`, `rows_actual_N`, `classes_N` for N ∈ {142590, 143010, 148470}; `dual_identity`, `rpow_lt_D` |
| **Lean-certified** | Remark 7.3, twelve rows at 2²³ and 2²⁴: nonvanishing, the bounds 1/17 and 1/15, and their sharpness | `EightRow.graph_obstruction8388608`, `graph_obstruction16777216`, `graph_quant8388608`, `graph_quant16777216`, `graph_sharp8388608`, `graph_sharp16777216`, `graph_actual*`, `graph_classes*` |
| **Lean-certified** | Prop 5.5 (wheel, every even n ≥ 516) | `Wheel.F_ge_15`, `F_530`, `F_add_210`, `bb_sub_rr`, `primePairs_add_seven_le`, `wheel_model` |
| **Lean-certified** | Lemma 5.1 and the combinatorial steps of Thm 5.2 (Step 1, inequality (5.2), the 2^ω sum and ω-tail of Step 4, the 1/ε mark count of Step 5) | `EditCost.change_count`, `conservation`, `detect_bound`, `sum_two_pow_omega_le`, `sum_omega_tail_le`, `card_dvd_le_omega`, `pow_card_le_of_dvd` |
| **Lean-certified** | Prop 5.7 (Titchmarsh shift) and its minimum-edit case; the comparison with Σ_{p<N} τ(N − p), with no analytic hypothesis | `EditCost.titchmarsh_shift`, `square_reflections_le`, `minimum_edit_shift`, `budgeted_shift`, `prime_sum_comparison_sharp`, `prime_sum_comparison`, `prime_sum_comparison_literal`, `prime_sum_comparison_main_term` |
| **Conditional (Lean-certified implication)** | Cor 5.8 (`cor:titch`), with Input ABL as an explicit hypothesis | `EditCost.titchmarsh_corollary`, with helper lemmas `eventually_budget_real` and `eventually_titch_budget`. The hypothesis is the ABL bound for one exponent A > 2, which is weaker than the paper's "every A". It also assumes U(N) ≥ N/log²N eventually. 𝓜 and U are arbitrary functions in Lean. **Not formalized:** ABL itself, the explicit main term 𝓜(N), and 𝔖(N) ≥ 1, which is needed to instantiate U = 𝔖N/L². |
| **Written proof only** | Thm 3.1 (barrier) and Cor 4.1 | Not formalized. The set-theoretic part is elementary but has not been done. The analytic content (A4) relies on Granville–Shao, the fundamental lemma and Bombieri–Vinogradov. |
| **Written proof only** | Thm 5.2 (edit-cost lower bound, "EDIT_COST") | Only the combinatorial steps are in Lean. The steps that use BV, Siegel–Walfisz, the linear sieve and Mertens are written proof only. |
| **Written proof only** | Thm 6.1 (quarter-power threshold) and Lemmas 6.2, 6.3 | Not formalized. |
| **Written proof only** | Thm 9.1 (sparse weighting) and Lemma 9.2 | Not formalized. They use Davenport's bound and Bombieri–Vinogradov. |
| **Not proved** | §10 "Statements in outline" (10.1–10.7), including the density-one rigidity statement 10.7 | These are outlines. 10.7 depends on estimates that have not been audited. The finite theorems of §7 give no lower bound for a positive proportion of rows as N grows. |
| **Inputs not re-read** | Fundamental lemma (IK Lemma 6.3), Davenport's bound for λ, maximal BV | Used in their standard forms and not re-read in print (§12). The statements of Granville–Shao and of ABL Thm 1.1 were checked against their arXiv texts. Their proofs were not checked. |

**Included toolkit material (separate result).** `lean/GoldbachObstruction/Ceiling.lean` is part of this Lean project but is not used by the paper. It contains a cube-root level-ceiling result: `Ceiling.level_ceiling` (u+v+w < 153/256 under Lichtman's four slot inequalities with θ = 7/32), `level_ceiling_sharp`, `forbidden_intervals`, `theoremA`, `theoremA_family`, `quartet_uncovered` and `quartet_descendants`. Its predicate `Covered` encodes a fixed list of published inputs (BV, Maynard Thm 1.2, Polymath/Stadlmann, Type I, double-divisor, Lichtman Prop 5.2). Lean checks the logic given that encoding. Whether each branch is the strongest form of its published theorem is a modelling claim, and it was not re-read against the sources. The theorem says "no input in this list covers", not "no method covers".

## How to verify

Lean (Lean 4.32.1, Mathlib v4.32.1, pinned in `lean/lake-manifest.json`):

```
cd lean
lake exe cache get && lake build && lake env lean Audit.lean
```

`Audit.lean` runs `#print axioms` on 69 headline declarations. Each must report only `[propext, Classical.choice, Quot.sound]`. The sources contain no `sorry`, `admit`, `axiom` declaration or `native_decide`. The module `GoldbachObstruction/Axioms.lean` is an audit file: it contains only `#print axioms` commands and declares no axioms.

Paper: `cd paper && latexmk -pdf obstruction.tex`.

Checks (exact integer and rational arithmetic):

```
cd checks
python3 -I -B check_finite.py        # standard library only
python3 -I -B check_rows_sharp.py    # needs numpy + scipy, used only to guess LP certificates, which are then verified exactly
```

Saved outputs are in `checks/*.out`. `VERIFICATION.md` records the replay done in staging. `SHA256SUMS` covers every file.

## Layout

- `paper/`: LaTeX sources (`obstruction.tex` with `sec_*.tex` and `bib.tex`) and the compiled `obstruction.pdf`.
- `lean/`: Lake project. The library root is `GoldbachObstruction.lean` and the audit is `Audit.lean`.
- `checks/`:
  - `check_finite.py` covers the wheel, the Titchmarsh shift and the exact N = 100 maximum, the eight-row certificates and the dyadic range.
  - `check_rows_sharp.py` independently recomputes the row data and the exact minimax constants 1/10, 1/17 and 1/15.

## Prior art (caveats)

Sources read in full text:
- Ford–Maynard, arXiv:2407.14368;
- Friedlander–Iwaniec, math/9811186;
- Ford, math/0401215;
- Alsetri–Shao, arXiv:2405.18576v2;
- Tao's blog posts of 2007 (parity), 2012 (circle method, "redacted primes") and 2014 (bounded-error Goldbach).

Huang–Li, arXiv:2005.03811, was read in part. Murty–Vatwani and Mangerel (arXiv:2404.12117, 2412.17199) were seen only through abstracts or secondhand quotes. Salazar, arXiv:2611.10059, was seen only as an abstract. *Opera de Cribro* (ch. 16, "Asymptotic sieve and the parity principle") was **not read**. The statements of Granville–Shao and Assing–Blomer–Li were checked from source.

"Not found" below means not found in these sources or in targeted searches. It is not a novelty claim. No human specialist has screened any of it.

- **Thm 3.1 (barrier).** The mechanism is partly known: Selberg's 1 + λ example, Bombieri's asymptotic sieve, Ford–Maynard Thm 2.1, and Tao's 2014 heuristic weight 1 − λ(n)λ(N − n). The paper presents the theorem as a consolidation. Its specific form was not found: exact mass π(N), pair-free at a prescribed N, class-matched, and with an explicit edit cost.
- **Thm 5.2 (edit-cost lower bound).** Not found. The closest source is Tao's 2012 "redacted primes" heuristic, which deletes without replacing and makes no edit count.
- **Prop 5.5 (wheel) and Prop 8.1 (dyadic range).** Elementary observations. No claim is made.
- **Prop 5.7 (Titchmarsh shift).** The inequality is elementary and was not found in this form. Low weight.
- **Thm 6.1 (quarter-power threshold).** Not found. No source read addresses rowwise reflected tests.
- **Thm 7.1 (eight-row certificates).** Not found. Salazar's prime sets that eliminate every representation of N are tangential.
- **Thm 9.1 (sparse weighting).** Nothing rigorous was found. The shape is like Ford's 2005 {0,1,2}-valued sequences, and the idea is like Tao's 2014 weight.
- **Huang–Li.** Whether one construction matches both source classes below level 1/2 and reflected classes below level 1 is unchecked. Such a construction would bear on the Huang–Li "levels sum > 1" threshold. **Not claimed.**

Still open before circulation: read *Opera de Cribro* ch. 16 and Murty–Vatwani in full, and ask a sieve or parity specialist whether Thm 3.1 or Thm 5.2 in this exact form is folklore.

## Provenance and AI disclosure

Produced with substantial assistance from AI systems (Anthropic Claude, OpenAI Codex), which proposed constructions and drafted proofs, Lean code and checkers. All review to date is by AI systems; no human specialist has refereed this work. The Lean statements are kernel-checked; the written proofs are not.

The Lean modules `PrimeSumComparison.lean`, `DyadicGraphQuant.lean` and `TitchmarshCorollary.lean` were added in an AI review pass. All other modules are byte-identical to the original formal project. In staging, the manuscript's formal-verification section (§12), Remark 7.2(2) and the new Remark 7.3 were updated to match this Lean project. The draft placeholders were removed from the acknowledgement. No other mathematics was changed.

## License

Code (Lean, Python) is MIT. Text and figures are CC BY 4.0. See `LICENSE`.
