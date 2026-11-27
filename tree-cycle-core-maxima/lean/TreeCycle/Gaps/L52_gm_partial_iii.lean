import TreeCycle.Gaps.DefsGraph
import TreeCycle.Gaps.DefsSimplex
import TreeCycle.Pilot.Main
import TreeCycle.Gaps.L16_isLeximinR_min_ge
import TreeCycle.Gaps.L49_gm_unmatched_le

/-!
# Gaps lemma L52: `gm_partial_iii`

Group: graph. Difficulty guess: medium. Uses: `isLeximinR_min_ge` (L16_isLeximinR_min_ge), `gm_unmatched_le` (L49_gm_unmatched_le).

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `GAPS/check_lemma.sh` compares it with `GAPS/frozen/L52_gm_partial_iii.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Gaps

open Finset TriMarket TriMarket.Pilot

/-- Lemma `lem:partial`(iii) (paper l. 344–354): the leximin allocation pays `η/|U|` on `U`.

**Proof hint.** Put `U`, `η`, `c = η/|U|`. `isLeximinR_min_ge hx hp hlow` gives `c ≤ x i` for all `i`. `gm_unmatched_le hP hx.1`: `∑_U x ≤ η = |U| · c` (`div_mul_cancel₀`, `|U| > 0` from `hU`). If some `i ∈ U` had `x i > c`, then `∑_U x > |U| c` (`Finset.sum_lt_sum`, `Finset.sum_const`); contradiction. `le_antisymm`. -/
theorem gm_partial_iii {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J] (M : GMarket V J) {P : Finset (V → J)} (hP : GIsMatching P)
    (hU : (univ \ P.biUnion gmembers).Nonempty) {p : V × J → ℝ} (hp : p ∈ M.core)
    (hlow : ∀ i, (M.v univ - ∑ t ∈ P, M.worth t) / (univ \ P.biUnion gmembers).card ≤ p i)
    {x : V × J → ℝ} (hx : IsLeximinR M.core x) :
    ∀ i ∈ univ \ P.biUnion gmembers,
      x i = (M.v univ - ∑ t ∈ P, M.worth t) / (univ \ P.biUnion gmembers).card := by
  intro i hi
  classical
  have hm : (0 : ℝ) < ((univ \ P.biUnion gmembers).card : ℝ) := by
    exact_mod_cast Finset.card_pos.2 hU
  set c := (M.v univ - ∑ t ∈ P, M.worth t) / ((univ \ P.biUnion gmembers).card : ℝ) with hc
  have hcm : c * ((univ \ P.biUnion gmembers).card : ℝ) = M.v univ - ∑ t ∈ P, M.worth t :=
    div_mul_cancel₀ _ hm.ne'
  have hnonneg : ∀ j ∈ univ \ P.biUnion gmembers, 0 ≤ x j - c := fun j _ =>
    sub_nonneg.2 (isLeximinR_min_ge hx hp hlow j)
  have hsum_le : ∑ j ∈ univ \ P.biUnion gmembers, (x j - c) ≤ 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    linarith [gm_unmatched_le M hP hx.1]
  have hsum_eq : ∑ j ∈ univ \ P.biUnion gmembers, (x j - c) = 0 :=
    le_antisymm hsum_le (Finset.sum_nonneg hnonneg)
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).1 hsum_eq i hi
  linarith

end TriMarket.Gaps
