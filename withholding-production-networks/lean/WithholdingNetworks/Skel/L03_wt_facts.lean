import WithholdingNetworks.Skel.DefsForms

/-!
# Lemma L03: `wt_facts`

Group: forms. Difficulty guess: easy. Uses: none.
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- The deletion weights are nonnegative and sum to one over the subsets of `s`.

**Proof hint.** Nonnegativity: `mul_nonneg (pow_nonneg ..) (pow_nonneg ..)`. Sum: `Finset.sum_pow_mul_eq_add_pow (1-q) q s` gives `Σ_t (1-q)^|t| q^(|s|-|t|) = 1^|s|`; commute the factors (`mul_comm`) and simplify `(1 - q + q) = 1`. -/
theorem wt_facts {ι : Type*} [DecidableEq ι] (s : Finset ι) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (∀ S, 0 ≤ wt s S q) ∧ ∑ S ∈ s.powerset, wt s S q = 1 := by
  refine ⟨fun S => ?_, ?_⟩
  · unfold wt
    exact mul_nonneg (pow_nonneg hq0 _) (pow_nonneg (by linarith) _)
  · unfold wt
    have h := Finset.sum_pow_mul_eq_add_pow (1 - q) q s
    rw [show (1 - q) + q = 1 by ring, one_pow] at h
    exact (Finset.sum_congr rfl fun S _ => mul_comm _ _).trans h

end Withholding.Skel
