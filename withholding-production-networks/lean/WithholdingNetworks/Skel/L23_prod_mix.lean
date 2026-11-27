import WithholdingNetworks.Skel.DefsForms

/-!
# Lemma L23: `prod_mix`

Group: forms. Difficulty guess: easy. Uses: none.
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- `E Π_{i present} x_i = Π_i (q + (1-q) x_i)` for independent bits.

**Proof hint.** `Finset.prod_add (fun i => (1-q) * x i) (fun _ => q) univ`, then `prod_mul_distrib`, `prod_const`, `card_sdiff` (`univ \ t` has `n - |t|` elements) and `mul_comm` to match `wt univ t q = q^(n-|t|) (1-q)^|t|`. -/
theorem prod_mix {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ℝ) (x : ι → ℝ) :
    ∑ P ∈ (univ : Finset ι).powerset, wt univ P q * ∏ i ∈ P, x i = ∏ i, (q + (1 - q) * x i) := by
  have h := Finset.prod_add (fun i => (1 - q) * x i) (fun _ => q) (univ : Finset ι)
  have h2 : ∏ i, (q + (1 - q) * x i) = ∏ i, ((1 - q) * x i + q) :=
    Finset.prod_congr rfl fun i _ => add_comm _ _
  rw [h2, h]
  refine sum_congr rfl fun P _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
    card_sdiff_of_subset (subset_univ P)]
  unfold wt
  ring

end Withholding.Skel
