import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.L05_cap_cover
import WithholdingNetworks.Skel.L03_wt_facts

/-!
# Lemma L10: `z_cover`

Group: forms. Difficulty guess: easy. Uses: `cap_cover` (L05_cap_cover), `wt_facts` (L03_wt_facts).
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- The averaged capped contributions `z^q` cover every coalition.

**Proof hint.** `Σ_{i∈S} zq = Σ_P wt P · Σ_{i∈S} capC (Wsel P) i` (`sum_comm`, `mul_sum`) `≥ Σ_P wt P · Fm(b_S)` (`cap_cover`, weights `≥ 0`) `= Fm(b_S)` (weights sum to one, `wt_facts`). -/
theorem z_cover {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (φ : Forms d)
    {b : ι → Fin d → ℝ} (hb : Nonneg b) (S : Finset ι) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    Fm φ (aggS b S) ≤ ∑ i ∈ S, zq φ b i q := by
  have hwt : ∀ P : Finset ι, 0 ≤ wt univ P q := fun P => by
    unfold wt
    exact mul_nonneg (pow_nonneg hq0 _) (pow_nonneg (by linarith) _)
  have hsum : ∑ P ∈ (univ : Finset ι).powerset, wt univ P q = 1 := by
    have h := Finset.sum_pow_mul_eq_add_pow (1 - q) q (univ : Finset ι)
    rw [show (1 - q) + q = 1 by ring, one_pow] at h
    calc ∑ P ∈ (univ : Finset ι).powerset, wt univ P q
        = ∑ P ∈ (univ : Finset ι).powerset, (1 - q) ^ P.card * q ^ ((univ : Finset ι).card - P.card) :=
          Finset.sum_congr rfl fun P _ => by unfold wt; ring
      _ = 1 := h
  calc Fm φ (aggS b S) = ∑ P ∈ (univ : Finset ι).powerset, wt univ P q * Fm φ (aggS b S) := by
        rw [← Finset.sum_mul, hsum, one_mul]
    _ ≤ ∑ P ∈ (univ : Finset ι).powerset, wt univ P q * ∑ i ∈ S, capC φ b (Wsel φ b P) i :=
        sum_le_sum fun P _ => mul_le_mul_of_nonneg_left (cap_cover φ hb (Wsel φ b P) S) (hwt P)
    _ = ∑ i ∈ S, zq φ b i q := by
        simp only [zq, Finset.mul_sum]
        exact Finset.sum_comm

end Withholding.Skel
