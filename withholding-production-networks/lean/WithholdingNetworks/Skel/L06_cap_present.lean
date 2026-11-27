import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.L02_firstArgmin_spec

/-!
# Lemma L06: `cap_present`

Group: forms. Difficulty guess: medium. Uses: `firstArgmin_spec` (L02_firstArgmin_spec).
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- Capping leaves the contribution of every present owner unchanged: `Σ_{i∈P} a_i(W(P), b) = F(b_P)`.

**Proof hint.** Paper l. 862–864. With `w = w_{Wsel P}`, `dot w (b_P) = Fm(b_P)` (`firstArgmin_spec`) `≤ Fm(agg b) = T` (`F_mono`). For `i ∈ P`, `dot w (b i) ≤ dot w (b_P)` (`dot_mono`, `single_le_sum` coordinatewise), so `min (dot w (b i)) T = dot w (b i)`. Sum with `dot_sum`. -/
theorem cap_present {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (φ : Forms d)
    {b : ι → Fin d → ℝ} (hb : Nonneg b) (P : Finset ι) :
    ∑ i ∈ P, capC φ b (Wsel φ b P) i = Fm φ (aggS b P) := by
  have hw : φ.w (Wsel φ b P) ∈ φ.toTech.V := mem_image_of_mem _ (mem_univ _)
  have hspec : dot (φ.w (Wsel φ b P)) (aggS b P) = Fm φ (aggS b P) := by
    unfold Wsel firstArgmin
    exact (mem_filter.1 (min'_mem _ (φ.exists_argmin (aggS b P)))).2
  have hdot_nn : ∀ i, 0 ≤ dot (φ.w (Wsel φ b P)) (b i) := fun i =>
    sum_nonneg fun e _ => mul_nonneg (φ.nonneg _ e) (hb i e)
  have hle : ∀ i ∈ P, dot (φ.w (Wsel φ b P)) (b i) ≤ Fm φ (aggS b P) := by
    intro i hi
    have h1 : dot (φ.w (Wsel φ b P)) (b i) ≤ dot (φ.w (Wsel φ b P)) (aggS b P) := by
      unfold aggS
      rw [dot_sum]
      exact Finset.single_le_sum (f := fun h => dot (φ.w (Wsel φ b P)) (b h))
        (fun h _ => hdot_nn h) hi
    rw [hspec] at h1
    exact h1
  have hT : Fm φ (aggS b P) ≤ Tg φ b := F_mono φ.toTech (le_agg hb P)
  have hcap : ∀ i ∈ P, capC φ b (Wsel φ b P) i = dot (φ.w (Wsel φ b P)) (b i) := fun i hi =>
    min_eq_left ((hle i hi).trans hT)
  rw [Finset.sum_congr rfl hcap, ← dot_sum]
  exact hspec

end Withholding.Skel
