import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.L02_firstArgmin_spec

/-!
# Lemma L07: `endpoint`

Group: forms. Difficulty guess: medium. Uses: `firstArgmin_spec` (L02_firstArgmin_spec).
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- Eq. (`prod:endpoint`): the marginal product of a present owner is at least its capped contribution at the form selected with it present.

**Proof hint.** Paper l. 846–856. Let `w = w_{Wsel (insert i S)}`. `aggS b (insert i S) = aggS b S + b i` (`Finset.sum_insert`, `add_comm`). Then `Fm(b_S + b_i) = dot w (b_S + b_i) = dot w b_S + dot w b_i` (`firstArgmin_spec`, `dot_add`) and `Fm(b_S) ≤ dot w b_S` (`firstArgmin_spec`), so the difference is `≥ dot w b_i ≥ min (dot w b_i) T`. -/
theorem endpoint {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (φ : Forms d)
    (b : ι → Fin d → ℝ) (i : ι) (S : Finset ι) (hS : i ∉ S) :
    capC φ b (Wsel φ b (insert i S)) i ≤ Fm φ (aggS b S + b i) - Fm φ (aggS b S) := by
  have hw : φ.w (Wsel φ b (insert i S)) ∈ φ.toTech.V := mem_image_of_mem _ (mem_univ _)
  have hspec : dot (φ.w (Wsel φ b (insert i S))) (aggS b (insert i S))
      = Fm φ (aggS b (insert i S)) := by
    unfold Wsel firstArgmin
    exact (mem_filter.1 (min'_mem _ (φ.exists_argmin (aggS b (insert i S))))).2
  have haggeq : aggS b (insert i S) = aggS b S + b i := by
    unfold aggS
    rw [Finset.sum_insert hS, add_comm]
  rw [haggeq] at hspec
  have h1 : Fm φ (aggS b S) ≤ dot (φ.w (Wsel φ b (insert i S))) (aggS b S) := F_le φ.toTech hw
  have h2 : dot (φ.w (Wsel φ b (insert i S))) (aggS b S + b i)
      = dot (φ.w (Wsel φ b (insert i S))) (aggS b S) + dot (φ.w (Wsel φ b (insert i S))) (b i) :=
    dot_add _ _ _
  have h3 : capC φ b (Wsel φ b (insert i S)) i ≤ dot (φ.w (Wsel φ b (insert i S))) (b i) :=
    min_le_left _ _
  linarith

end Withholding.Skel
