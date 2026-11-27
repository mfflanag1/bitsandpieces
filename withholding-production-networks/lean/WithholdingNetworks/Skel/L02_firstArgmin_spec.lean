import WithholdingNetworks.Skel.DefsForms

/-!
# Lemma L02: `firstArgmin_spec`

Group: forms. Difficulty guess: easy. Uses: none.
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- The selected form attains the minimum, and every form is at least the minimum.

**Proof hint.** `Finset.min'_mem` gives membership in the filter (`mem_filter`). The bound is `F_le` with `mem_image_of_mem`. -/
theorem firstArgmin_spec {d : ℕ} (φ : Forms d) (x : Fin d → ℝ) :
    dot (φ.w (firstArgmin φ x)) x = Fm φ x ∧ ∀ k, Fm φ x ≤ dot (φ.w k) x := by
  refine ⟨?_, fun k => ?_⟩
  · have h := Finset.min'_mem _ (φ.exists_argmin x)
    exact (Finset.mem_filter.1 h).2
  · exact F_le φ.toTech (Finset.mem_image_of_mem _ (Finset.mem_univ k))

end Withholding.Skel
