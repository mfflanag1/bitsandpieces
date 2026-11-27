import MonotoneSelector.Selector.Defs
import MonotoneSelector.Selector.L01_evalF_addTerm

/-!
# Lemma L02: `evalF_addForm`

Group: form. Uses: `evalF_addTerm` (L01_evalF_addTerm).
-/

namespace Selector

open Finset PaddingHC

/-- checker internals.

**Proof hint.** Induction on `f` generalizing `acc`; the cons case is `addForm m f (addTerm k (m * c) acc)`: use the IH, `evalF_addTerm`, `simp [evalF]`, `push_cast`, `ring`. -/
theorem evalF_addForm (val : ℕ → ℝ) (m : ℤ) (f acc : Form) :
    evalF val (addForm m f acc) = m * evalF val f + evalF val acc := by
  induction f generalizing acc with
  | nil => simp [addForm, evalF]
  | cons hd t ih =>
    obtain ⟨k, c⟩ := hd
    rw [addForm, ih, evalF_addTerm]
    simp [evalF]
    ring

end Selector
