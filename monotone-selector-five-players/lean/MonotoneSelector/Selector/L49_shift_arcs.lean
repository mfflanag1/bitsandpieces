import MonotoneSelector.Selector.Defs
import MonotoneSelector.Selector.L45_P1_grand

/-!
# Lemma L49: `shift_arcs`

Group: C. Uses: `P1_grand` (L45_P1_grand).
-/

namespace Selector

open Finset PaddingHC

/-- Proofs of Theorems `thm:C`/`thm:Cstar`: "`x^t - x^s = (G_t - G_s) e_{i*} ≥ 0` by (P1)".

**Proof hint.** `unfold shiftPt; split_ifs`; the nontrivial case is `P1_grand F hP1 e` (`linarith`). -/
theorem shift_arcs {n : ℕ} {ι E : Type*} [Fintype ι] [Nonempty ι] (F : BlockFamily n ι E)
    (hP1 : F.P1) (y : Fin n → ℝ) (istar : Fin n) (e : E) (i : Fin n) :
    shiftPt y istar (F.G (F.src e) - F.gmin) i ≤ shiftPt y istar (F.G (F.tgt e) - F.gmin) i := by
  have h := P1_grand F hP1 e
  unfold shiftPt
  split_ifs <;> linarith

end Selector
