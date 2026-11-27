import MonotoneSelector.Selector.Defs
import MonotoneSelector.Selector.L07_ofMask_31
import MonotoneSelector.Selector.L10_fin5_facts
import MonotoneSelector.Selector.L13_famVal_vkey

/-!
# Lemma L16: `g_row`

Group: rows. Uses: `ofMask_31` (L07_ofMask_31), `fin5_facts` (L10_fin5_facts), `famVal_vkey` (L13_famVal_vkey).
-/

namespace Selector

open Finset PaddingHC

/-- Section 4.1, "The cone": `v^j(N) ≤ v^{1-j}(N)`.

**Proof hint.** `simp [evalF]`, `famVal_vkey` (both `j.val < 5`, `1 - j.val < 5`), `ofMask_31`, `fin5_facts` (`fin5 j.val = r j`, `fin5 (1 - j.val) = r j.rev`); `linarith`. -/
theorem g_row (v : Fin 5 → Finset (Fin 5) → ℝ) (x : Fin 5 → ℕ → Fin 5 → ℝ) (j : Fin 2)
    (hG : v (r j) univ ≤ v (r j.rev) univ) :
    evalF (famVal v x) [(vkey j.val 31, 1), (vkey (1 - j.val) 31, -1)] ≤ 0 := by
  have f1 := famVal_vkey v x j.val 31 (by omega) (by norm_num)
  have f2 := famVal_vkey v x (1 - j.val) 31 (by omega) (by norm_num)
  have e1 : fin5 j.val = r j := (fin5_facts).2.1 j
  have e2 : fin5 (1 - j.val) = r j.rev := (fin5_facts).2.2.2 j
  rw [e1, ofMask_31] at f1
  rw [e2, ofMask_31] at f2
  simp only [evalF, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [f1, f2]
  simp only [Int.cast_one, Int.cast_neg]
  linarith

end Selector
