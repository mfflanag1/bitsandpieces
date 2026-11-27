import MonotoneSelector.Selector.Defs
import MonotoneSelector.Selector.L06_supMask_iff
import MonotoneSelector.Selector.L09_blk_lt
import MonotoneSelector.Selector.L10_fin5_facts
import MonotoneSelector.Selector.L13_famVal_vkey

/-!
# Lemma L15: `p_rows`

Group: rows. Uses: `supMask_iff` (L06_supMask_iff), `blk_lt` (L09_blk_lt), `fin5_facts` (L10_fin5_facts), `famVal_vkey` (L13_famVal_vkey).
-/

namespace Selector

open Finset PaddingHC

/-- Section 4.1, "The cone": (P1) and (P2) on every arc of `T` (at `U = N` included).

**Proof hint.** Arc `e = (⟨s, hs⟩, ⟨k, hk⟩)` of `k23`: `(k23 v (topoOf Bm)).B e = ofMask (blk Bm s k)`, `src e = r ⟨s,_⟩`, `tgt e = q ⟨k,_⟩` (all `rfl`). `famVal_vkey` and `fin5_facts` turn the forms into `v (r _) (ofMask U) - v (q _) (ofMask U)` etc. First part: `supMask_iff` (with `blk_lt`) gives `B e ⊆ ofMask U`, then `hP1 e`. Second: `¬ B e ⊆ ofMask U`, then `hP2 e`. `simp [evalF]; linarith`. -/
theorem p_rows (Bm : List ℕ) (hB : ∀ m ∈ Bm, m < 32) (v : Fin 5 → Finset (Fin 5) → ℝ)
    (x : Fin 5 → ℕ → Fin 5 → ℝ) (hP1 : (k23 v (topoOf Bm)).P1) (hP2 : (k23 v (topoOf Bm)).P2)
    (s k U : ℕ) (hs : s < 2) (hk : k < 3) (hU : U < 32) :
    (supMask U (blk Bm s k) = true →
      evalF (famVal v x) [(vkey s U, 1), (vkey (2 + k) U, -1)] ≤ 0) ∧
    (supMask U (blk Bm s k) = false →
      evalF (famVal v x) [(vkey (2 + k) U, 1), (vkey s U, -1)] = 0) := by
  have hbs := blk_lt Bm hB s k
  have e1 : fin5 s = r ⟨s, hs⟩ := (fin5_facts).2.1 ⟨s, hs⟩
  have e2 : fin5 (2 + k) = q ⟨k, hk⟩ := (fin5_facts).2.2.1 ⟨k, hk⟩
  have f1 := famVal_vkey v x s U (by omega) hU
  have f2 := famVal_vkey v x (2 + k) U (by omega) hU
  rw [e1] at f1
  rw [e2] at f2
  have hev : ∀ (a b : ℕ) (c d : ℤ), evalF (famVal v x) [(a, c), (b, d)] =
      (c : ℝ) * famVal v x a + (d : ℝ) * famVal v x b := by
    intro a b c d; simp [evalF]
  constructor
  · intro h
    have hsub : ofMask (blk Bm s k) ⊆ ofMask U := (supMask_iff U _ hU hbs).1 h
    have := hP1 (⟨s, hs⟩, ⟨k, hk⟩) (ofMask U) hsub
    simp only [k23] at this
    rw [hev, f1, f2]
    simp only [Int.cast_one, Int.cast_neg]
    linarith
  · intro h
    have hns : ¬ ofMask (blk Bm s k) ⊆ ofMask U := by
      intro hh
      have := (supMask_iff U _ hU hbs).2 hh
      rw [h] at this; exact Bool.false_ne_true this
    have := hP2 (⟨s, hs⟩, ⟨k, hk⟩) (ofMask U) hns
    simp only [k23] at this
    rw [hev, f1, f2]
    simp only [Int.cast_one, Int.cast_neg]
    linarith

end Selector
