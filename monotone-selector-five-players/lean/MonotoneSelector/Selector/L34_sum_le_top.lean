import MonotoneSelector.Selector.Defs
import MonotoneSelector.Selector.L10_fin5_facts
import MonotoneSelector.Selector.L22_top_sound
import MonotoneSelector.Selector.L28_sum_lamOf

/-!
# Lemma L34: `sum_le_top`

Group: case. Uses: `fin5_facts` (L10_fin5_facts), `top_sound` (L22_top_sound), `sum_lamOf` (L28_sum_lamOf).
-/

namespace Selector

open Finset PaddingHC

private lemma vok (l : List (ℕ × ℕ × ℕ)) (hl : vertexOK l = true) :
    ∀ e ∈ l, e.1 < 32 ∧ 0 < e.2.1 ∧ 0 < e.2.2 := by
  intro e he
  unfold vertexOK at hl
  rw [Bool.and_eq_true] at hl
  have h1 := List.all_eq_true.1 hl.1 e he
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h1
  omega

/-- Section 4.1 (i): it suffices to check undominated choices.

**Proof hint.** `sum_lamOf` with `f S = tau v istar j (ch S) S` turns the left side into `Σ_{e ∈ l} num/den * τ_{ch(ofMask e.1)}(ofMask e.1)`. The right side is the same list sum with `top` applied (`List.zip_map_right`, `List.zip_self`/`List.map_map`, or induction on `l`). Compare termwise (`List.sum_le_sum`): `num/den ≥ 0` and `top_sound` at `a = (ch (ofMask e.1)).val` (`fin5_facts`: `fin5 a.val = a`), with `e.1 < 32` from `hl`. -/
theorem sum_le_top (Bm : List ℕ) (hB : ∀ m ∈ Bm, m < 32) (istar : Fin 5) (j : Fin 2)
    (v : Fin 5 → Finset (Fin 5) → ℝ) (hP1 : (k23 v (topoOf Bm)).P1)
    (hP2 : (k23 v (topoOf Bm)).P2) (hG : v (r j) univ ≤ v (r j.rev) univ)
    (l : List (ℕ × ℕ × ℕ)) (hl : vertexOK l = true) (ch : Finset (Fin 5) → Fin 5) :
    ∑ S, lamOf l S * tau v istar j (ch S) S ≤
      ((l.zip (l.map (fun e => top Bm istar.val j.val e.1 (ch (ofMask e.1)).val))).map
        (fun p => ((p.1.2.1 : ℝ) / p.1.2.2) * tau v istar j (fin5 p.2) (ofMask p.1.1))).sum := by
  rw [sum_lamOf l (fun S => tau v istar j (ch S) S)]
  have key : ∀ (g : (ℕ × ℕ × ℕ) → ℕ) (l' : List (ℕ × ℕ × ℕ)),
      (l'.zip (l'.map g)).map (fun p => ((p.1.2.1 : ℝ) / p.1.2.2) *
        tau v istar j (fin5 p.2) (ofMask p.1.1)) =
      l'.map (fun e => ((e.2.1 : ℝ) / e.2.2) * tau v istar j (fin5 (g e)) (ofMask e.1)) := by
    intro g l'
    induction l' with
    | nil => rfl
    | cons e t ih => simp [List.zip_cons_cons, ih]
  rw [key]
  apply List.sum_le_sum
  intro e he
  have hv := vok l hl e he
  have hts := (top_sound Bm hB istar j v hP1 hP2 hG e.1 (ch (ofMask e.1)).val hv.1
    (ch (ofMask e.1)).isLt).2
  rw [(fin5_facts).1 (ch (ofMask e.1))] at hts
  have hnn : (0 : ℝ) ≤ (e.2.1 : ℝ) / e.2.2 := by positivity
  exact mul_le_mul_of_nonneg_left hts hnn

end Selector
