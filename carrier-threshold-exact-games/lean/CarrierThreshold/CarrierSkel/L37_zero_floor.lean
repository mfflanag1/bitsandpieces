import CarrierThreshold.CarrierSkel.DefsCommon

/-!
# Lemma L37: `zero_floor`

Group: quotient. Difficulty guess: easy. Uses: none.
-/

namespace CarrierSkel

open Finset
open Carrier (Core Exact slack carrierDiffs etaSet)

/-- Independence forces some target floor to be zero: `1_S` and all `e_i`, `i ∈ S`, are dependent
(note.md l. 104).

**Proof hint.** `by_contra h; push_neg at h`. Apply `hind` with `a = 1`, `y j = -ind S j`, `z = 0`: `y i = 0`
when `wt i = 0` (then `i ∉ S` by `h`); the identity is `1 * ind S j + 0 - ind S j = 0`. It
returns `1 = 0`. -/
theorem zero_floor {n : ℕ} {S : Finset (Fin n)} {lam : Finset (Fin n) → ℝ} {wt : Fin n → ℝ}
    (hind : IndepCols S lam wt) (hSne : S.Nonempty) : ∃ z ∈ S, wt z = 0 := by
  by_contra hcon
  push_neg at hcon
  have hw : ∀ i, wt i = 0 → ind S i = 0 := by
    intro i hi
    unfold ind
    rw [if_neg]
    intro hiS
    exact hcon i hiS hi
  have key := (hind 1 (fun j => -ind S j) (fun _ => 0)
    (fun i hi => by
      show -ind S i = 0
      rw [hw i hi, neg_zero])
    (fun _ _ => rfl)
    (fun j => by simp)).1
  norm_num at key

end CarrierSkel
