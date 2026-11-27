import MonotoneSelector.Selector.Defs
import MonotoneSelector.Selector.L02_evalF_addForm

/-!
# Lemma L03: `rowsAcc_le`

Group: form. Uses: `evalF_addForm` (L02_evalF_addForm).
-/

namespace Selector

open Finset PaddingHC

/-- Section 4.1, "Certificates": rows are `≤ 0` (with `y_r ≥ 0`) or `= 0` on the cone.

**Proof hint.** Induction on `es` generalizing `acc`. For `(code, c) :: es`: `rowOf B j code` is `some (ineq, f)` (the `none` branch gives `h : none = some _`). If `ineq = true` then `c ≥ 0` (else `rowsAcc` returns `none`) and `evalF val f ≤ 0`, so `c * evalF val f ≤ 0` (`mul_nonpos_of_nonneg_of_nonpos`); if `ineq = false`, `evalF val f = 0`. Then the IH at `addForm c f acc` and `evalF_addForm`. -/
theorem rowsAcc_le (val : ℕ → ℝ) (B : List ℕ) (j : ℕ)
    (hrow : ∀ code ineq f, rowOf B j code = some (ineq, f) →
      (ineq = true → evalF val f ≤ 0) ∧ (ineq = false → evalF val f = 0))
    (es : List (ℕ × ℤ)) (acc acc' : Form) (h : rowsAcc B j es acc = some acc') :
    evalF val acc' ≤ evalF val acc := by
  induction es generalizing acc with
  | nil =>
    simp only [rowsAcc, Option.some.injEq] at h
    subst h; exact le_refl _
  | cons hd t ih =>
    obtain ⟨code, c⟩ := hd
    simp only [rowsAcc] at h
    cases hr : rowOf B j code with
    | none => rw [hr] at h; simp at h
    | some p =>
      obtain ⟨ineq, f⟩ := p
      rw [hr] at h
      simp only at h
      by_cases hc : ineq = true ∧ c < 0
      · have : (bif ineq && decide (c < 0) then none else rowsAcc B j t (addForm c f acc)) = none := by
          simp [hc.1, hc.2]
        rw [this] at h; simp at h
      · have hb : (bif ineq && decide (c < 0) then none else rowsAcc B j t (addForm c f acc))
            = rowsAcc B j t (addForm c f acc) := by
          have : (ineq && decide (c < 0)) = false := by
            by_cases hi : ineq = true
            · have : ¬ c < 0 := fun h' => hc ⟨hi, h'⟩
              simp [hi, this]
            · simp at hi; simp [hi]
          simp [this]
        rw [hb] at h
        have h1 := ih (addForm c f acc) h
        rw [evalF_addForm] at h1
        obtain ⟨hl, he⟩ := hrow code ineq f hr
        cases hi : ineq with
        | true =>
          have hc0 : 0 ≤ c := by
            by_contra hn; exact hc ⟨hi, not_le.mp hn⟩
          have := hl hi
          have hc0' : (0:ℝ) ≤ c := by exact_mod_cast hc0
          nlinarith [mul_nonpos_of_nonneg_of_nonpos hc0' this]
        | false =>
          rw [he hi] at h1; simpa using h1

end Selector
