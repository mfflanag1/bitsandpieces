import MonotoneSelector.Selector.Defs
import MonotoneSelector.Selector.L02_evalF_addForm
import MonotoneSelector.Selector.L03_rowsAcc_le

/-!
# Lemma L04: `certOK_sound`

Group: form. Uses: `evalF_addForm` (L02_evalF_addForm), `rowsAcc_le` (L03_rowsAcc_le).
-/

namespace Selector

open Finset PaddingHC

/-- Section 4.1, "Certificates": `Σ y_r row_r = ε` identically gives `ε ≤ 0` on `K_j`.

**Proof hint.** `simp only [certOK, Bool.and_eq_true, List.all_eq_true]` and split the `match` on `rowsAcc B j (es.map decodeEntry) []` (the `none` branch is `false = true`). From `(addForm (-1) eps acc).isEmpty = true` get `addForm (-1) eps acc = []`, so by `evalF_addForm` `0 = -evalF eps + evalF acc`; `rowsAcc_le` with `acc = []` gives `evalF acc ≤ 0` (`evalF val [] = 0`). Divisibility: `Nat.dvd_of_mod_eq_zero`; `Nat.blt_eq`, `Nat.beq_eq`. -/
theorem certOK_sound (val : ℕ → ℝ) (B : List ℕ) (istar j : ℕ)
    (hrow : ∀ code ineq f, rowOf B j code = some (ineq, f) →
      (ineq = true → evalF val f ≤ 0) ∧ (ineq = false → evalF val f = 0))
    (lam : List (ℕ × ℕ × ℕ)) (ch : List ℕ) (D : ℕ) (es : List ℕ)
    (h : certOK B istar j lam ch (D :: es) = true) :
    0 < D ∧ (∀ e ∈ lam, 0 < e.2.2 ∧ e.2.2 ∣ D * e.2.1) ∧
      evalF val (epsForm istar j D lam ch) ≤ 0 := by
  simp only [certOK, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hD, hlam⟩, hm⟩ := h
  cases hr : rowsAcc B j (es.map decodeEntry) [] with
  | none => rw [hr] at hm; simp at hm
  | some acc =>
    rw [hr] at hm
    simp only [List.isEmpty_iff] at hm
    refine ⟨Nat.blt_eq.mp hD, ?_, ?_⟩
    · intro e he
      have := hlam e he
      exact ⟨Nat.blt_eq.mp this.1, Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp this.2)⟩
    · have h1 := evalF_addForm val (-1) (epsForm istar j D lam ch) acc
      rw [hm] at h1
      have h2 := rowsAcc_le val B j hrow _ [] acc hr
      have h3 : evalF val ([] : Form) = 0 := by simp [evalF]
      simp [h3] at h2
      simp [evalF] at h1
      simp [evalF] at h2 ⊢
      linarith

end Selector
