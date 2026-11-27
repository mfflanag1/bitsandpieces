import MonotoneSelector.Selector.Defs

/-!
# Lemma L01: `evalF_addTerm`

Group: form. Uses: nothing.
-/

namespace Selector

open Finset PaddingHC

/-- checker internals (exact identity check of `verify_certs_strict.py`, step (4)).

**Proof hint.** Induction on `l`. Cases `Nat.blt k k'`, `Nat.beq k k'`, `c = 0`, `c + c' = 0`; rewrite `(z == 0) = decide (z = 0)`; `simp [addTerm, evalF]`, then `ring` / `linear_combination`. -/
theorem evalF_addTerm (val : ℕ → ℝ) (k : ℕ) (c : ℤ) (l : Form) :
    evalF val (addTerm k c l) = c * val k + evalF val l := by
  have hcons : ∀ (k₀ : ℕ) (c₀ : ℤ) (f : Form),
      evalF val ((k₀, c₀) :: f) = c₀ * val k₀ + evalF val f := by
    intro k₀ c₀ f; simp [evalF]
  have hbeq : ∀ z : ℤ, (z == 0) = decide (z = 0) := fun z => by
    by_cases h : z = 0 <;> simp [h]
  induction l with
  | nil =>
    by_cases hc : c = 0
    · simp [addTerm, hc, evalF]
    · simp [addTerm, hbeq, hc, evalF]
  | cons hd t ih =>
    obtain ⟨k', c'⟩ := hd
    by_cases hlt : k < k'
    · have hb : Nat.blt k k' = true := Nat.blt_eq.mpr hlt
      by_cases hc : c = 0
      · simp [addTerm, hb, hc, hcons]
      · simp [addTerm, hb, hbeq, hc, hcons]
    · have hb : Nat.blt k k' = false := by
        cases h : Nat.blt k k'
        · rfl
        · exact absurd (Nat.blt_eq.mp h) hlt
      by_cases heq : k = k'
      · subst heq
        by_cases hs : c + c' = 0
        · have : (c : ℝ) + c' = 0 := by exact_mod_cast hs
          simp [addTerm, hb, hbeq, hs, hcons]
          linear_combination (-(val k)) * this
        · simp [addTerm, hb, hbeq, hs, hcons]; ring
      · have he : Nat.beq k k' = false := by
          cases h : Nat.beq k k'
          · rfl
          · exact absurd (Nat.eq_of_beq_eq_true h) heq
        simp [addTerm, hb, he, hcons, ih]; ring

end Selector
