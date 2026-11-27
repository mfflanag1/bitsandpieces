import CoalitionSize.Coalition.Defs

/-!
# Coalition skeleton lemma L12: `avg_bounds`

Group: sym. Difficulty guess: easy. Uses: none.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L12_avg_bounds.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace Coalition

open Finset Filter Topology

/-- An average of terms that are all `≥ L` (resp. `≤ L`) is `≥ L` (resp. `≤ L`).

**Proof hint.** As `avg_ge`/`avg_le` in withholding `FiniteObstruction.lean`: `Finset.sum_le_sum` against the constant `L`, `Finset.sum_const`, `nsmul_eq_mul`, then `le_inv_mul_iff₀` / `inv_mul_le_iff₀` with `(0 : ℝ) < s.card` (`Nat.cast_pos.mpr hs`). -/
theorem avg_bounds {α : Type*} (s : Finset α) (hs : 0 < s.card) (f : α → ℝ) (L : ℝ) :
    ((∀ p ∈ s, L ≤ f p) → L ≤ (s.card : ℝ)⁻¹ * ∑ p ∈ s, f p) ∧
      ((∀ p ∈ s, f p ≤ L) → (s.card : ℝ)⁻¹ * ∑ p ∈ s, f p ≤ L) := by
  have hc : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs
  constructor
  · intro h
    have h1 := Finset.sum_le_sum h
    rw [sum_const, nsmul_eq_mul] at h1
    rw [inv_mul_eq_div, le_div_iff₀ hc]
    linarith
  · intro h
    have h1 := Finset.sum_le_sum h
    rw [sum_const, nsmul_eq_mul] at h1
    rw [inv_mul_eq_div, div_le_iff₀ hc]
    linarith

end Coalition
