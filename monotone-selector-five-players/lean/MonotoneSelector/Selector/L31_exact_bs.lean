import MonotoneSelector.Selector.Defs

/-!
# Lemma L31: `exact_bs`

Group: case. Uses: nothing.
-/

namespace Selector

open Finset PaddingHC

/-- Section 2, Bondareva–Shapley, easy direction: a balanced game satisfies every balancedness inequality.

**Proof hint.** Take a core point `x` (`h univ`). `Σ_S λ_S w(S) ≤ Σ_S λ_S x(S)` (`Finset.sum_le_sum`, `mul_le_mul_of_nonneg_left`, `λ ≥ 0`) `= Σ_i x_i Σ_{S ∋ i} λ_S` (`Finset.mul_sum`, `Finset.sum_comm`, `Finset.sum_filter`) `= Σ_i x_i = w(N)`. -/
theorem exact_bs (w : Finset (Fin 5) → ℝ) (h : Exact w) (lam : Finset (Fin 5) → ℝ)
    (hl : InLambda lam) : BSIneq w lam := by
  obtain ⟨x, hx, -⟩ := h univ
  unfold BSIneq
  have hS : ∀ S : Finset (Fin 5), lam S * ∑ i ∈ S, x i = ∑ i, if i ∈ S then lam S * x i else 0 := by
    intro S
    rw [Finset.mul_sum, ← Finset.sum_filter]
    congr 1
    ext i; simp
  have hi : ∀ i : Fin 5, ∑ S, (if i ∈ S then lam S * x i else 0) = x i := by
    intro i
    rw [← Finset.sum_filter, ← Finset.sum_mul, hl.2.2.2 i, one_mul]
  calc ∑ S, lam S * w S ≤ ∑ S, lam S * ∑ i ∈ S, x i :=
        Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (hx.2 S) (hl.1 S)
    _ = ∑ S, ∑ i, (if i ∈ S then lam S * x i else 0) := Finset.sum_congr rfl fun S _ => hS S
    _ = ∑ i, ∑ S, (if i ∈ S then lam S * x i else 0) := Finset.sum_comm
    _ = ∑ i, x i := Finset.sum_congr rfl fun i _ => hi i
    _ = w univ := hx.1

end Selector
