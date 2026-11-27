import MonotoneSelector.Selector.Defs
import MonotoneSelector.Selector.L31_exact_bs

/-!
# Lemma L32: `single_game`

Group: case. Uses: `exact_bs` (L31_exact_bs).
-/

namespace Selector

open Finset PaddingHC

/-- Section 4.1 (ii) Single-game cases: `ε_{λ,a} = Σ_S λ_S v^a(S) - G_a ≤ 0`.

**Proof hint.** Unfold `tau`: `Σ λ_S v^b(S) - (G_b - g) Σ_S λ_S [i* ∈ S]`, and `Σ_S λ_S [i* ∈ S] = Σ_{S ∋ i*} λ_S = 1` (`hl.2.2.2 istar`, `Finset.sum_filter`). With `exact_bs` (`Σ λ v^b ≤ G_b`): `linarith` after `simp [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]`. -/
theorem single_game (v : Fin 5 → Finset (Fin 5) → ℝ) (istar : Fin 5) (j : Fin 2) (b : Fin 5)
    (hb : Exact (v b)) (lam : Finset (Fin 5) → ℝ) (hl : InLambda lam) :
    ∑ S, lam S * tau v istar j b S ≤ v (r j) univ := by
  have h1 := exact_bs (v b) hb lam hl
  unfold BSIneq at h1
  have h2 : ∑ S, lam S * (if istar ∈ S then (1:ℝ) else 0) = 1 := by
    have := hl.2.2.2 istar
    refine Eq.trans ?_ this
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun S _ => by split_ifs <;> simp
  have h3 : ∑ S, lam S * tau v istar j b S =
      ∑ S, lam S * v b S - (v b univ - v (r j) univ) * ∑ S, lam S * (if istar ∈ S then (1:ℝ) else 0) := by
    simp only [tau, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun S _ => by ring
  rw [h3, h2]
  linarith

end Selector
