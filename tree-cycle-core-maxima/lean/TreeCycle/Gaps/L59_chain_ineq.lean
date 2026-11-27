import TreeCycle.Gaps.DefsGraph
import TreeCycle.Gaps.DefsSimplex
import TreeCycle.Pilot.Main

/-! # Lemma L59: `chain_ineq` -/

namespace TriMarket.Gaps

open Finset TriMarket TriMarket.Pilot

/-- The covering inequality behind `lem:transfer`(a) (paper l. 704–712), iterated along the subdivision chain: `B(t₁, s_n) + Σ D(s_k)[s_k = s_(k+1)] ≤ B(t₁, s_0) + Σ D(s_(k+1))` when `0 ≤ B ≤ D` columnwise.

**Proof hint.** Induction on `n` (`Finset.sum_range_succ`). If `s n = s (n+1)` the new terms are `D (s n) = D (s (n+1))`. Otherwise the new left term is `0`, and `b (s (n+1)) ≤ D (s (n+1))`, `b (s n) ≥ 0`. `linarith`. -/
theorem chain_ineq {β : Type*} [DecidableEq β] (b D : β → ℝ) (hb : ∀ j, 0 ≤ b j)
    (hbD : ∀ j, b j ≤ D j) (s : ℕ → β) (n : ℕ) :
    b (s n) + ∑ k ∈ range n, (if s k = s (k + 1) then D (s k) else 0) ≤
      b (s 0) + ∑ k ∈ range n, D (s (k + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    by_cases h : s n = s (n + 1)
    · rw [if_pos h, ← h]
      linarith [ih]
    · rw [if_neg h]
      linarith [ih, hb (s n), hbD (s (n + 1))]

end TriMarket.Gaps
