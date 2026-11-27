import ExactGamesLeximin.ExactGames.Skel.Defs
import ExactGamesLeximin.ExactGames.Skel.L52_sum_theta

/-!
# Lemma L53: `bottom_of_lorenz`

Group: lm. Uses: `sum_theta` (L52_sum_theta).
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- Proof of Lemma 2.3 (l. 241–246): 'Since `x(N) = y(N)`, for every `k` the sum of the `k` smallest coordinates of `x` is at least that of `y`, with one inequality strict.'

**Proof hint.** With `l = theta x` of length `n` (`theta_length`): `l.reverse.take j = (l.drop (n - j)).reverse` (`List.take_reverse`), so `topSum x j = (l.drop (n - j)).sum` (`List.sum_reverse`), and `(l.take k).sum + (l.drop k).sum = l.sum = xs x univ` (`List.sum_take_add_sum_drop`, `sum_theta`). For `k ≤ n` use `j = n - k`; for `k ≥ n`, `take k` is the whole list. The strict index `j` of `h` has `j < n` or both sums are the totals, so `k = n - j` is strict. -/
theorem bottom_of_lorenz {n : ℕ} {x y : Fin n → ℝ} (h : LorenzDominates x y) :
    (∀ k, ((theta y).take k).sum ≤ ((theta x).take k).sum) ∧
      ∃ k, ((theta y).take k).sum < ((theta x).take k).sum := by
  have take_sum_eq : ∀ (l : List ℝ) (k : ℕ),
      (l.take k).sum = l.sum - (l.reverse.take (l.length - k)).sum := by
    intro l k
    rcases le_total k l.length with hk | hk
    · have hrev : l.reverse.take (l.length - k) = (l.drop k).reverse := by
        rw [List.take_reverse]
        congr 2
        omega
      rw [hrev, List.sum_reverse]
      have := List.sum_take_add_sum_drop l k
      linarith
    · have h0 : l.length - k = 0 := by omega
      rw [h0, List.take_zero, List.sum_nil, List.take_of_length_le hk]
      ring
  obtain ⟨htot, hdom, hstrict⟩ := h
  have hY : (theta y).sum = (theta x).sum := by
    rw [sum_theta, sum_theta, htot]
  have bot : ∀ (z : Fin n → ℝ) (k : ℕ),
      ((theta z).take k).sum = (theta z).sum - topSum z (n - k) := by
    intro z k
    rw [take_sum_eq, theta_length]
    rfl
  have hTx : ∀ z : Fin n → ℝ, ∀ j, n ≤ j → topSum z j = (theta z).sum := by
    intro z j hj
    unfold topSum
    rw [List.take_of_length_le (by simp [theta_length]; omega), List.sum_reverse]
  refine ⟨fun k => ?_, ?_⟩
  · rw [bot y k, bot x k, hY]
    linarith [hdom (n - k)]
  · obtain ⟨j, hj⟩ := hstrict
    have hjn : j < n := by
      by_contra hc
      push_neg at hc
      have h1 := hTx x j hc
      have h2 := hTx y j hc
      linarith
    refine ⟨n - j, ?_⟩
    have hnj : n - (n - j) = j := by omega
    rw [bot y (n - j), bot x (n - j), hnj, hY]
    linarith

end ExactGames.Skel
