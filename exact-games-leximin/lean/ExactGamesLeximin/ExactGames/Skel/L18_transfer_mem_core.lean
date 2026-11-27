import ExactGamesLeximin.ExactGames.Skel.Defs

/-!
# Lemma L18: `transfer_mem_core`

Group: lex. Uses: none.
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- Egalitarian core property, first step: moving `ε` from `j` to `i` keeps a core allocation in the core when every coalition containing `j` but not `i` has slack at least `ε`.

**Proof hint.** `xs (shift φ i j ε) T = xs φ T + [i ∈ T] ε - [j ∈ T] ε` (`Finset.sum_add_distrib`, `Finset.sum_sub_distrib`, `Finset.sum_ite_eq'`). `T = univ`: unchanged. If `j ∈ T`, `i ∉ T`: `xs φ T - ε ≥ v T` by `hsl` (unfold `slack`). Otherwise the change is `≥ 0` (`hε`). -/
theorem transfer_mem_core {n : ℕ} {v : Finset (Fin n) → ℝ} {φ : Fin n → ℝ} (hφ : φ ∈ Core v)
    {i j : Fin n} (hij : i ≠ j) {ε : ℝ} (hε : 0 ≤ ε)
    (hsl : ∀ T, j ∈ T → i ∉ T → ε ≤ slack v φ T) : shift φ i j ε ∈ Core v := by
  have key : ∀ S : Finset (Fin n), xs (shift φ i j ε) S =
      xs φ S + (if i ∈ S then ε else 0) - (if j ∈ S then ε else 0) := by
    intro S
    simp [xs, shift, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  refine ⟨?_, fun S => ?_⟩
  · rw [key univ, if_pos (mem_univ i), if_pos (mem_univ j)]
    have h : xs φ univ = v univ := hφ.1
    linarith
  · rw [key S]
    by_cases hjS : j ∈ S
    · by_cases hiS : i ∈ S
      · rw [if_pos hiS, if_pos hjS]
        linarith [hφ.2 S]
      · rw [if_neg hiS, if_pos hjS]
        have := hsl S hjS hiS
        unfold slack at this
        linarith
    · rw [if_neg hjS]
      by_cases hiS : i ∈ S
      · rw [if_pos hiS]
        linarith [hφ.2 S]
      · rw [if_neg hiS]
        linarith [hφ.2 S]

end ExactGames.Skel
