import ExactGamesLeximin.ExactGames.Skel.Defs
import ExactGamesLeximin.ExactGames.Skel.L13_exists_small_t

/-!
# Lemma L14: `tangent_core`

Group: lex. Uses: `exists_small_t` (L13_exists_small_t).
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- Section 4 (l. 477–485): since the core is a polytope, `φ + t d ∈ Core(v)` for every `d` in the tangent cone and all small `t > 0`.

**Proof hint.** Let `s = univ.filter (fun T => ¬ Tight v φ T)`; there `slack v φ T > 0` (`hφ.2 T`). `exists_small_t s (slack v φ) (fun T => -xs d T)` gives `t₀`. For `0 < t ≤ t₀` and any `T`: `xs (φ + t d) T = xs φ T + t * xs d T` (`Finset.sum_add_distrib`, `Finset.mul_sum`). If `T` is tight and proper, `xs d T ≥ 0`; if `T = univ`, `xs d univ = 0`; if `T` is not tight, `t (-d(T)) ≤ t₀ max(0, -d(T)) ≤ slack` (split on the sign of `d(T)`). `nlinarith`/`linarith`. -/
theorem tangent_core {n : ℕ} {v : Finset (Fin n) → ℝ} {φ d : Fin n → ℝ} (hφ : φ ∈ Core v)
    (hd : InTangent v φ d) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t, 0 < t → t ≤ t₀ → (fun k => φ k + t * d k) ∈ Core v := by
  classical
  obtain ⟨t₀, ht₀, hsmall⟩ := exists_small_t (Finset.univ.filter (fun T => ¬ Tight v φ T))
    (slack v φ) (fun T => -xs d T) (fun T hT => by
      have hT' := (Finset.mem_filter.mp hT).2
      have := hφ.2 T
      unfold Tight at hT'
      unfold slack
      exact sub_pos.mpr (lt_of_le_of_ne this (fun e => hT' e.symm)))
  refine ⟨t₀, ht₀, fun t ht htt => ?_⟩
  have hxs : ∀ T, xs (fun k => φ k + t * d k) T = xs φ T + t * xs d T := by
    intro T
    unfold xs
    rw [Finset.sum_add_distrib, Finset.mul_sum]
  refine ⟨?_, fun T => ?_⟩
  · rw [hxs, hφ.1, hd.1]; ring
  · rw [hxs]
    by_cases hT : T = Finset.univ
    · subst hT; rw [hd.1]; have := hφ.1; linarith
    by_cases hTt : Tight v φ T
    · have := hd.2 T hT hTt
      unfold Tight at hTt
      rw [hTt]; nlinarith
    · have h1 := hsmall T (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTt⟩)
      unfold slack at h1
      have h2 : t * (-xs d T) ≤ t₀ * (-xs d T) ∨ -xs d T ≤ 0 := by
        by_cases hn : 0 ≤ -xs d T
        · exact Or.inl (mul_le_mul_of_nonneg_right htt hn)
        · exact Or.inr (by linarith)
      have hv := hφ.2 T
      rcases h2 with h2 | h2
      · nlinarith
      · nlinarith

end ExactGames.Skel
