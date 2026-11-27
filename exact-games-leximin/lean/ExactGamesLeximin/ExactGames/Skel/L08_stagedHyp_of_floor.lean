import ExactGamesLeximin.ExactGames.Skel.Defs

/-!
# Lemma L08: `stagedHyp_of_floor`

Group: common. Uses: none.
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- The hypothesis of Lemma 3.3 (l. 447–454) when every core allocation that is `≥ c` everywhere equals `ψ`, and `ψ ≥ c` (used for Propositions 6.1, 7.5, 7.6: 'Let `x ∈ core(v)` with `x ≥ 1_N` … Hence `x = φ`').

**Proof hint.** `intro μ ⟨i0, rfl⟩ x hx hlow hup i _`. Show `∀ k, c ≤ x k`: if `ψ k < ψ i0` then `x k = ψ k ≥ c` (`hlow`), else `x k ≥ ψ i0 ≥ c` (`hup`). Then `h x hx this` gives `x = ψ`; `rw`. -/
theorem stagedHyp_of_floor {n : ℕ} {v : Finset (Fin n) → ℝ} {ψ : Fin n → ℝ} (c : ℝ)
    (hc : ∀ i, c ≤ ψ i) (h : ∀ x ∈ Core v, (∀ i, c ≤ x i) → x = ψ) : StagedHyp v ψ := by
  intro μ hμ x hx hlow hup i hi
  obtain ⟨i0, rfl⟩ := hμ
  have hall : ∀ k, c ≤ x k := by
    intro k
    by_cases hk : ψ k < ψ i0
    · rw [hlow k hk]
      exact hc k
    · push_neg at hk
      exact le_trans (hc i0) (hup k hk)
  have hxψ : x = ψ := h x hx hall
  rw [hxψ]
  exact hi

end ExactGames.Skel
