import ExactGamesLeximin.ExactGames.Skel.Defs
import ExactGamesLeximin.ExactGames.Skel.L01_envOf_spec
import ExactGamesLeximin.ExactGames.Skel.L02_envOf_core_exact

/-!
# Lemma L04: `envOf_bounds`

Group: common. Uses: `envOf_spec` (L01_envOf_spec), `envOf_core_exact` (L02_envOf_core_exact).
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- Lemma 3.1 and the identity after it (l. 422–424): a lower bound on every `G_j(S)` bounds `v(S)` and `x(S)` from below for core `x`; an upper bound on every `G_j(S)` bounds `x(S)` from above, since `v(N∖S) = v(N) - max_j G_j(S)`.

**Proof hint.** (1) `Finset.le_inf'`, then `x(S) ≥ v(S)` (`hx.2 S`). (2) Take `j` attaining `v(Sᶜ)` (`envOf_spec`): `x(Sᶜ) ≥ v(Sᶜ) = G_j(Sᶜ) = τ - G_j(S) ≥ τ - c`; `x(S) + x(Sᶜ) = x(N) = v(N) = τ` (`Finset.sum_add_sum_compl`, `envOf_core_exact` for `v(N) = τ`); `linarith`. -/
theorem envOf_bounds {n : ℕ} {ι : Type} [Fintype ι] [Nonempty ι] (G : ι → Fin n → ℝ) {τ : ℝ}
    (hτ : ∀ j, xs (G j) univ = τ) (S : Finset (Fin n)) (c : ℝ) :
    ((∀ j, c ≤ xs (G j) S) → c ≤ envOf G S ∧ ∀ x ∈ Core (envOf G), c ≤ xs x S) ∧
    ((∀ j, xs (G j) S ≤ c) → ∀ x ∈ Core (envOf G), xs x S ≤ c) := by
  have key : ∀ S : Finset (Fin n), ∃ j, envOf G S = xs (G j) S := by
    intro S
    unfold envOf
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' (s := (Finset.univ : Finset ι)) Finset.univ_nonempty (fun j => xs (G j) S)
    exact ⟨j, hj⟩
  have hsplit : ∀ (y : Fin n → ℝ) (T : Finset (Fin n)), xs y Tᶜ + xs y T = xs y univ := by
    intro y T
    exact Finset.sum_compl_add_sum T y
  obtain ⟨j0, hj0⟩ := key univ
  have hEU : envOf G univ = τ := by rw [hj0, hτ j0]
  constructor
  · intro h
    have h1a : c ≤ envOf G S := by
      unfold envOf
      apply Finset.le_inf'
      intro j' _
      exact h j'
    exact ⟨h1a, fun x hx => le_trans h1a (hx.2 S)⟩
  · intro h x hx
    obtain ⟨j, hj⟩ := key Sᶜ
    have hC : envOf G Sᶜ ≤ xs x Sᶜ := hx.2 Sᶜ
    have hxU : xs x univ = τ := by rw [hx.1, hEU]
    linarith [hsplit (G j) S, hsplit x S, hτ j, h j, hj, hC, hxU]

end ExactGames.Skel
