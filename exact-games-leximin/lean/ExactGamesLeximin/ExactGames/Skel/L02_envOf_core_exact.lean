import ExactGamesLeximin.ExactGames.Skel.Defs
import ExactGamesLeximin.ExactGames.Skel.L01_envOf_spec

/-!
# Lemma L02: `envOf_core_exact`

Group: common. Uses: `envOf_spec` (L01_envOf_spec).
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- Lemma 3.1: with a common total `τ`, every generator lies in `Core(v)` and `v` is exact.

**Proof hint.** As `envelope_mem_core`/`envelope_exact` in `Basic.lean`. `v(N) = τ`: by `envOf_spec` `v(N) = G_j(N) = τ` for the attaining `j`. Core: `⟨by rw [..]; exact hτ j, fun S => (envOf_spec G S).1 j⟩`. Exact: the attaining `j` of `S`. -/
theorem envOf_core_exact {n : ℕ} {ι : Type} [Fintype ι] [Nonempty ι] (G : ι → Fin n → ℝ) {τ : ℝ}
    (hτ : ∀ j, xs (G j) univ = τ) : (∀ j, G j ∈ Core (envOf G)) ∧ IsExact (envOf G) := by
  have key : ∀ S : Finset (Fin n), ∃ j, envOf G S = xs (G j) S := by
    intro S
    unfold envOf
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' (s := (Finset.univ : Finset ι)) Finset.univ_nonempty (fun j => xs (G j) S)
    exact ⟨j, hj⟩
  have le : ∀ (j : ι) (S : Finset (Fin n)), envOf G S ≤ xs (G j) S := by
    intro j S
    unfold envOf
    exact Finset.inf'_le _ (Finset.mem_univ j)
  have hU : ∀ j, xs (G j) univ = envOf G univ := by
    intro j
    obtain ⟨j', hj'⟩ := key univ
    rw [hj', hτ j, hτ j']
  have hmem : ∀ j, G j ∈ Core (envOf G) := fun j => ⟨hU j, fun S => le j S⟩
  refine ⟨hmem, ?_⟩
  intro S _
  obtain ⟨j, hj⟩ := key S
  exact ⟨G j, hmem j, hj.symm⟩

end ExactGames.Skel
