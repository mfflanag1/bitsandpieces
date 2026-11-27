import ExactGamesLeximin.ExactGames.Skel.Defs
import ExactGamesLeximin.ExactGames.Skel.L01_envOf_spec

/-!
# Lemma L03: `envOf_zero_int`

Group: common. Uses: `envOf_spec` (L01_envOf_spec).
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- Lemma 3.1: zero-normalized if the generators are nonnegative and every coordinate vanishes in one of them; integer-valued if the generators are integral.

**Proof hint.** (1) As `envelope_zeroNormalized` (`Basic.lean`): `le_antisymm` with `(envOf_spec G {i}).1 j` (where `G j i = 0`, `xs _ {i} = G j i` by `Finset.sum_singleton`) and `Finset.le_inf'`. (2) `obtain ⟨j, hj⟩ := (envOf_spec G S).2`; `xs (G j) S = ∑ i ∈ S, (z i : ℝ)` with `z` chosen by `choose`; take `∑ i ∈ S, z i` and `push_cast`. -/
theorem envOf_zero_int {n : ℕ} {ι : Type} [Fintype ι] [Nonempty ι] (G : ι → Fin n → ℝ) :
    ((∀ j i, 0 ≤ G j i) → (∀ i, ∃ j, G j i = 0) → ZeroNormalized (envOf G)) ∧
    ((∀ j i, ∃ z : ℤ, G j i = z) → IntegerValued (envOf G)) := by
  have key : ∀ S : Finset (Fin n), ∃ j, envOf G S = xs (G j) S := by
    intro S
    unfold envOf
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' (s := (Finset.univ : Finset ι)) Finset.univ_nonempty (fun j => xs (G j) S)
    exact ⟨j, hj⟩
  constructor
  · intro hnn hz i
    obtain ⟨j, hj⟩ := hz i
    apply le_antisymm
    · have h1 : envOf G {i} ≤ xs (G j) {i} := by
        unfold envOf
        exact Finset.inf'_le _ (Finset.mem_univ j)
      have h2 : xs (G j) {i} = 0 := by
        simp only [xs, Finset.sum_singleton]
        exact hj
      linarith
    · unfold envOf
      apply Finset.le_inf'
      intro j' _
      simp only [xs, Finset.sum_singleton]
      exact hnn j' i
  · intro hint S
    choose z hz using hint
    obtain ⟨j, hj⟩ := key S
    refine ⟨∑ i ∈ S, z j i, ?_⟩
    rw [hj]
    simp only [xs, hz, Int.cast_sum]

end ExactGames.Skel
