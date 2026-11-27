import ExactGamesLeximin.ExactGames.Skel.Defs

/-!
# Lemma L01: `envOf_spec`

Group: common. Uses: none.
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- Lemma 3.1 (l. 406–424), the two defining facts of the lower envelope: `v(S) ≤ G_j(S)` for every `j`, and the minimum is attained.

**Proof hint.** `unfold envOf`; first part `Finset.inf'_le _ (mem_univ j)`; second part `Finset.exists_mem_eq_inf'` (with `univ_nonempty`). Compare `envelope_le`, `envelope_attained` in `Basic.lean`. -/
theorem envOf_spec {n : ℕ} {ι : Type} [Fintype ι] [Nonempty ι] (G : ι → Fin n → ℝ)
    (S : Finset (Fin n)) : (∀ j, envOf G S ≤ xs (G j) S) ∧ ∃ j, envOf G S = xs (G j) S := by
  refine ⟨fun j => ?_, ?_⟩
  · unfold envOf
    exact Finset.inf'_le _ (Finset.mem_univ j)
  · unfold envOf
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' (s := (Finset.univ : Finset ι)) Finset.univ_nonempty (fun j => xs (G j) S)
    exact ⟨j, hj⟩

end ExactGames.Skel
