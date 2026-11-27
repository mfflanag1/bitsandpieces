import ExactGamesLeximin.ExactGames.Skel.Defs
import ExactGamesLeximin.ExactGames.Skel.L42_normal_identity
import ExactGamesLeximin.ExactGames.Skel.L36_split_basic

/-!
# Lemma L43: `improve_iii`

Group: sec7. Uses: `normal_identity` (L42_normal_identity), `split_basic` (L36_split_basic).
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- **Lemma 7.3 (iii)** (l. 1083–1084, 1094–1096): some `d^f ∈ 𝒟_L` has `d^f(P) = φ_f (> 0)`.

**Proof hint.** Exactness of `{f}` and zero-normalization give `z ∈ Core v` with `z f = 0`. Take `d = z - φ`. `InDL`: for tight `T`, `nuPair … T d = xs z T - xs φ T ≥ 0` (`normal_identity`, `hz.2 T`). Rigidity (`rigidity`): `xs z (insert f P) = v (insert f P) = xs φ (insert f P)`, so `xs z P - xs φ P = φ f - z f = φ f` (`Finset.sum_sub_distrib`). -/
theorem improve_iii {n : ℕ} {v : Finset (Fin n) → ℝ} {φ : Fin n → ℝ} {L P Q : Finset (Fin n)} {f g : Fin n}
    (hs : SplitHyp v φ L P Q f g) : ∃ d : Fin n → ℝ, InDL v φ P Q f g d ∧ ∑ i ∈ P, d i = φ f := by
  obtain ⟨hfL, hgL, hH, -, -, -, -, -, -, hfP, hfQ, hgP, hgQ, hcompl⟩ := split_basic hs
  obtain ⟨z, hz, hzf⟩ := hs.exact {f} (Finset.singleton_nonempty f)
  have hzf0 : z f = 0 := by
    have h := hzf
    unfold xs at h
    rw [Finset.sum_singleton, hs.zero f] at h
    exact h
  have hzT := (rigidity hs.lmin.1 hcompl hs.tight1 hs.tight2).2 z hz
  have t1 : xs z (insert f P) = v (insert f P) := hzT.1
  have t2 : xs φ (insert f P) = v (insert f P) := hs.tight1
  unfold xs at t1 t2
  rw [Finset.sum_insert hfP] at t1 t2
  refine ⟨fun i => z i - φ i, ?_, ?_⟩
  · intro T _ hT
    rw [← normal_identity hs hz T]
    have h1 := hz.2 T
    have h2 : xs φ T = v T := hT
    linarith
  · show ∑ i ∈ P, (z i - φ i) = φ f
    rw [Finset.sum_sub_distrib]
    linarith

end ExactGames.Skel
