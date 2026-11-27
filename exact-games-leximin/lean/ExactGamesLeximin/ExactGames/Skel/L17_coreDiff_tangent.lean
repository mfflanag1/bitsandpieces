import ExactGamesLeximin.ExactGames.Skel.Defs

/-!
# Lemma L17: `coreDiff_tangent`

Group: lex. Uses: none.
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- Section 4 (l. 483–485): `z - φ` lies in the tangent cone for every `z ∈ Core(v)`.

**Proof hint.** `xs (z - φ) T = xs z T - xs φ T` (`Finset.sum_sub_distrib`). `univ`: both equal `v univ`. Tight `T`: `xs z T ≥ v T = xs φ T`. -/
theorem coreDiff_tangent {n : ℕ} {v : Finset (Fin n) → ℝ} {φ z : Fin n → ℝ} (hφ : φ ∈ Core v)
    (hz : z ∈ Core v) : InTangent v φ (fun k => z k - φ k) := by
  refine ⟨?_, fun T _ hT => ?_⟩
  · show ∑ k ∈ univ, (z k - φ k) = 0
    rw [Finset.sum_sub_distrib]
    have h1 : xs z univ = v univ := hz.1
    have h2 : xs φ univ = v univ := hφ.1
    unfold xs at h1 h2
    linarith
  · have hT' : xs φ T = v T := hT
    have hz' : v T ≤ xs z T := hz.2 T
    show 0 ≤ ∑ k ∈ T, (z k - φ k)
    rw [Finset.sum_sub_distrib]
    unfold xs at hT' hz'
    linarith

end ExactGames.Skel
