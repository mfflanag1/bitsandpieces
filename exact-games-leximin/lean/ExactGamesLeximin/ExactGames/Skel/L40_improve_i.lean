import ExactGamesLeximin.ExactGames.Skel.Defs
import ExactGamesLeximin.ExactGames.Skel.L39_ext_tangent
import ExactGamesLeximin.ExactGames.Skel.L16_no_improve

/-!
# Lemma L40: `improve_i`

Group: sec7. Uses: `ext_tangent` (L39_ext_tangent), `no_improve` (L16_no_improve).
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- **Lemma 7.3 (i)** (l. 1075–1091): if `d ∈ 𝒟_L` and `d ≥ 0` then `d = 0` (on `L`).

**Proof hint.** `no_improve hs.lmin hs.cut` applied to `extL P Q f g d` (`ext_tangent`), which agrees with `d` on `L`. -/
theorem improve_i {n : ℕ} {v : Finset (Fin n) → ℝ} {φ : Fin n → ℝ} {L P Q : Finset (Fin n)} {f g : Fin n}
    (hs : SplitHyp v φ L P Q f g) {d : Fin n → ℝ} (hd : InDL v φ P Q f g d)
    (hnn : ∀ i ∈ L, 0 ≤ d i) : ∀ i ∈ L, d i = 0 := by
  have ht := (ext_tangent hs d).2.2.1 hd
  have hL0 : ∀ i ∈ L, 0 ≤ extL P Q f g d i := fun i hi => by
    rw [(ext_tangent hs d).2.2.2 i hi]; exact hnn i hi
  intro i hi
  have h0 := no_improve hs.lmin hs.cut ht hL0 i hi
  rw [← (ext_tangent hs d).2.2.2 i hi]
  exact h0

end ExactGames.Skel
