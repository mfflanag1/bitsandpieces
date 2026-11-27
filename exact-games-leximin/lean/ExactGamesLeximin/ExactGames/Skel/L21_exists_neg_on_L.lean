import ExactGamesLeximin.ExactGames.Skel.Defs
import ExactGamesLeximin.ExactGames.Skel.L16_no_improve
import ExactGamesLeximin.ExactGames.Skel.L17_coreDiff_tangent

/-!
# Lemma L21: `exists_neg_on_L`

Group: lex. Uses: `no_improve` (L16_no_improve), `coreDiff_tangent` (L17_coreDiff_tangent).
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- (`eq:3b`) (l. 591–596), first half: a core allocation that pays `H` less than `φ` does pays some player of `L` less than `φ`.

**Proof hint.** By contradiction `z ≥ φ` on `L`; `no_improve hφ hcut (coreDiff_tangent hφ.1 hz)` gives `z = φ` on `L`, so `xs z L = xs φ L`. With `H = Lᶜ` (`hcut.2.2.1`) and `xs z univ = v univ = xs φ univ` (`Finset.sum_add_sum_compl`), `xs z H = xs φ H`, contradicting `hzH`. -/
theorem exists_neg_on_L {n : ℕ} {v : Finset (Fin n) → ℝ} {φ z : Fin n → ℝ} (hφ : IsLmin v φ)
    {L H : Finset (Fin n)} (hcut : IsCut φ L H) (hz : z ∈ Core v) (hzH : xs z H < xs φ H) :
    ∃ i ∈ L, z i < φ i := by
  by_contra hno
  push_neg at hno
  have hdz := no_improve hφ hcut (coreDiff_tangent hφ.1 hz) (fun i hi => sub_nonneg.mpr (hno i hi))
  have hsumL : xs z L = xs φ L := Finset.sum_congr rfl (fun i hi => by
    have h0 : z i - φ i = 0 := hdz i hi
    linarith)
  have hz' : xs z univ = v univ := hz.1
  have hφ' : xs φ univ = v univ := hφ.1.1
  have hs1 : xs z L + xs z H = xs z univ := by
    rw [hcut.2.2.1]
    exact Finset.sum_add_sum_compl L z
  have hs2 : xs φ L + xs φ H = xs φ univ := by
    rw [hcut.2.2.1]
    exact Finset.sum_add_sum_compl L φ
  linarith

end ExactGames.Skel
