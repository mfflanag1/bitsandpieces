import ExactGamesLeximin.ExactGames.Skel.Defs
import ExactGamesLeximin.ExactGames.Skel.L82_F2_pair_lb
import ExactGamesLeximin.ExactGames.Skel.L69_F2_core
import ExactGamesLeximin.ExactGames.Skel.L81_F2_cut
import ExactGamesLeximin.ExactGames.Skel.L09_indec_of_anchor
import ExactGamesLeximin.ExactGames.Skel.L11_link_pair
import ExactGamesLeximin.ExactGames.Skel.L04_envOf_bounds
import ExactGamesLeximin.ExactGames.Skel.L05_cf_facts

/-!
# Lemma L83: `F2_indec`

Group: fam2. Uses: `F2_pair_lb` (L82_F2_pair_lb), `F2_core` (L69_F2_core), `F2_cut` (L81_F2_cut), `indec_of_anchor` (L09_indec_of_anchor), `link_pair` (L11_link_pair), `envOf_bounds` (L04_envOf_bounds), `cf_facts` (L05_cf_facts).
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- **Proposition 6.2**: `v` is indecomposable (`p₁` has positive pair worth with everybody).

**Proof hint.** `indec_of_anchor ⟨0, _⟩`; for `i ≠ 0`, `link_pair` with `0 < D ≤ v({0, i})`: lower bound by `envOf_bounds` (`xs (F2.G m h j) {0, i} = gen j 0 + gen j i.val`, `Finset.sum_pair`) and `F2_pair_lb`; `D > 0` from `F2_cut`. -/
theorem F2_indec (m h : ℕ) (hm : 2 ≤ m) (hh : 4 ≤ h) : ¬ Decomposable (F2.game m h) := by
  have hcore := F2_core m h hm hh
  have hz : ZeroNormalized (F2.game m h) := hcore.2.2.1
  have hτ : ∀ j, xs (F2.G m h j) univ = F2.game m h univ := fun j => (hcore.1 j).1
  have hEB := envOf_bounds (F2.G m h) hτ
  have hD : 0 < F2.D h := (F2_cut m h hm hh).2.2.2
  obtain ⟨z, hz0⟩ : ∃ z : Fin (m + h), z.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  have hpos : ∀ j : Fin (m + h), j ≠ z → 0 < F2.game m h {z, j} := by
    intro j hj
    have hj1 : 1 ≤ j.val := by
      by_contra hc
      exact hj (Fin.ext (by omega))
    have hlow := (hEB ({z, j} : Finset (Fin (m + h))) (F2.D h)).1 (fun k => by
      show F2.D h ≤ ∑ i ∈ ({z, j} : Finset (Fin (m + h))), F2.G m h k i
      rw [Finset.sum_pair (fun e => hj e.symm)]
      show F2.D h ≤ F2.gen m h k z.val + F2.gen m h k j.val
      rw [hz0]
      exact F2_pair_lb m h hm hh k j.val hj1 j.isLt)
    exact lt_of_lt_of_le hD hlow.1
  apply indec_of_anchor z
  intro A hadd ha j
  by_cases hj : j = z
  · rw [hj]; exact ha
  · exact link_pair hz hadd ha (fun e => hj e.symm) (hpos j hj)

end ExactGames.Skel
