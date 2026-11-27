import ExactGamesLeximin.ExactGames.Skel.Defs
import ExactGamesLeximin.ExactGames.Skel.L95_F3_links_Q
import ExactGamesLeximin.ExactGames.Skel.L96_F3_links_m3
import ExactGamesLeximin.ExactGames.Skel.L87_F3_core
import ExactGamesLeximin.ExactGames.Skel.L09_indec_of_anchor
import ExactGamesLeximin.ExactGames.Skel.L11_link_pair
import ExactGamesLeximin.ExactGames.Skel.L10_link_ext
import ExactGamesLeximin.ExactGames.Skel.L04_envOf_bounds
import ExactGamesLeximin.ExactGames.Skel.L05_cf_facts
import ExactGamesLeximin.ExactGames.Skel.L06_cf_set_facts

/-!
# Lemma L97: `F3_indec`

Group: fam3. Uses: `F3_links_Q` (L95_F3_links_Q), `F3_links_m3` (L96_F3_links_m3), `F3_core` (L87_F3_core), `indec_of_anchor` (L09_indec_of_anchor), `link_pair` (L11_link_pair), `link_ext` (L10_link_ext), `envOf_bounds` (L04_envOf_bounds), `cf_facts` (L05_cf_facts), `cf_set_facts` (L06_cf_set_facts).
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- **Proposition 6.3**: `v` is indecomposable (l. 990–994).

**Proof hint.** `m ≥ 4`: anchor `⟨3, _⟩ ∈ Q`, `link_pair` with `v({3, i}) ≥ 1` (`envOf_bounds`, `F3_links_Q`). `m = 3` (`subst`): anchor `r_h = ⟨h + 2, _⟩`; `link_pair` for `0`, `2` and `3 ≤ i < h + 2`; then `T = cf {0, 2, h+2} ⊆ A` and `link_ext` adds `1` (`F3_links_m3`, `cf_set_facts`). -/
theorem F3_indec (m h : ℕ) (hm : 3 ≤ m) (hh : 2 ≤ h) : ¬ Decomposable (F3.game m h) := by
  have hz : ZeroNormalized (F3.game m h) := (F3_core m h hm hh).2.2.1
  rcases Nat.lt_or_ge m 4 with hlt4 | hge4
  · -- m = 3: the anchor is the last H-player `h + 2`
    have hm3 : m = 3 := by omega
    subst hm3
    obtain ⟨L1, L2, L3, L4⟩ := F3_links_m3 h hh
    apply indec_of_anchor (⟨h + 2, by omega⟩ : Fin (3 + h))
    intro A hadd hA
    -- every pair {anchor, j} with j.val ≠ 1 is a positive pair
    have hpairpos : ∀ j : Fin (3 + h), j.val ≠ h + 2 →
        (∀ g, 0 < F3.gen 3 h g j.val + F3.gen 3 h g (h + 2)) →
        0 < F3.game 3 h {(⟨h + 2, by omega⟩ : Fin (3 + h)), j} := by
      intro j hjne hg
      have hne : (⟨h + 2, by omega⟩ : Fin (3 + h)) ≠ j := fun e => hjne (congrArg Fin.val e).symm
      obtain ⟨g, hgeq⟩ := (envOf_spec (F3.G 3 h) {(⟨h + 2, by omega⟩ : Fin (3 + h)), j}).2
      show 0 < envOf (F3.G 3 h) _
      rw [hgeq]
      show 0 < ∑ k ∈ ({(⟨h + 2, by omega⟩ : Fin (3 + h)), j} : Finset (Fin (3 + h))),
        F3.gen 3 h g k.val
      rw [Finset.sum_pair hne]
      have := hg g
      show 0 < F3.gen 3 h g (h + 2) + F3.gen 3 h g j.val
      linarith
    have hGood : ∀ j : Fin (3 + h), j.val ≠ 1 → j ∈ A := by
      intro j hj1
      by_cases hja : j.val = h + 2
      · have : j = ⟨h + 2, by omega⟩ := Fin.ext hja
        rw [this]; exact hA
      have hij : (⟨h + 2, by omega⟩ : Fin (3 + h)) ≠ j := fun e => hja (congrArg Fin.val e).symm
      refine link_pair hz hadd hA hij (hpairpos j hja ?_)
      rcases (show j.val = 0 ∨ j.val = 2 ∨ (3 ≤ j.val ∧ j.val < h + 2) by omega) with h0 | h2 | h3
      · rw [h0]; exact L1
      · rw [h2]; exact L2
      · exact fun g => L3 j.val h3.1 h3.2 g
    -- player 1 is recovered through `link_ext` from the coalition {0, 2, h + 2} ⊆ A
    intro j
    by_cases hj1 : j.val = 1
    · have hT : cf (3 + h) {0, 2, h + 2} ⊆ A := by
        intro x hx
        have hx' : x.val ∈ ({0, 2, h + 2} : Finset ℕ) := by simpa [cf] using hx
        apply hGood
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
        omega
      have hjT : j ∉ cf (3 + h) {0, 2, h + 2} := by
        intro hj
        have : j.val ∈ ({0, 2, h + 2} : Finset ℕ) := by simpa [cf] using hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        omega
      have key := (cf_set_facts (n := 3 + h) ({0, 2, h + 2} : Finset ℕ) ∅).2.2.2.2.2.1 j
      rw [hj1] at key
      refine link_ext hz hadd hT hjT ?_
      rw [← key]
      exact L4
    · exact hGood j hj1
  · apply indec_of_anchor (⟨3, by omega⟩ : Fin (m + h))
    intro A hadd hA j
    by_cases hja : j = ⟨3, by omega⟩
    · rw [hja]; exact hA
    have hij : (⟨3, by omega⟩ : Fin (m + h)) ≠ j := fun e => hja e.symm
    refine link_pair hz hadd hA hij ?_
    obtain ⟨g, hgeq⟩ := (envOf_spec (F3.G m h) {(⟨3, by omega⟩ : Fin (m + h)), j}).2
    show 0 < envOf (F3.G m h) _
    rw [hgeq]
    show 0 < ∑ k ∈ ({(⟨3, by omega⟩ : Fin (m + h)), j} : Finset (Fin (m + h))), F3.gen m h g k.val
    rw [Finset.sum_pair hij]
    have hQ : (3 : ℕ) ∈ F3.Q m := by simp [F3.Q]; omega
    have := F3_links_Q m h hm hh hge4 g 3 hQ j.val j.isLt (fun e => hja (Fin.ext e))
    show 0 < F3.gen m h g 3 + F3.gen m h g j.val
    linarith

end ExactGames.Skel
