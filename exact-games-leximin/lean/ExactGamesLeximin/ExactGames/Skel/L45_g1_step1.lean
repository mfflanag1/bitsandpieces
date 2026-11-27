import ExactGamesLeximin.ExactGames.Skel.Defs
import ExactGamesLeximin.ExactGames.Skel.L41_improve_ii
import ExactGamesLeximin.ExactGames.Skel.L44_improve_iv
import ExactGamesLeximin.ExactGames.Skel.L36_split_basic

/-!
# Lemma L45: `g1_step1`

Group: sec7. Uses: `improve_ii` (L41_improve_ii), `improve_iv` (L44_improve_iv), `split_basic` (L36_split_basic).
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- Proof of Proposition 7.4, Step 1 (l. 1113–1118): with `P = {a}` and `q ≤ 2`, there is a `φ`-tight `T = R ∪ {f}`, `∅ ≠ R ⊆ Q`.

**Proof hint.** `improve_ii` with `A = {a}`: `P ∩ A = {a}`, `Q ∩ A = ∅` (disjoint), so `(T ∩ {a}).card < [f ∈ T]`: `f ∈ T`, `a ∉ T`. If `g ∈ T`, `improve_iv` (`T ∩ P = ∅`) gives `|Q ∖ T| ≥ 2`, so `Q.card = 2` and `T ∩ Q = ∅`; then `T ⊆ {f, g}` (`univ = {a} ∪ Q ∪ {f, g}`), `T = {f, g}`, not tight (`split_basic`). So `g ∉ T`; take `R = T ∩ Q`: `T = insert f R`; `R` nonempty since `{f}` is not tight. -/
theorem g1_step1 {n : ℕ} {v : Finset (Fin n) → ℝ} {φ : Fin n → ℝ} {L P Q : Finset (Fin n)} {f g : Fin n}
    (hs : SplitHyp v φ L P Q f g) {a : Fin n} (hP : P = {a}) (hq : Q.card ≤ 2) :
    ∃ R ⊆ Q, R.Nonempty ∧ Tight v φ (insert f R) := by
  obtain ⟨hfL, hgL, hH, -, -, -, h7, -, h9, hfP, hfQ, hgP, hgQ, -⟩ := split_basic hs
  have hL' : ∀ x, x ∈ L ↔ x ∈ P ∨ x ∈ Q := fun x => by rw [← hs.union, Finset.mem_union]
  have ha_P : a ∈ P := by rw [hP]; exact Finset.mem_singleton_self a
  have ha_L : a ∈ L := (hL' a).2 (Or.inl ha_P)
  have haQ : a ∉ Q := fun h => Finset.disjoint_left.mp hs.disj ha_P h
  have hA : ({a} : Finset (Fin n)) ⊆ L := Finset.singleton_subset_iff.mpr ha_L
  have hPa : P ∩ {a} = {a} := by rw [hP]; exact Finset.inter_self _
  have hQa : Q ∩ {a} = ∅ :=
    Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_singleton_right.mpr haQ)
  obtain ⟨T, -, hT, hlt⟩ := improve_ii hs hA (Finset.singleton_nonempty a)
  rw [hPa, hQa] at hlt
  simp only [Finset.card_singleton, Finset.card_empty, ite_self, add_zero] at hlt
  have hfT : f ∈ T := by
    by_contra hfT
    rw [if_neg hfT] at hlt
    omega
  rw [if_pos hfT] at hlt
  have haT : a ∉ T := by
    intro h
    have hmem : a ∈ T ∩ {a} := Finset.mem_inter.mpr ⟨h, Finset.mem_singleton_self a⟩
    have hc := Finset.card_pos.mpr ⟨a, hmem⟩
    omega
  by_cases hgT : g ∈ T
  · exfalso
    have hd : Disjoint T P := by
      rw [hP]; exact Finset.disjoint_singleton_right.mpr haT
    have h2 := improve_iv hs hT hfT hgT hd
    have hcs := Finset.card_sdiff_add_card_inter Q T
    have hQT : Q ∩ T = ∅ := Finset.card_eq_zero.mp (by omega)
    have hsub : T ⊆ {f, g} := by
      intro x hx
      by_cases hxL : x ∈ L
      · rcases (hL' x).1 hxL with hxP | hxQ
        · exfalso
          rw [hP] at hxP
          have hxa : x = a := Finset.mem_singleton.mp hxP
          exact haT (by rw [← hxa]; exact hx)
        · exfalso
          have hm : x ∈ Q ∩ T := Finset.mem_inter.mpr ⟨hxQ, hx⟩
          rw [hQT] at hm
          exact absurd hm (by simp)
      · exact (Finset.ext_iff.mp hH x).2 (Finset.mem_compl.mpr hxL)
    have hfg_sub : ({f, g} : Finset (Fin n)) ⊆ T := by
      intro x hx
      rcases Finset.mem_insert.mp hx with h | h
      · rw [h]; exact hfT
      · rw [Finset.mem_singleton.mp h]; exact hgT
    have hTeq : T = {f, g} := Finset.Subset.antisymm hsub hfg_sub
    exact h9 (by rw [← hTeq]; exact hT)
  · have hTeq : T = insert f (T ∩ Q) := by
      ext x
      constructor
      · intro hx
        by_cases hxL : x ∈ L
        · rcases (hL' x).1 hxL with hxP | hxQ
          · exfalso
            rw [hP] at hxP
            have hxa : x = a := Finset.mem_singleton.mp hxP
            exact haT (by rw [← hxa]; exact hx)
          · rw [Finset.mem_insert, Finset.mem_inter]
            exact Or.inr ⟨hx, hxQ⟩
        · have hxfg : x ∈ ({f, g} : Finset (Fin n)) := (Finset.ext_iff.mp hH x).2 (Finset.mem_compl.mpr hxL)
          rcases Finset.mem_insert.mp hxfg with h | h
          · rw [Finset.mem_insert]; exact Or.inl h
          · exfalso
            exact hgT (by rw [← Finset.mem_singleton.mp h]; exact hx)
      · intro hx
        rcases Finset.mem_insert.mp hx with h | h
        · rw [h]; exact hfT
        · exact (Finset.mem_inter.mp h).1
    refine ⟨T ∩ Q, Finset.inter_subset_right, ?_, ?_⟩
    · by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hfe : insert f (T ∩ Q) = {f} := by rw [hne, Finset.insert_empty]
      have hT1 : Tight v φ {f} := by
        rw [← hfe, ← hTeq]; exact hT
      exact h7 hT1
    · rw [← hTeq]; exact hT

end ExactGames.Skel
