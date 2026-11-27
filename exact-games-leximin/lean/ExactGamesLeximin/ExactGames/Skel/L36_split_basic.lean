import ExactGamesLeximin.ExactGames.Skel.Defs

/-!
# Lemma L36: `split_basic`

Group: sec7. Uses: none.
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- Section 7 setup (l. 1026–1040, 1104–1107): `f, g ∉ L`, `{f, g} = Lᶜ`, `0 ≤ φ_i < φ_f, φ_g` on `L`, and `{f}`, `{g}`, `{f, g}` are not `φ`-tight.

**Proof hint.** From `hs.cut = ⟨hL, _, hH, hlt⟩` (`hH : {f, g} = Lᶜ`). `0 ≤ φ i`: `nonneg_of_core hs.zero hs.lmin.1`. Positivity from any `i ∈ L`. `{f}` not tight: `v {f} = 0 < φ f` (`hs.zero`); `{f, g}`: `hs.slack`. `f ∉ P` since `P ⊆ L` (`hs.union`). Last part: `ext`; `{f, g} = Lᶜ` and `L = P ∪ Q` with `P, Q` disjoint. -/
theorem split_basic {n : ℕ} {v : Finset (Fin n) → ℝ} {φ : Fin n → ℝ} {L P Q : Finset (Fin n)} {f g : Fin n}
    (hs : SplitHyp v φ L P Q f g) :
    f ∉ L ∧ g ∉ L ∧ ({f, g} : Finset (Fin n)) = Lᶜ ∧ (∀ i ∈ L, 0 ≤ φ i ∧ φ i < φ f ∧ φ i < φ g) ∧
    0 < φ f ∧ 0 < φ g ∧ ¬ Tight v φ {f} ∧ ¬ Tight v φ {g} ∧ ¬ Tight v φ {f, g} ∧
    f ∉ P ∧ f ∉ Q ∧ g ∉ P ∧ g ∉ Q ∧ insert g Q = (insert f P)ᶜ := by
  have hH := hs.cut.2.2.1
  have hlt := hs.cut.2.2.2
  have hfL : f ∉ L := fun h => by
    have : f ∈ ({f, g} : Finset (Fin n)) := mem_insert_self _ _
    rw [hH] at this; exact (mem_compl.mp this) h
  have hgL : g ∉ L := fun h => by
    have : g ∈ ({f, g} : Finset (Fin n)) := mem_insert_of_mem (mem_singleton_self g)
    rw [hH] at this; exact (mem_compl.mp this) h
  have hL' : ∀ y, y ∈ L ↔ y ∈ P ∨ y ∈ Q := fun y => by rw [← hs.union, mem_union]
  have hPL : ∀ y ∈ P, y ∈ L := fun y hy => (hL' y).2 (Or.inl hy)
  have hQL : ∀ y ∈ Q, y ∈ L := fun y hy => (hL' y).2 (Or.inr hy)
  have hfP : f ∉ P := fun h => hfL (hPL f h)
  have hfQ : f ∉ Q := fun h => hfL (hQL f h)
  have hgP : g ∉ P := fun h => hgL (hPL g h)
  have hgQ : g ∉ Q := fun h => hgL (hQL g h)
  have hnn : ∀ i ∈ L, 0 ≤ φ i := fun i _ => nonneg_of_core hs.zero hs.lmin.1 i
  obtain ⟨i0, hi0⟩ := hs.cut.1
  have hpos_f : 0 < φ f := (hnn i0 hi0).trans_lt (hlt i0 hi0 f (mem_insert_self _ _))
  have hpos_g : 0 < φ g :=
    (hnn i0 hi0).trans_lt (hlt i0 hi0 g (mem_insert_of_mem (mem_singleton_self g)))
  refine ⟨hfL, hgL, hH, fun i hi => ⟨hnn i hi, hlt i hi f (mem_insert_self _ _),
    hlt i hi g (mem_insert_of_mem (mem_singleton_self g))⟩, hpos_f, hpos_g, ?_, ?_, ?_,
    hfP, hfQ, hgP, hgQ, ?_⟩
  · intro h
    have h0 := hs.zero f
    unfold Tight xs at h
    rw [sum_singleton, h0] at h
    linarith
  · intro h
    have h0 := hs.zero g
    unfold Tight xs at h
    rw [sum_singleton, h0] at h
    linarith
  · exact fun h => hs.slack.ne' h
  · ext x
    have hx := Finset.ext_iff.mp hH x
    have hd := Finset.disjoint_left.mp hs.disj
    have hne : f ≠ g := hs.fg
    simp only [mem_insert, mem_compl] at hx ⊢
    by_cases hxP : x ∈ P <;> by_cases hxQ : x ∈ Q <;> by_cases hxf : x = f <;>
      by_cases hxg : x = g <;> simp_all

end ExactGames.Skel
