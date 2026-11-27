import ExactGamesLeximin.ExactGames.Skel.Defs
import ExactGamesLeximin.ExactGames.Skel.L35_crossing_budget_ne
import ExactGamesLeximin.ExactGames.Skel.L36_split_basic

/-!
# Lemma L44: `improve_iv`

Group: sec7. Uses: `crossing_budget_ne` (L35_crossing_budget_ne), `split_basic` (L36_split_basic).
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- **Lemma 7.3 (iv)** (l. 1085–1086, 1096–1100): a `φ`-tight `T ⊇ H` with `T ∩ P = ∅` leaves at least two players of `Q` outside.

**Proof hint.** `crossing_budget_ne` with `S₁ = insert f P`, `S₂ = T`: `S₁ ∩ T = {f}` and `(S₁ ∪ T)ᶜ = Q \ T` (`ext`; `univ = P ∪ Q ∪ {f, g}`). `slack v φ {f} = φ f` (zero-normalized), so `φ f ≤ xs φ (Q \ T)`. If `(Q \ T).card ≤ 1`, the set is `∅` (`0 < φ f`) or `{k}` with `φ k < φ f` (`split_basic`): contradiction. -/
theorem improve_iv {n : ℕ} {v : Finset (Fin n) → ℝ} {φ : Fin n → ℝ} {L P Q : Finset (Fin n)} {f g : Fin n}
    (hs : SplitHyp v φ L P Q f g) {T : Finset (Fin n)} (hT : Tight v φ T) (hf : f ∈ T)
    (hg : g ∈ T) (hP : Disjoint T P) : 2 ≤ (Q \ T).card := by
  obtain ⟨hfL, hgL, hH, hall, hpf, -, -, -, -, hfP, hfQ, hgP, hgQ, -⟩ := split_basic hs
  have hfg : f ≠ g := hs.fg
  by_contra hlt2
  push_neg at hlt2
  have hI : insert f P ∩ T = {f} := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact h1
      · exact absurd h1 (Finset.disjoint_left.mp hP h2)
    · rintro rfl
      exact ⟨Or.inl rfl, hf⟩
  have hC : (insert f P ∪ T)ᶜ = Q \ T := by
    ext x
    have hx := Finset.ext_iff.mp hH x
    have hL' : x ∈ L ↔ x ∈ P ∨ x ∈ Q := by rw [← hs.union, Finset.mem_union]
    have hdPQ := Finset.disjoint_left.mp hs.disj
    have hdTP := Finset.disjoint_left.mp hP
    simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff,
      Finset.mem_singleton, not_or] at hx hL' ⊢
    by_cases hxP : x ∈ P <;> by_cases hxQ : x ∈ Q <;> by_cases hxT : x ∈ T <;>
      by_cases hxf : x = f <;> by_cases hxg : x = g <;> simp_all
  have hsl := crossing_budget_ne hs.exact hs.zero hs.lmin.1 hs.tight1 hT
    ⟨f, Finset.mem_inter.mpr ⟨Finset.mem_insert_self f P, hf⟩⟩
  rw [hI, hC] at hsl
  unfold slack xs at hsl
  rw [Finset.sum_singleton, hs.zero f, sub_zero] at hsl
  rcases (Q \ T).eq_empty_or_nonempty with he | hne'
  · rw [he, Finset.sum_empty] at hsl
    linarith
  · have hpos := Finset.card_pos.mpr hne'
    obtain ⟨k, hk⟩ := Finset.card_eq_one.mp (by omega : (Q \ T).card = 1)
    rw [hk, Finset.sum_singleton] at hsl
    have hkQ : k ∈ Q := (Finset.mem_sdiff.mp (hk ▸ Finset.mem_singleton_self k)).1
    have hkL : k ∈ L := by rw [← hs.union]; exact Finset.mem_union_right P hkQ
    have := (hall k hkL).2.1
    linarith

end ExactGames.Skel
