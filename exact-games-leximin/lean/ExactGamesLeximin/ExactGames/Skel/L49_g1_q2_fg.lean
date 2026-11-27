import ExactGamesLeximin.ExactGames.Skel.Defs
import ExactGamesLeximin.ExactGames.Skel.L36_split_basic
import ExactGamesLeximin.ExactGames.Skel.L44_improve_iv
import ExactGamesLeximin.ExactGames.Skel.L35_crossing_budget_ne

/-!
# Lemma L49: `g1_q2_fg`

Group: sec7. Uses: `split_basic` (L36_split_basic), `improve_iv` (L44_improve_iv), `crossing_budget_ne` (L35_crossing_budget_ne).
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- Proof of Proposition 7.4, case `q = 2`, `T' ⊇ H` (l. 1142–1149).

**Proof hint.** If `a ∉ T`: `improve_iv` gives `|Q ∖ T| ≥ 2`, so `b, c ∉ T` and `T = {f, g}`, not tight. If `a ∈ T`, `b ∉ T`: `nuPair … T d = d a + [c ∈ T] d c - d a - (d b + d c)`; if `c ∈ T` this is `-d b < 0`. If `c ∉ T` then `T = {a, f, g}`; `crossing_budget_ne` with `T` and `insert g Q` (`T ∩ insert g Q = {g}`, union `= univ`) gives `slack v φ {g} = φ g ≤ xs φ ∅ = 0`, contradicting `φ g > 0`. -/
theorem g1_q2_fg {n : ℕ} {v : Finset (Fin n) → ℝ} {φ : Fin n → ℝ} {L P Q : Finset (Fin n)} {f g : Fin n}
    (hs : SplitHyp v φ L P Q f g) {a b c : Fin n} (hP : P = {a}) (hQ : Q = {b, c}) (hbc : b ≠ c)
    {d : Fin n → ℝ} (hd : InDL v φ P Q f g d) (hdb : 0 < d b)
    {T : Finset (Fin n)} (hTu : T ≠ univ) (hT : Tight v φ T) (hf : f ∈ T) (hg : g ∈ T)
    (hab : a ∉ T ∨ b ∉ T) : False := by
  obtain ⟨-, -, hH, -, -, hpg, -, -, h9, -, -, -, -, -⟩ := split_basic hs
  have haP : a ∈ P := by rw [hP]; simp
  have haQ : a ∉ Q := fun h => Finset.disjoint_left.mp hs.disj haP h
  have hcQ : c ∈ Q := by rw [hQ]; simp
  have hac : a ≠ c := fun h => Finset.disjoint_left.mp hs.disj haP (by rw [h]; exact hcQ)
  have hPQ3 : ∀ x, x ∈ P ∪ Q → x = a ∨ x = b ∨ x = c := by
    intro x hx
    rw [hP, hQ] at hx
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] at hx
    exact hx
  have hU : ∀ x, x ∈ P ∪ Q ∨ x ∈ ({f, g} : Finset (Fin n)) := by
    intro x
    by_cases hxL : x ∈ L
    · left; rw [hs.union]; exact hxL
    · right; exact (Finset.ext_iff.mp hH x).2 (Finset.mem_compl.mpr hxL)
  have hnp := hd T hTu hT
  unfold nuPair at hnp
  by_cases haT : a ∈ T
  · have hbT : b ∉ T := hab.resolve_left (fun h => h haT)
    by_cases hcT : c ∈ T
    · -- a, c in T, b not: nuPair = -d b < 0
      have hI : T ∩ (P ∪ Q) = {a, c} := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hx, hxPQ⟩
          rcases hPQ3 x hxPQ with h | h | h
          · exact Or.inl h
          · exact (hbT (by rw [h] at hx; exact hx)).elim
          · exact Or.inr h
        · rintro (h | h)
          · exact ⟨by rw [h]; exact haT, by rw [h]; exact Finset.mem_union_left Q (by rw [hP]; simp)⟩
          · exact ⟨by rw [h]; exact hcT, by rw [h]; exact Finset.mem_union_right P hcQ⟩
      have hPd : ∑ i ∈ P, d i = d a := by rw [hP, Finset.sum_singleton]
      have hQd : ∑ i ∈ Q, d i = d b + d c := by rw [hQ, Finset.sum_pair hbc]
      rw [if_pos hf, if_pos hg, hPd, hQd, hI, Finset.sum_pair hac] at hnp
      linarith
    · -- a in T, b, c not in T: tight crossing contradicts phi g > 0
      have hTU : T ∪ insert g Q = univ := by
        rw [Finset.eq_univ_iff_forall]
        intro x
        rcases hU x with h | h
        · rcases hPQ3 x h with h' | h' | h'
          · rw [h']; exact Finset.mem_union_left _ haT
          · rw [h']; exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (by rw [hQ]; simp))
          · rw [h']; exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (by rw [hQ]; simp))
        · rcases Finset.mem_insert.mp h with h' | h'
          · rw [h']; exact Finset.mem_union_left _ hf
          · rw [Finset.mem_singleton.mp h']
            exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
      have hI2 : T ∩ insert g Q = {g} := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hx, h | h⟩
          · exact h
          · rw [hQ] at h
            simp only [Finset.mem_insert, Finset.mem_singleton] at h
            rcases h with h | h
            · exact (hbT (by rw [← h]; exact hx)).elim
            · exact (hcT (by rw [← h]; exact hx)).elim
        · intro h
          exact ⟨by rw [h]; exact hg, Or.inl h⟩
      have hcb := crossing_budget_ne hs.exact hs.zero hs.lmin.1 hT hs.tight2
        ⟨g, Finset.mem_inter.mpr ⟨hg, Finset.mem_insert_self g Q⟩⟩
      rw [hI2, hTU, Finset.compl_univ] at hcb
      unfold slack xs at hcb
      rw [Finset.sum_singleton, Finset.sum_empty, hs.zero g, sub_zero] at hcb
      linarith
  · -- a not in T: improve_iv forces b, c out of T, so T = {f, g}, not tight
    exfalso
    have h2 := improve_iv hs hT hf hg (by rw [hP]; exact Finset.disjoint_singleton_right.mpr haT)
    have hbT' : b ∉ T := by
      intro hbT
      have hsub : Q \ T ⊆ {c} := by
        intro x hx
        rw [Finset.mem_sdiff] at hx
        rcases hPQ3 x (Finset.mem_union_right P hx.1) with h | h | h
        · exact (haQ (by rw [← h]; exact hx.1)).elim
        · exact (hx.2 (by rw [h]; exact hbT)).elim
        · exact Finset.mem_singleton.mpr h
      have := Finset.card_le_card hsub
      rw [Finset.card_singleton] at this
      omega
    have hcT' : c ∉ T := by
      intro hcT
      have hsub : Q \ T ⊆ {b} := by
        intro x hx
        rw [Finset.mem_sdiff] at hx
        rcases hPQ3 x (Finset.mem_union_right P hx.1) with h | h | h
        · exact (haQ (by rw [← h]; exact hx.1)).elim
        · exact Finset.mem_singleton.mpr h
        · exact (hx.2 (by rw [h]; exact hcT)).elim
      have := Finset.card_le_card hsub
      rw [Finset.card_singleton] at this
      omega
    have hTfg : T = {f, g} := by
      ext x
      constructor
      · intro hx
        rcases hU x with h | h
        · rcases hPQ3 x h with h' | h' | h'
          · exact (haT (by rw [← h']; exact hx)).elim
          · exact (hbT' (by rw [← h']; exact hx)).elim
          · exact (hcT' (by rw [← h']; exact hx)).elim
        · exact h
      · intro hx
        rcases Finset.mem_insert.mp hx with h | h
        · rw [h]; exact hf
        · rw [Finset.mem_singleton.mp h]; exact hg
    exact h9 (by rw [← hTfg]; exact hT)

end ExactGames.Skel
