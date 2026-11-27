import ExactGamesLeximin.ExactGames.Skel.Defs
import ExactGamesLeximin.ExactGames.Skel.L36_split_basic

/-!
# Lemma L48: `g1_q2_g`

Group: sec7. Uses: `split_basic` (L36_split_basic).
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- Proof of Proposition 7.4, case `q = 2`, `T' ∩ H = {g}` (l. 1139–1141): `T' = {c, g}` and `⟨ν^{T'}, d⟩ = -d_b < 0`.

**Proof hint.** If `c ∉ T`: `T ⊆ {g}` (`univ = {a, b, c, f, g}` by `split_basic`), so `T = {g}`, not tight. If `c ∈ T`: `nuPair … T d = d c - (d b + d c) = -d b < 0` (`Finset.sum_pair hbc`), contradicting `hd`. -/
theorem g1_q2_g {n : ℕ} {v : Finset (Fin n) → ℝ} {φ : Fin n → ℝ} {L P Q : Finset (Fin n)} {f g : Fin n}
    (hs : SplitHyp v φ L P Q f g) {a b c : Fin n} (hP : P = {a}) (hQ : Q = {b, c}) (hbc : b ≠ c)
    {d : Fin n → ℝ} (hd : InDL v φ P Q f g d) (hdb : 0 < d b)
    {T : Finset (Fin n)} (hTu : T ≠ univ) (hT : Tight v φ T) (hg : g ∈ T) (hf : f ∉ T)
    (ha : a ∉ T) (hb : b ∉ T) : False := by
  obtain ⟨-, -, hH, -, -, -, -, h8, -, -, -, -, -, -⟩ := split_basic hs
  have hQd : ∑ i ∈ Q, d i = d b + d c := by rw [hQ, Finset.sum_pair hbc]
  have hnp := hd T hTu hT
  unfold nuPair at hnp
  rw [if_neg hf, if_pos hg, hQd, sub_zero] at hnp
  by_cases hcT : c ∈ T
  · have hI : T ∩ (P ∪ Q) = {c} := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_singleton, Finset.mem_insert, hP, hQ]
      constructor
      · rintro ⟨hx, h | h | h⟩
        · exact (ha (by rw [← h]; exact hx)).elim
        · exact (hb (by rw [← h]; exact hx)).elim
        · exact h
      · intro h
        rw [h]
        exact ⟨hcT, Or.inr (Or.inr rfl)⟩
    rw [hI, Finset.sum_singleton] at hnp
    linarith
  · have hTg : T = {g} := by
      ext x
      constructor
      · intro hx
        rw [Finset.mem_singleton]
        by_cases hxL : x ∈ L
        · have hxPQ : x ∈ P ∪ Q := by rw [hs.union]; exact hxL
          rw [hP, hQ] at hxPQ
          simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] at hxPQ
          rcases hxPQ with h | h | h
          · exact (ha (by rw [← h]; exact hx)).elim
          · exact (hb (by rw [← h]; exact hx)).elim
          · exact (hcT (by rw [← h]; exact hx)).elim
        · have hxfg : x ∈ ({f, g} : Finset (Fin n)) :=
            (Finset.ext_iff.mp hH x).2 (Finset.mem_compl.mpr hxL)
          rcases Finset.mem_insert.mp hxfg with h | h
          · exact (hf (by rw [← h]; exact hx)).elim
          · exact Finset.mem_singleton.mp h
      · intro hx
        rw [Finset.mem_singleton.mp hx]
        exact hg
    exact h8 (by rw [← hTg]; exact hT)

end ExactGames.Skel
