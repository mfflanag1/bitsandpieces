import ExactGamesLeximin.ExactGames.Skel.Defs
import ExactGamesLeximin.ExactGames.Skel.L36_split_basic

/-!
# Lemma L46: `g1_step2`

Group: sec7. Uses: `split_basic` (L36_split_basic).
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- Proof of Proposition 7.4, Step 2 (l. 1120–1124): for `T = R ∪ {f}`, `⟨ν^T, d⟩ ≥ 0` reads `Σ_{j∈R} d_j ≥ d_a > 0`, so `d_b > 0` for some `b ∈ R`.

**Proof hint.** `insert f R ≠ univ` (`a ∉`, as `a ∈ P` is disjoint from `Q ⊇ R` and `a ≠ f`). Compute `nuPair P Q f g (insert f R) d = ∑ i ∈ R, d i - d a` (`(insert f R) ∩ (P ∪ Q) = R`, `f ∈`, `g ∉`; `hP`). From `hd`: `∑ R d ≥ d a > 0`; `Finset.exists_pos_of_sum_pos`-style: by contradiction `Finset.sum_nonpos`. -/
theorem g1_step2 {n : ℕ} {v : Finset (Fin n) → ℝ} {φ : Fin n → ℝ} {L P Q : Finset (Fin n)} {f g : Fin n}
    (hs : SplitHyp v φ L P Q f g) {a : Fin n} (hP : P = {a}) {d : Fin n → ℝ}
    (hd : InDL v φ P Q f g d) (hda : 0 < d a) {R : Finset (Fin n)} (hR : R ⊆ Q)
    (hT : Tight v φ (insert f R)) : ∃ b ∈ R, 0 < d b := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hfP, hfQ, hgP, hgQ, -⟩ := split_basic hs
  have haP : a ∈ P := by rw [hP]; exact Finset.mem_singleton_self a
  have haQ : a ∉ Q := fun h => Finset.disjoint_left.mp hs.disj haP h
  have hafne : a ≠ f := fun h => hfP (by rw [← h]; exact haP)
  by_contra hneg
  push_neg at hneg
  have hnotuniv : insert f R ≠ univ := by
    intro h
    have hmem : a ∈ insert f R := by rw [h]; exact Finset.mem_univ a
    rcases Finset.mem_insert.mp hmem with h1 | h1
    · exact hafne h1
    · exact haQ (hR h1)
  have hgT : g ∉ insert f R := by
    intro h
    rcases Finset.mem_insert.mp h with h1 | h1
    · exact hs.fg h1.symm
    · exact hgQ (hR h1)
  have hnp := hd (insert f R) hnotuniv hT
  have hinter : insert f R ∩ (P ∪ Q) = R := by
    ext x
    constructor
    · intro h
      obtain ⟨h1, h2⟩ := Finset.mem_inter.mp h
      rcases Finset.mem_insert.mp h1 with h3 | h3
      · exfalso
        rcases Finset.mem_union.mp h2 with h4 | h4
        · exact hfP (by rw [← h3]; exact h4)
        · exact hfQ (by rw [← h3]; exact h4)
      · exact h3
    · intro h
      exact Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem h, Finset.mem_union_right P (hR h)⟩
  unfold nuPair at hnp
  rw [hinter, if_pos (Finset.mem_insert_self f R), if_neg hgT, hP, Finset.sum_singleton,
    sub_zero] at hnp
  have hsum := Finset.sum_nonpos hneg
  linarith

end ExactGames.Skel
