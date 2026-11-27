import ExactGamesLeximin.ExactGames.Skel.Defs
import ExactGamesLeximin.ExactGames.Skel.L41_improve_ii
import ExactGamesLeximin.ExactGames.Skel.L47_g1_q2_f
import ExactGamesLeximin.ExactGames.Skel.L48_g1_q2_g
import ExactGamesLeximin.ExactGames.Skel.L49_g1_q2_fg
import ExactGamesLeximin.ExactGames.Skel.L36_split_basic

/-!
# Lemma L50: `g1_q2`

Group: sec7. Uses: `improve_ii` (L41_improve_ii), `g1_q2_f` (L47_g1_q2_f), `g1_q2_g` (L48_g1_q2_g), `g1_q2_fg` (L49_g1_q2_fg), `split_basic` (L36_split_basic).
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- Proof of Proposition 7.4, case `q = 2` (l. 1128–1151): `Lemma 7.3(ii)` with `A = {a, b}` and the four possibilities for `T' ∩ H`.

**Proof hint.** `improve_ii hs (A := {a, b})` (`A ⊆ L = P ∪ Q`): `P ∩ A = {a}`, `Q ∩ A = {b}` (`a ≠ b`, `a ≠ c`: `P`, `Q` disjoint), so `|T ∩ {a, b}| < [f ∈ T] + [g ∈ T]`. Case on `f ∈ T`, `g ∈ T`: neither is impossible; `{f}` only: `a, b ∉ T`, `g1_q2_f`; `{g}` only: `g1_q2_g`; both: not both `a, b ∈ T`, `g1_q2_fg`. -/
theorem g1_q2 {n : ℕ} {v : Finset (Fin n) → ℝ} {φ : Fin n → ℝ} {L P Q : Finset (Fin n)} {f g : Fin n}
    (hs : SplitHyp v φ L P Q f g) {a b c : Fin n} (hP : P = {a}) (hQ : Q = {b, c}) (hbc : b ≠ c)
    {d : Fin n → ℝ} (hd : InDL v φ P Q f g d) (hda : 0 < d a) (hdb : 0 < d b) (hdc : d c < 0) :
    False := by
  have haP : a ∈ P := by rw [hP]; simp
  have hbQ : b ∈ Q := by rw [hQ]; simp
  have hcQ : c ∈ Q := by rw [hQ]; simp
  have hac : a ≠ c := fun h => Finset.disjoint_left.mp hs.disj haP (by rw [h]; exact hcQ)
  have hab_ne : a ≠ b := fun h => Finset.disjoint_left.mp hs.disj haP (by rw [h]; exact hbQ)
  have hA : ({a, b} : Finset (Fin n)) ⊆ L := by
    intro x hx
    rw [← hs.union]
    rcases Finset.mem_insert.mp hx with h | h
    · exact Finset.mem_union_left Q (by rw [h, hP]; simp)
    · exact Finset.mem_union_right P (by rw [Finset.mem_singleton.mp h, hQ]; simp)
  obtain ⟨T, hTu, hT, hlt⟩ := improve_ii hs hA ⟨a, by simp⟩
  have hPab : P ∩ {a, b} = {a} := by
    rw [hP]
    ext x
    simp only [Finset.mem_inter, Finset.mem_singleton, Finset.mem_insert]
    constructor
    · rintro ⟨h1, -⟩; exact h1
    · intro h; exact ⟨h, Or.inl h⟩
  have hQab : Q ∩ {a, b} = {b} := by
    rw [hQ]
    ext x
    simp only [Finset.mem_inter, Finset.mem_singleton, Finset.mem_insert]
    constructor
    · rintro ⟨h1, h2⟩
      rcases h1 with h1 | h1
      · exact h1
      · rcases h2 with h2 | h2
        · exact (hac (h2.symm.trans h1)).elim
        · exact h2
    · intro h
      exact ⟨Or.inl h, Or.inr h⟩
  rw [hPab, hQab, Finset.card_singleton, Finset.card_singleton] at hlt
  have hmemA : a ∈ T → (T ∩ {a, b}).card ≥ 1 := fun h =>
    Finset.card_pos.mpr ⟨a, Finset.mem_inter.mpr ⟨h, by simp⟩⟩
  have hmemB : b ∈ T → (T ∩ {a, b}).card ≥ 1 := fun h =>
    Finset.card_pos.mpr ⟨b, Finset.mem_inter.mpr ⟨h, by simp⟩⟩
  by_cases hfT : f ∈ T <;> by_cases hgT : g ∈ T
  · have hab : a ∉ T ∨ b ∉ T := by
      by_contra hcon
      push_neg at hcon
      have hsub : ({a, b} : Finset (Fin n)) ⊆ T ∩ {a, b} := by
        intro x hx
        refine Finset.mem_inter.mpr ⟨?_, hx⟩
        rcases Finset.mem_insert.mp hx with h | h
        · rw [h]; exact hcon.1
        · rw [Finset.mem_singleton.mp h]; exact hcon.2
      have := Finset.card_le_card hsub
      rw [Finset.card_pair hab_ne] at this
      rw [if_pos hfT, if_pos hgT] at hlt
      omega
    exact g1_q2_fg hs hP hQ hbc hd hdb hTu hT hfT hgT hab
  · rw [if_pos hfT, if_neg hgT] at hlt
    have ha : a ∉ T := fun h => by have := hmemA h; omega
    have hb : b ∉ T := fun h => by have := hmemB h; omega
    exact g1_q2_f hs hP hQ hd hda hdc hTu hT hfT hgT ha hb
  · rw [if_neg hfT, if_pos hgT] at hlt
    have ha : a ∉ T := fun h => by have := hmemA h; omega
    have hb : b ∉ T := fun h => by have := hmemB h; omega
    exact g1_q2_g hs hP hQ hbc hd hdb hTu hT hgT hfT ha hb
  · rw [if_neg hfT, if_neg hgT] at hlt
    omega

end ExactGames.Skel
