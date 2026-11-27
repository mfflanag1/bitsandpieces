import ExactGamesLeximin.ExactGames.Skel.Defs
import ExactGamesLeximin.ExactGames.Skel.L36_split_basic

/-!
# Lemma L47: `g1_q2_f`

Group: sec7. Uses: `split_basic` (L36_split_basic).
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- Proof of Proposition 7.4, case `q = 2`, `T' ∩ H = {f}` (l. 1135–1138): `⟨ν^{T'}, d⟩ = [c ∈ T'] d_c - d_a < 0`.

**Proof hint.** `T ∩ (P ∪ Q) ⊆ {c}` (`a, b ∉ T`, `hP`, `hQ`), `f ∈ T`, `g ∉ T`, so `nuPair … T d = (if c ∈ T then d c else 0) - d a` (`Finset.sum_singleton`). Both cases are `< 0`, contradicting `hd T hTu hT`. -/
theorem g1_q2_f {n : ℕ} {v : Finset (Fin n) → ℝ} {φ : Fin n → ℝ} {L P Q : Finset (Fin n)} {f g : Fin n}
    (hs : SplitHyp v φ L P Q f g) {a b c : Fin n} (hP : P = {a}) (hQ : Q = {b, c})
    {d : Fin n → ℝ} (hd : InDL v φ P Q f g d) (hda : 0 < d a) (hdc : d c < 0)
    {T : Finset (Fin n)} (hTu : T ≠ univ) (hT : Tight v φ T) (hf : f ∈ T) (hg : g ∉ T)
    (ha : a ∉ T) (hb : b ∉ T) : False := by
  have hnp := hd T hTu hT
  unfold nuPair at hnp
  have hPd : ∑ i ∈ P, d i = d a := by rw [hP, Finset.sum_singleton]
  rw [if_pos hf, if_neg hg, hPd, sub_zero] at hnp
  have hS : ∑ i ∈ T ∩ (P ∪ Q), d i ≤ 0 := by
    apply Finset.sum_nonpos
    intro i hi
    obtain ⟨hiT, hiPQ⟩ := Finset.mem_inter.mp hi
    rw [hP, hQ] at hiPQ
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] at hiPQ
    rcases hiPQ with h | h | h
    · rw [h] at hiT; exact absurd hiT ha
    · rw [h] at hiT; exact absurd hiT hb
    · rw [h]; exact le_of_lt hdc
  linarith

end ExactGames.Skel
