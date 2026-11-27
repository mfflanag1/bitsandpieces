import ExactGamesLeximin.ExactGames.Skel.Defs
import ExactGamesLeximin.ExactGames.Skel.L38_split_pq1
import ExactGamesLeximin.ExactGames.Skel.L45_g1_step1
import ExactGamesLeximin.ExactGames.Skel.L46_g1_step2
import ExactGamesLeximin.ExactGames.Skel.L40_improve_i
import ExactGamesLeximin.ExactGames.Skel.L43_improve_iii
import ExactGamesLeximin.ExactGames.Skel.L50_g1_q2
import ExactGamesLeximin.ExactGames.Skel.L36_split_basic

/-!
# Lemma L51: `prop_g1`

Group: sec7. Uses: `split_pq1` (L38_split_pq1), `g1_step1` (L45_g1_step1), `g1_step2` (L46_g1_step2), `improve_i` (L40_improve_i), `improve_iii` (L43_improve_iii), `g1_q2` (L50_g1_q2), `split_basic` (L36_split_basic).
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- **Proposition 7.4** (l. 1104–1152): if `p = 1` then `q ≥ 3`.

**Proof hint.** `P = {a}` (`Finset.card_eq_one`); by contradiction `Q.card ≤ 2`, and `Q.card ≥ 1` (`split_pq1`). `g1_step1` gives `R`; `improve_iii` gives `d` with `d a = φ f > 0` (`split_basic`); `g1_step2` gives `b ∈ R ⊆ Q`, `d b > 0`. `Q.card = 1`: `Q = {b}`, `d ≥ 0` on `L = {a, b}`, `improve_i` gives `d a = 0`: false. `Q.card = 2`: `Q = {b, c}` (`Finset.card_eq_two`, reorder so that `b` is the positive one); if `d c ≥ 0`, `improve_i` again; else `g1_q2`. -/
theorem prop_g1 {n : ℕ} {v : Finset (Fin n) → ℝ} {φ : Fin n → ℝ} {L P Q : Finset (Fin n)} {f g : Fin n}
    (hs : SplitHyp v φ L P Q f g) (hp : P.card = 1) : 3 ≤ Q.card := by
  obtain ⟨a, hP⟩ := Finset.card_eq_one.mp hp
  obtain ⟨-, -, -, -, hpf, -, -, -, -, -, -, -, -, -⟩ := split_basic hs
  by_contra hq
  push_neg at hq
  have hq1 : 1 ≤ Q.card := (split_pq1 hs).2
  obtain ⟨R, hRQ, hRne, hT⟩ := g1_step1 hs hP (by omega)
  obtain ⟨d, hd, hdP⟩ := improve_iii hs
  have haP : a ∈ P := by rw [hP]; simp
  have haL : a ∈ L := by rw [← hs.union]; exact Finset.mem_union_left Q haP
  have hda : 0 < d a := by
    have hsa : ∑ i ∈ P, d i = d a := by rw [hP, Finset.sum_singleton]
    rw [hsa] at hdP
    rw [hdP]
    exact hpf
  obtain ⟨b, hbR, hdb⟩ := g1_step2 hs hP hd hda hRQ hT
  have hbQ : b ∈ Q := hRQ hbR
  have hcases : Q.card = 1 ∨ Q.card = 2 := by omega
  rcases hcases with h1 | h2
  · obtain ⟨k, hk⟩ := Finset.card_eq_one.mp h1
    have hQb : Q = {b} := by
      have hbk : b ∈ ({k} : Finset (Fin n)) := by rw [← hk]; exact hbQ
      rw [hk, Finset.mem_singleton.mp hbk]
    have hnn : ∀ i ∈ L, 0 ≤ d i := by
      intro i hi
      rw [← hs.union] at hi
      rcases Finset.mem_union.mp hi with h | h
      · rw [hP] at h; rw [Finset.mem_singleton.mp h]; exact hda.le
      · rw [hQb] at h; rw [Finset.mem_singleton.mp h]; exact hdb.le
    have := improve_i hs hd hnn a haL
    linarith
  · obtain ⟨x, y, hxy, hQxy⟩ := Finset.card_eq_two.mp h2
    have hbxy : b ∈ ({x, y} : Finset (Fin n)) := by rw [← hQxy]; exact hbQ
    have hcex : ∃ c, Q = {b, c} ∧ b ≠ c := by
      rcases Finset.mem_insert.mp hbxy with h | h
      · exact ⟨y, by rw [hQxy, h], by rw [h]; exact hxy⟩
      · have hbY : b = y := Finset.mem_singleton.mp h
        exact ⟨x, by rw [hQxy, Finset.pair_comm, hbY], by rw [hbY]; exact hxy.symm⟩
    obtain ⟨c, hQc, hbc⟩ := hcex
    by_cases hdc : d c < 0
    · exact g1_q2 hs hP hQc hbc hd hda hdb hdc
    · push_neg at hdc
      have hnn : ∀ i ∈ L, 0 ≤ d i := by
        intro i hi
        rw [← hs.union] at hi
        rcases Finset.mem_union.mp hi with h | h
        · rw [hP] at h; rw [Finset.mem_singleton.mp h]; exact hda.le
        · rw [hQc] at h
          simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with h | h
          · rw [h]; exact hdb.le
          · rw [h]; exact hdc
      have := improve_i hs hd hnn a haL
      linarith

end ExactGames.Skel
