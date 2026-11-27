import ExactGamesLeximin.ExactGames.Skel.Defs
import ExactGamesLeximin.ExactGames.Skel.L87_F3_core
import ExactGamesLeximin.ExactGames.Skel.L01_envOf_spec
import ExactGamesLeximin.ExactGames.Skel.L04_envOf_bounds
import ExactGamesLeximin.ExactGames.Skel.L05_cf_facts

/-!
# Lemma L96: `F3_links_m3`

Group: fam3. Uses: `F3_core` (L87_F3_core), `envOf_spec` (L01_envOf_spec), `envOf_bounds` (L04_envOf_bounds), `cf_facts` (L05_cf_facts).
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- Proposition 6.3, Indecomposability for `Q = ∅` (`m = 3`, l. 991–994; `r_h = h + 2`): `v({p₁, r_h}) = 2`, `v({p₃, r_h}) = 3`, `v({r_i, r_h}) ≥ 3`, and `v({p₁, p₃, r_h}) = 4 < 5 = v({p₁, p₂, p₃, r_h})`.

**Proof hint.** Pairs: per-row entries (`simp [F3.gen, F3.a, …]`, `split_ifs`, `omega`). Last part: upper bound `4` at `.inl 1` (`𝖻`), lower bound `5` for every row via `envOf_bounds` and `cf_facts` (`𝖺: 5`, `𝖻: 6`, `𝖼: 3h+4`, `φ: 7`; `Q = ∅` so no `q^j`). -/
theorem F3_links_m3 (h : ℕ) (hh : 2 ≤ h) :
    (∀ j, 0 < F3.gen 3 h j 0 + F3.gen 3 h j (h + 2)) ∧
    (∀ j, 0 < F3.gen 3 h j 2 + F3.gen 3 h j (h + 2)) ∧
    (∀ i, 3 ≤ i → i < h + 2 → ∀ j, 0 < F3.gen 3 h j i + F3.gen 3 h j (h + 2)) ∧
    F3.game 3 h (cf (3 + h) {0, 2, h + 2}) < F3.game 3 h (cf (3 + h) {1, 0, 2, h + 2}) := by
  -- with m = 3 the block Q is empty, so every player-generator is `φ`
  have hgenInr : ∀ j t, F3.gen 3 h (Sum.inr j) t = F3.phi 3 h t := by
    intro j t
    have : j.val ∉ F3.Q 3 := by simp [F3.Q]
    simp only [F3.gen, if_neg this]
  have hgenInr' : ∀ j, F3.gen 3 h (Sum.inr j) = F3.phi 3 h := fun j => funext (hgenInr j)
  -- values of the four block generators at the points we use
  have ha_nn : ∀ t, 0 ≤ F3.a 3 h t := by
    intro t; unfold F3.a F3.Q; simp only [Finset.mem_Ico]
    split_ifs <;> first | (positivity) | norm_num
  have hb_nn : ∀ t, 0 ≤ F3.b 3 h t := by
    intro t; unfold F3.b F3.Q; simp only [Finset.mem_Ico]
    split_ifs <;> first | (positivity) | norm_num
  have hc_nn : ∀ t, 0 ≤ F3.c 3 h t := by
    intro t; unfold F3.c F3.Q; simp only [Finset.mem_Ico]
    split_ifs <;> first | (positivity) | norm_num
  have hphi_nn : ∀ t, 0 ≤ F3.phi 3 h t := by
    intro t; unfold F3.phi F3.Q F3.H; simp only [Finset.mem_Ico]
    split_ifs <;> first | (positivity) | norm_num
  have ha0 : F3.a 3 h 0 = 2 := by
    unfold F3.a F3.Q; simp only [Finset.mem_Ico]
    split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega
  have ha2 : F3.a 3 h 2 = 3 := by
    unfold F3.a F3.Q; simp only [Finset.mem_Ico]
    split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega
  have ha1 : F3.a 3 h 1 = 0 := by
    unfold F3.a F3.Q; simp only [Finset.mem_Ico]
    split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega
  have hah : F3.a 3 h (h + 2) = 0 := by
    unfold F3.a F3.Q; simp only [Finset.mem_Ico]
    split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega
  have hapos : ∀ i, 3 ≤ i → i < h + 2 → 0 < F3.a 3 h i := by
    intro i hi1 hi2
    unfold F3.a F3.Q; simp only [Finset.mem_Ico]
    split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega
  have hb0 : F3.b 3 h 0 = 0 := by
    unfold F3.b F3.Q; simp only [Finset.mem_Ico]
    split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega
  have hb1 : F3.b 3 h 1 = 2 := by
    unfold F3.b F3.Q; simp only [Finset.mem_Ico]
    split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega
  have hb2 : F3.b 3 h 2 = 1 := by
    unfold F3.b F3.Q; simp only [Finset.mem_Ico]
    split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega
  have hbh : F3.b 3 h (h + 2) = 3 := by
    unfold F3.b F3.Q; simp only [Finset.mem_Ico]
    split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega
  have hc0 : F3.c 3 h 0 = 0 := by
    unfold F3.c F3.Q; simp only [Finset.mem_Ico]
    split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega
  have hc1 : F3.c 3 h 1 = 0 := by
    unfold F3.c F3.Q; simp only [Finset.mem_Ico]
    split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega
  have hc2 : F3.c 3 h 2 = 0 := by
    unfold F3.c F3.Q; simp only [Finset.mem_Ico]
    split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega
  have hch : F3.c 3 h (h + 2) = 3 * (h : ℝ) + 4 := by
    unfold F3.c F3.Q; simp only [Finset.mem_Ico]
    split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega
  have hp0 : F3.phi 3 h 0 = 1 := by
    unfold F3.phi F3.Q F3.H; simp only [Finset.mem_Ico]
    split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega
  have hp1 : F3.phi 3 h 1 = 1 := by
    unfold F3.phi F3.Q F3.H; simp only [Finset.mem_Ico]
    split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega
  have hp2 : F3.phi 3 h 2 = 2 := by
    unfold F3.phi F3.Q F3.H; simp only [Finset.mem_Ico]
    split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega
  have hph : F3.phi 3 h (h + 2) = 3 := by
    unfold F3.phi F3.Q F3.H; simp only [Finset.mem_Ico]
    split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega
  have hpH : ∀ i, 3 ≤ i → i < h + 2 → F3.phi 3 h i = 3 := by
    intro i hi1 hi2
    unfold F3.phi F3.Q F3.H; simp only [Finset.mem_Ico]
    split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega
  -- all generators at the block points
  have hgen_sum : ∀ (g : ℕ → ℝ) (K : Finset ℕ), (∀ k ∈ K, k < 3 + h) →
      ∑ i ∈ cf (3 + h) K, g i.val = ∑ k ∈ K, g k :=
    fun g K hK => (cf_facts (n := 3 + h) K hK).1 g
  have hh' : (2 : ℝ) ≤ h := by exact_mod_cast hh
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j
    rcases j with a | j
    · fin_cases a
      · show 0 < F3.a 3 h 0 + F3.a 3 h (h + 2)
        rw [ha0, hah]; norm_num
      · show 0 < F3.b 3 h 0 + F3.b 3 h (h + 2)
        rw [hb0, hbh]; norm_num
      · show 0 < F3.c 3 h 0 + F3.c 3 h (h + 2)
        rw [hc0, hch]; positivity
      · show 0 < F3.phi 3 h 0 + F3.phi 3 h (h + 2)
        rw [hp0, hph]; norm_num
    · rw [hgenInr, hgenInr, hp0, hph]; norm_num
  · intro j
    rcases j with a | j
    · fin_cases a
      · show 0 < F3.a 3 h 2 + F3.a 3 h (h + 2)
        rw [ha2, hah]; norm_num
      · show 0 < F3.b 3 h 2 + F3.b 3 h (h + 2)
        rw [hb2, hbh]; norm_num
      · show 0 < F3.c 3 h 2 + F3.c 3 h (h + 2)
        rw [hc2, hch]; positivity
      · show 0 < F3.phi 3 h 2 + F3.phi 3 h (h + 2)
        rw [hp2, hph]; norm_num
    · rw [hgenInr, hgenInr, hp2, hph]; norm_num
  · intro i hi1 hi2 j
    rcases j with a | j
    · fin_cases a
      · show 0 < F3.a 3 h i + F3.a 3 h (h + 2)
        rw [hah, add_zero]; exact hapos i hi1 hi2
      · show 0 < F3.b 3 h i + F3.b 3 h (h + 2)
        rw [hbh]; linarith [hb_nn i]
      · show 0 < F3.c 3 h i + F3.c 3 h (h + 2)
        rw [hch]; linarith [hc_nn i]
      · show 0 < F3.phi 3 h i + F3.phi 3 h (h + 2)
        rw [hpH i hi1 hi2, hph]; norm_num
    · rw [hgenInr, hgenInr, hpH i hi1 hi2, hph]; norm_num
  · have hS1 : F3.game 3 h (cf (3 + h) {0, 2, h + 2}) ≤ 4 := by
      have h0 := (envOf_spec (F3.G 3 h) (cf (3 + h) {0, 2, h + 2})).1 (Sum.inl 1)
      refine le_trans h0 (le_of_eq ?_)
      show ∑ i ∈ cf (3 + h) {0, 2, h + 2}, F3.b 3 h i.val = 4
      rw [hgen_sum (F3.b 3 h) {0, 2, h + 2} (by intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega)]
      rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton, hb0, hb2, hbh]
      · norm_num
      all_goals simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    have hS2 : 5 ≤ F3.game 3 h (cf (3 + h) {1, 0, 2, h + 2}) := by
      obtain ⟨j, hj⟩ := (envOf_spec (F3.G 3 h) (cf (3 + h) {1, 0, 2, h + 2})).2
      show 5 ≤ envOf (F3.G 3 h) _
      rw [hj]
      show 5 ≤ ∑ i ∈ cf (3 + h) {1, 0, 2, h + 2}, F3.gen 3 h j i.val
      rw [hgen_sum (F3.gen 3 h j) {1, 0, 2, h + 2} (by intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega)]
      rcases j with a | j
      · fin_cases a
        · show 5 ≤ ∑ k ∈ ({1, 0, 2, h + 2} : Finset ℕ), F3.a 3 h k
          rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton, ha1, ha0, ha2, hah]
          · norm_num
          all_goals simp only [Finset.mem_insert, Finset.mem_singleton]; omega
        · show 5 ≤ ∑ k ∈ ({1, 0, 2, h + 2} : Finset ℕ), F3.b 3 h k
          rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton, hb1, hb0, hb2, hbh]
          · norm_num
          all_goals simp only [Finset.mem_insert, Finset.mem_singleton]; omega
        · show 5 ≤ ∑ k ∈ ({1, 0, 2, h + 2} : Finset ℕ), F3.c 3 h k
          rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton, hc1, hc0, hc2, hch]
          · linarith
          all_goals simp only [Finset.mem_insert, Finset.mem_singleton]; omega
        · show 5 ≤ ∑ k ∈ ({1, 0, 2, h + 2} : Finset ℕ), F3.phi 3 h k
          rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton, hp1, hp0, hp2, hph]
          · norm_num
          all_goals simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      · simp only [hgenInr]
        rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton, hp1, hp0, hp2, hph]
        · norm_num
        all_goals simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    linarith

end ExactGames.Skel
