import ExactGamesLeximin.ExactGames.Skel.Defs

/-!
# Lemma L89: `F3_H_lb`

Group: fam3. Uses: none.
-/

namespace ExactGames.Skel

open Finset ExactGames

private lemma sumiteS (s : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] (c : ℝ) :
    ∑ k ∈ s, (if P k then c else 0) = c * (s.filter P).card := by
  rw [← Finset.sum_filter]; simp [mul_comm]

private lemma HmemI (m h k : ℕ) : k ∈ F3.H m h ↔ m ≤ k ∧ k < m + h := by
  simp [F3.H, Finset.mem_Ico]

private lemma cardHa (m h : ℕ) (hh : 2 ≤ h) :
    (((F3.H m h).filter (fun k => m < k ∧ k < m + h - 1)).card : ℝ) = (h : ℝ) - 2 := by
  have : (F3.H m h).filter (fun k => m < k ∧ k < m + h - 1) = Ioo m (m + h - 1) := by
    ext k; simp only [Finset.mem_filter, HmemI, Finset.mem_Ioo]; omega
  rw [this, Nat.card_Ioo, show m + h - 1 - m - 1 = h - 2 by omega, Nat.cast_sub hh]; norm_num

private lemma cardHb (m h : ℕ) (hh : 2 ≤ h) :
    (((F3.H m h).filter (fun k => m < k ∧ k < m + h)).card : ℝ) = (h : ℝ) - 1 := by
  have : (F3.H m h).filter (fun k => m < k ∧ k < m + h) = Ioo m (m + h) := by
    ext k; simp only [Finset.mem_filter, HmemI, Finset.mem_Ioo]; omega
  rw [this, Nat.card_Ioo, show m + h - m - 1 = h - 1 by omega, Nat.cast_sub (by omega)]; norm_num

private lemma sH_a (m h : ℕ) (hm : 3 ≤ m) (hh : 2 ≤ h) :
    ∑ k ∈ F3.H m h, F3.a m h k = 3 * (h : ℝ) - 1 := by
  have e : ∑ k ∈ F3.H m h, F3.a m h k =
      ∑ k ∈ F3.H m h, ((if k = m then (5 : ℝ) else 0) + (if m < k ∧ k < m + h - 1 then (3 : ℝ) else 0)) := by
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [HmemI] at hk
    have hQ : k ∉ F3.Q m := by simp only [F3.Q, Finset.mem_Ico]; omega
    unfold F3.a
    simp [hQ, show k ≠ 0 by omega, show k ≠ 2 by omega]
  rw [e, Finset.sum_add_distrib, Finset.sum_ite_eq', sumiteS, cardHa m h hh,
    if_pos ((HmemI m h m).2 ⟨le_refl _, by omega⟩)]
  ring

private lemma sH_b (m h : ℕ) (hm : 3 ≤ m) (hh : 2 ≤ h) :
    ∑ k ∈ F3.H m h, F3.b m h k = 3 * (h : ℝ) + 1 := by
  have e : ∑ k ∈ F3.H m h, F3.b m h k =
      ∑ k ∈ F3.H m h, ((if k = m then (4 : ℝ) else 0) + (if m < k ∧ k < m + h then (3 : ℝ) else 0)) := by
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [HmemI] at hk
    have hQ : k ∉ F3.Q m := by simp only [F3.Q, Finset.mem_Ico]; omega
    unfold F3.b
    simp [hQ, show k ≠ 1 by omega, show k ≠ 2 by omega]
  rw [e, Finset.sum_add_distrib, Finset.sum_ite_eq', sumiteS, cardHb m h hh,
    if_pos ((HmemI m h m).2 ⟨le_refl _, by omega⟩)]
  ring

private lemma sH_c (m h : ℕ) (hm : 3 ≤ m) (hh : 2 ≤ h) :
    ∑ k ∈ F3.H m h, F3.c m h k = 3 * (h : ℝ) + 4 := by
  have e : ∑ k ∈ F3.H m h, F3.c m h k =
      ∑ k ∈ F3.H m h, (if k = m + h - 1 then (3 * (h : ℝ) + 4) else 0) := by
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [HmemI] at hk
    have hQ : k ∉ F3.Q m := by simp only [F3.Q, Finset.mem_Ico]; omega
    unfold F3.c
    simp [hQ]
  rw [e, Finset.sum_ite_eq', if_pos ((HmemI m h _).2 ⟨by omega, by omega⟩)]

private lemma phiH (m h k : ℕ) (hm : 3 ≤ m) (hk : k ∈ F3.H m h) : F3.phi m h k = 3 := by
  rw [HmemI] at hk
  have hQ : k ∉ F3.Q m := by simp only [F3.Q, Finset.mem_Ico]; omega
  unfold F3.phi
  simp [hQ, (HmemI m h k).2 hk, show ¬ k < 2 by omega, show k ≠ 2 by omega]

private lemma sH_phi (m h : ℕ) (hm : 3 ≤ m) :
    ∑ k ∈ F3.H m h, F3.phi m h k = 3 * (h : ℝ) := by
  rw [Finset.sum_congr rfl (fun k hk => phiH m h k hm hk), Finset.sum_const, nsmul_eq_mul]
  simp [F3.H]; ring

private lemma sH_q (m h j : ℕ) (hm : 3 ≤ m) (hj : j ∈ F3.Q m) :
    ∑ k ∈ F3.H m h, F3.q m h j k = 3 * (h : ℝ) := by
  rw [← sH_phi m h hm]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk' := (HmemI m h k).1 hk
  have hj' : j < m := by simp only [F3.Q, Finset.mem_Ico] at hj; omega
  unfold F3.q
  simp [show k ≠ 0 by omega, show k ≠ j by omega]

private lemma two_notin (m h : ℕ) (hm : 3 ≤ m) : 2 ∉ F3.H m h := by
  rw [HmemI]; omega

private lemma zero_notin (m h : ℕ) (hm : 3 ≤ m) : 0 ∉ F3.H m h := by
  rw [HmemI]; omega

/-- Proposition 6.3 (l. 975–978): `v(H ∪ {p₃}) = 3h+2`, `v(H ∪ {p₁}) = 3h+1`, `v(H) = 3h-1` (lower bounds), and `𝖺(H) = 3h - 1`.

**Proof hint.** Sums over `H = Ico m (m+h)` split as `{m} ∪ Ioo m (m+h-1) ∪ {m+h-1}` (`h ≥ 2`): `𝖺`: `5 + 3(h-2) + 0`; `𝖻`: `4 + 3(h-1)`; `𝖼`: `3h+4`; `φ`, `q^j`: `3h`. Add the entry at `2` (`𝖺`: 3, `𝖻`: 1, `𝖼`: 0, `φ`, `q`: 2) or at `0` (`𝖺`: 2, `𝖻`: 0, `𝖼`: 0, `φ`: 1, `q`: 2). `Finset.sum_insert`, `Finset.sum_ite`. -/
theorem F3_H_lb (m h : ℕ) (hm : 3 ≤ m) (hh : 2 ≤ h) :
    (∀ j, 3 * (h : ℝ) + 2 ≤ ∑ k ∈ insert 2 (F3.H m h), F3.gen m h j k) ∧
    (∀ j, 3 * (h : ℝ) + 1 ≤ ∑ k ∈ insert 0 (F3.H m h), F3.gen m h j k) ∧
    (∀ j, 3 * (h : ℝ) - 1 ≤ ∑ k ∈ F3.H m h, F3.gen m h j k) ∧
    ∑ k ∈ F3.H m h, F3.a m h k = 3 * (h : ℝ) - 1 := by
  have hh' : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have n2 := two_notin m h hm
  have n0 := zero_notin m h hm
  have hphi2 : F3.phi m h 2 = 2 := by unfold F3.phi; simp [F3.Q, n2]
  have hphi0 : F3.phi m h 0 = 1 := by unfold F3.phi; simp [F3.Q, n0]
  have hA := sH_a m h hm hh
  have hB := sH_b m h hm hh
  have hC := sH_c m h hm hh
  have hP := sH_phi m h hm
  have key : ∀ j, (3 * (h : ℝ) - 1 ≤ ∑ k ∈ F3.H m h, F3.gen m h j k) ∧
      (3 * (h : ℝ) + 2 ≤ ∑ k ∈ F3.H m h, F3.gen m h j k + F3.gen m h j 2) ∧
      (3 * (h : ℝ) + 1 ≤ ∑ k ∈ F3.H m h, F3.gen m h j k + F3.gen m h j 0) := by
    intro j
    rcases j with a | j
    · fin_cases a
      · show _ ≤ ∑ k ∈ F3.H m h, F3.a m h k ∧ _ ≤ ∑ k ∈ F3.H m h, F3.a m h k + F3.a m h 2 ∧
          _ ≤ ∑ k ∈ F3.H m h, F3.a m h k + F3.a m h 0
        rw [hA]
        have e2 : F3.a m h 2 = 3 := by unfold F3.a; simp [F3.Q, show 2 ≠ m by omega, show ¬ (m < 2) by omega]
        have e0 : F3.a m h 0 = 2 := by unfold F3.a; simp [F3.Q, show 0 ≠ m by omega, show ¬ (m < 0) by omega]
        rw [e2, e0]; refine ⟨by linarith, by linarith, by linarith⟩
      · show _ ≤ ∑ k ∈ F3.H m h, F3.b m h k ∧ _ ≤ ∑ k ∈ F3.H m h, F3.b m h k + F3.b m h 2 ∧
          _ ≤ ∑ k ∈ F3.H m h, F3.b m h k + F3.b m h 0
        rw [hB]
        have e2 : F3.b m h 2 = 1 := by unfold F3.b; simp [F3.Q, show 2 ≠ m by omega, show ¬ (m < 2) by omega]
        have e0 : F3.b m h 0 = 0 := by unfold F3.b; simp [F3.Q, show 0 ≠ m by omega, show ¬ (m < 0) by omega]
        rw [e2, e0]; refine ⟨by linarith, by linarith, by linarith⟩
      · show _ ≤ ∑ k ∈ F3.H m h, F3.c m h k ∧ _ ≤ ∑ k ∈ F3.H m h, F3.c m h k + F3.c m h 2 ∧
          _ ≤ ∑ k ∈ F3.H m h, F3.c m h k + F3.c m h 0
        rw [hC]
        have e2 : F3.c m h 2 = 0 := by unfold F3.c; simp [F3.Q, show 2 ≠ m + h - 1 by omega]
        have e0 : F3.c m h 0 = 0 := by unfold F3.c; simp [F3.Q, show 0 ≠ m + h - 1 by omega]
        rw [e2, e0]; refine ⟨by linarith, by linarith, by linarith⟩
      · show _ ≤ ∑ k ∈ F3.H m h, F3.phi m h k ∧ _ ≤ ∑ k ∈ F3.H m h, F3.phi m h k + F3.phi m h 2 ∧
          _ ≤ ∑ k ∈ F3.H m h, F3.phi m h k + F3.phi m h 0
        rw [hP, hphi2, hphi0]; refine ⟨by linarith, by linarith, by linarith⟩
    · by_cases hj : j.val ∈ F3.Q m
      · simp only [F3.gen, hj, if_true]
        have hj3 : 3 ≤ j.val := by simp only [F3.Q, Finset.mem_Ico] at hj; omega
        have e2 : F3.q m h j.val 2 = 2 := by
          unfold F3.q; rw [hphi2]; simp [show (2:ℕ) ≠ j.val by omega]
        have e0 : F3.q m h j.val 0 = 2 := by
          unfold F3.q; rw [hphi0]; simp [show (0:ℕ) ≠ j.val by omega]; norm_num
        rw [sH_q m h j.val hm hj, e2, e0]; refine ⟨by linarith, by linarith, by linarith⟩
      · simp only [F3.gen, hj, if_false]
        rw [hP, hphi2, hphi0]; refine ⟨by linarith, by linarith, by linarith⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j
    rw [Finset.sum_insert n2]
    have := (key j).2.1; linarith
  · intro j
    rw [Finset.sum_insert n0]
    have := (key j).2.2; linarith
  · intro j; exact (key j).1
  · exact sH_a m h hm hh

end ExactGames.Skel
