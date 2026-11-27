import ExactGamesLeximin.ExactGames.Skel.Defs
import ExactGamesLeximin.ExactGames.Skel.L87_F3_core
import ExactGamesLeximin.ExactGames.Skel.L89_F3_H_lb
import ExactGamesLeximin.ExactGames.Skel.L04_envOf_bounds
import ExactGamesLeximin.ExactGames.Skel.L01_envOf_spec
import ExactGamesLeximin.ExactGames.Skel.L05_cf_facts
import ExactGamesLeximin.ExactGames.Skel.L06_cf_set_facts

/-!
# Lemma L94: `F3_cut`

Group: fam3. Uses: `F3_core` (L87_F3_core), `F3_H_lb` (L89_F3_H_lb), `envOf_bounds` (L04_envOf_bounds), `envOf_spec` (L01_envOf_spec), `cf_facts` (L05_cf_facts), `cf_set_facts` (L06_cf_set_facts).
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- Proposition 6.3 (l. 958–964, 978): `(P, H)` is a cut, `v(H) = 3h - 1 < 3h = φ(H)`.

**Proof hint.** As `F2_cut`; the upper bound for `v(H)` is at `.inl 0` (`𝖺`). -/
theorem F3_cut (m h : ℕ) (hm : 3 ≤ m) (hh : 2 ≤ h) :
    IsCut (F3.psi m h) (cf (m + h) (range m)) (cf (m + h) (F3.H m h)) ∧
      F3.game m h (cf (m + h) (F3.H m h)) = 3 * (h : ℝ) - 1 ∧
      xs (F3.psi m h) (cf (m + h) (F3.H m h)) = 3 * h := by
  obtain ⟨n, rfl⟩ : ∃ n, h = n + 2 := ⟨h - 2, by omega⟩
  have memS : ∀ j : Fin (m + (n + 2)), j ∈ cf (m + (n + 2)) (range m) ↔ j.val < m := by
    intro j; simp [cf]
  have memT : ∀ j : Fin (m + (n + 2)), j ∈ cf (m + (n + 2)) (F3.H m (n + 2)) ↔ m ≤ j.val := by
    intro j; have := j.isLt; simp only [cf, F3.H, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]; omega
  have hcompl : (cf (m + (n + 2)) (range m))ᶜ = cf (m + (n + 2)) (F3.H m (n + 2)) := by
    ext j; simp only [Finset.mem_compl, memS, memT]; omega
  -- sums over the block H
  have hHsum : ∀ f : ℕ → ℝ, ∑ k ∈ Ico m (m + (n + 2)), f k =
      f m + ∑ t ∈ range n, f (m + 1 + t) + f (m + (n + 1)) := by
    intro f
    rw [Finset.sum_Ico_eq_sum_range, show m + (n + 2) - m = n + 2 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ']
    rw [Finset.sum_congr rfl (fun t _ => congrArg f (by ring : m + (t + 1) = m + 1 + t))]
    simp only [add_zero]
    ring
  have hHcard : (Ico m (m + (n + 2))).card = n + 2 := by rw [Nat.card_Ico]; omega
  -- values of the generators on H
  have hpsiH : ∀ k, m ≤ k → k < m + (n + 2) → F3.phi m (n + 2) k = 3 := by
    intro k h1 h2
    unfold F3.phi F3.Q F3.H
    simp only [Finset.mem_Ico]
    split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega
  have hpsi_le : ∀ i : Fin (m + (n + 2)), i.val < m → F3.psi m (n + 2) i < 3 := by
    intro i hi
    have := i.isLt
    unfold F3.psi F3.phi
    simp only [F3.Q, F3.H, Finset.mem_Ico]
    split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega
  have hpsi_ge : ∀ j : Fin (m + (n + 2)), m ≤ j.val → F3.psi m (n + 2) j = 3 := fun j hj =>
    hpsiH j.val hj j.isLt
  have hxsT : ∀ g : ℕ → ℝ, ∑ i ∈ cf (m + (n + 2)) (F3.H m (n + 2)), g i.val =
      ∑ k ∈ Ico m (m + (n + 2)), g k :=
    fun g => (cf_facts (n := m + (n + 2)) (F3.H m (n + 2))
      (fun k hk => by simp [F3.H] at hk; omega)).1 g
  -- the four block sums on H
  have ha0 : F3.a m (n + 2) m = 5 := by
    unfold F3.a F3.Q; simp only [Finset.mem_Ico]
    split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega
  have ha1 : ∀ t ∈ range n, F3.a m (n + 2) (m + 1 + t) = 3 := by
    intro t ht; have := Finset.mem_range.mp ht
    unfold F3.a F3.Q; simp only [Finset.mem_Ico]
    split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega
  have ha2 : F3.a m (n + 2) (m + (n + 1)) = 0 := by
    unfold F3.a F3.Q; simp only [Finset.mem_Ico]
    split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega
  have hb0 : F3.b m (n + 2) m = 4 := by
    unfold F3.b F3.Q; simp only [Finset.mem_Ico]
    split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega
  have hb1 : ∀ t ∈ range n, F3.b m (n + 2) (m + 1 + t) = 3 := by
    intro t ht; have := Finset.mem_range.mp ht
    unfold F3.b F3.Q; simp only [Finset.mem_Ico]
    split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega
  have hb2 : F3.b m (n + 2) (m + (n + 1)) = 3 := by
    unfold F3.b F3.Q; simp only [Finset.mem_Ico]
    split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega
  have hc0 : F3.c m (n + 2) m = 0 := by
    unfold F3.c F3.Q; simp only [Finset.mem_Ico]
    split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega
  have hc1 : ∀ t ∈ range n, F3.c m (n + 2) (m + 1 + t) = 0 := by
    intro t ht; have := Finset.mem_range.mp ht
    unfold F3.c F3.Q; simp only [Finset.mem_Ico]
    split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega
  have hc2 : F3.c m (n + 2) (m + (n + 1)) = 3 * ((n + 2 : ℕ) : ℝ) + 4 := by
    unfold F3.c F3.Q; simp only [Finset.mem_Ico]
    split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega
  have hsumA : ∑ k ∈ Ico m (m + (n + 2)), F3.a m (n + 2) k = 3 * ((n + 2 : ℕ) : ℝ) - 1 := by
    rw [hHsum, ha0, Finset.sum_congr rfl ha1, ha2, Finset.sum_const, Finset.card_range]
    push_cast; simp; ring
  have hsumB : ∑ k ∈ Ico m (m + (n + 2)), F3.b m (n + 2) k = 3 * ((n + 2 : ℕ) : ℝ) + 1 := by
    rw [hHsum, hb0, Finset.sum_congr rfl hb1, hb2, Finset.sum_const, Finset.card_range]
    push_cast; simp; ring
  have hsumC : ∑ k ∈ Ico m (m + (n + 2)), F3.c m (n + 2) k = 3 * ((n + 2 : ℕ) : ℝ) + 4 := by
    rw [hHsum, hc0, Finset.sum_congr rfl hc1, hc2, Finset.sum_const, Finset.card_range]
    simp
  have hsumPhi : ∑ k ∈ Ico m (m + (n + 2)), F3.phi m (n + 2) k = 3 * ((n + 2 : ℕ) : ℝ) := by
    rw [Finset.sum_congr rfl (fun k hk => hpsiH k (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2),
      Finset.sum_const, Nat.card_Ico]
    simp; ring
  -- every generator, restricted to H, has total at least 3h - 1; `a` attains it
  have hgenInr : ∀ j : Fin (m + (n + 2)), ∑ k ∈ Ico m (m + (n + 2)), F3.gen m (n + 2) (Sum.inr j) k =
      3 * ((n + 2 : ℕ) : ℝ) := by
    intro j
    rw [← hsumPhi]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk := Finset.mem_Ico.mp hk
    simp only [F3.gen]
    split_ifs with hj
    · have hj' : j.val < m := by simp [F3.Q, Finset.mem_Ico] at hj; omega
      unfold F3.q; rw [if_neg (by omega), if_neg (by omega)]; ring
    · rfl
  have hx : ∀ g : ℕ → ℝ, xs (fun i : Fin (m + (n + 2)) => g i.val) (cf (m + (n + 2)) (F3.H m (n + 2)))
      = ∑ k ∈ Ico m (m + (n + 2)), g k := fun g => hxsT g
  have hlowJ : ∀ j : Fin 4 ⊕ Fin (m + (n + 2)),
      3 * ((n + 2 : ℕ) : ℝ) - 1 ≤ xs (F3.G m (n + 2) j) (cf (m + (n + 2)) (F3.H m (n + 2))) := by
    intro j
    rcases j with i | j
    · fin_cases i
      · show 3 * ((n + 2 : ℕ) : ℝ) - 1 ≤ xs (fun i : Fin (m + (n + 2)) => F3.a m (n + 2) i.val) _
        rw [hx (F3.a m (n + 2)), hsumA]
      · show 3 * ((n + 2 : ℕ) : ℝ) - 1 ≤ xs (fun i : Fin (m + (n + 2)) => F3.b m (n + 2) i.val) _
        rw [hx (F3.b m (n + 2)), hsumB]; linarith
      · show 3 * ((n + 2 : ℕ) : ℝ) - 1 ≤ xs (fun i : Fin (m + (n + 2)) => F3.c m (n + 2) i.val) _
        rw [hx (F3.c m (n + 2)), hsumC]; linarith
      · show 3 * ((n + 2 : ℕ) : ℝ) - 1 ≤ xs (fun i : Fin (m + (n + 2)) => F3.phi m (n + 2) i.val) _
        rw [hx (F3.phi m (n + 2)), hsumPhi]; linarith
    · show 3 * ((n + 2 : ℕ) : ℝ) - 1 ≤ xs (fun i : Fin (m + (n + 2)) => F3.gen m (n + 2) (Sum.inr j) i.val) _
      rw [hx (fun k => F3.gen m (n + 2) (Sum.inr j) k), hgenInr]; linarith
  have hgame : F3.game m (n + 2) (cf (m + (n + 2)) (F3.H m (n + 2))) = 3 * ((n + 2 : ℕ) : ℝ) - 1 := by
    apply le_antisymm
    · have h0 := (envOf_spec (F3.G m (n + 2)) (cf (m + (n + 2)) (F3.H m (n + 2)))).1 (Sum.inl 0)
      refine le_trans h0 (le_of_eq ?_)
      show xs (fun i : Fin (m + (n + 2)) => F3.a m (n + 2) i.val) _ = _
      rw [hx (F3.a m (n + 2)), hsumA]
    · obtain ⟨j, hj⟩ := (envOf_spec (F3.G m (n + 2)) (cf (m + (n + 2)) (F3.H m (n + 2)))).2
      show 3 * ((n + 2 : ℕ) : ℝ) - 1 ≤ envOf (F3.G m (n + 2)) _
      rw [hj]; exact hlowJ j
  have hLne : (cf (m + (n + 2)) (range m)).Nonempty :=
    ⟨⟨0, by omega⟩, (memS ⟨0, by omega⟩).mpr (by show 0 < m; omega)⟩
  have hHne : (cf (m + (n + 2)) (F3.H m (n + 2))).Nonempty :=
    ⟨⟨m, by omega⟩, (memT ⟨m, by omega⟩).mpr (le_refl m)⟩
  refine ⟨⟨hLne, hHne, hcompl.symm, fun i hi j hj => ?_⟩, hgame, ?_⟩
  · rw [hpsi_ge j ((memT j).mp hj)]
    exact hpsi_le i ((memS i).mp hi)
  · show xs (fun i : Fin (m + (n + 2)) => F3.phi m (n + 2) i.val) _ = _
    rw [hx (F3.phi m (n + 2)), hsumPhi]

end ExactGames.Skel
