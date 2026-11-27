import ExactGamesLeximin.ExactGames.Skel.Defs

/-!
# Lemma L95: `F3_links_Q`

Group: fam3. Uses: none.
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- Proposition 6.3, Indecomposability (l. 990–991): a player `j ∈ Q` has `v({j, i}) ≥ 1` for every other `i`.

**Proof hint.** Every row has entry `1` at `k ∈ Q` except `q^k` (entry `0`), and `q^k_i = φ_i + [i = 0] ≥ 1` for `i ≠ k`. All entries `≥ 0`. -/
theorem F3_links_Q (m h : ℕ) (hm : 3 ≤ m) (hh : 2 ≤ h) (hm4 : 4 ≤ m) :
    ∀ j, ∀ k ∈ F3.Q m, ∀ i < m + h, i ≠ k → 1 ≤ F3.gen m h j k + F3.gen m h j i := by
  have hphi_pos : ∀ t, t < m + h → 1 ≤ F3.phi m h t := by
    intro t ht
    unfold F3.phi F3.Q F3.H
    simp only [Finset.mem_Ico]
    split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega
  have ha_nn : ∀ t, 0 ≤ F3.a m h t := by
    intro t; unfold F3.a F3.Q; simp only [Finset.mem_Ico]
    split_ifs <;> first | (positivity) | norm_num
  have hb_nn : ∀ t, 0 ≤ F3.b m h t := by
    intro t; unfold F3.b F3.Q; simp only [Finset.mem_Ico]
    split_ifs <;> first | (positivity) | norm_num
  have hc_nn : ∀ t, 0 ≤ F3.c m h t := by
    intro t; unfold F3.c F3.Q; simp only [Finset.mem_Ico]
    split_ifs <;> first | (positivity) | norm_num
  intro j k hk i hi hik
  have hk' : 3 ≤ k ∧ k < m := by simpa [F3.Q, Finset.mem_Ico] using hk
  have hphik : F3.phi m h k = 1 := by
    unfold F3.phi F3.Q F3.H
    simp only [Finset.mem_Ico]
    split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega
  have hpi := hphi_pos i hi
  have hgenQ : ∀ j : Fin (m + h), j.val ∈ F3.Q m → ∀ t,
      F3.gen m h (Sum.inr j) t = F3.phi m h t + (if t = 0 then 1 else 0) - (if t = j.val then 1 else 0) := by
    intro j hjQ t
    simp only [F3.gen, if_pos hjQ]
    rfl
  have hgenN : ∀ j : Fin (m + h), j.val ∉ F3.Q m → ∀ t, F3.gen m h (Sum.inr j) t = F3.phi m h t := by
    intro j hjQ t
    simp only [F3.gen, if_neg hjQ]
  rcases j with a | j
  · fin_cases a
    · show 1 ≤ F3.a m h k + F3.a m h i
      have hk1 : F3.a m h k = 1 := by
        unfold F3.a F3.Q; simp only [Finset.mem_Ico]
        split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega
      linarith [ha_nn i]
    · show 1 ≤ F3.b m h k + F3.b m h i
      have hk1 : F3.b m h k = 1 := by
        unfold F3.b F3.Q; simp only [Finset.mem_Ico]
        split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega
      linarith [hb_nn i]
    · show 1 ≤ F3.c m h k + F3.c m h i
      have hk1 : F3.c m h k = 1 := by
        unfold F3.c F3.Q; simp only [Finset.mem_Ico]
        split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega
      linarith [hc_nn i]
    · show 1 ≤ F3.phi m h k + F3.phi m h i
      linarith
  · by_cases hjQ : j.val ∈ F3.Q m
    · rw [hgenQ j hjQ k, hgenQ j hjQ i]
      split_ifs <;> first | linarith | (exfalso; omega) | omega
    · rw [hgenN j hjQ k, hgenN j hjQ i]
      linarith

end ExactGames.Skel
