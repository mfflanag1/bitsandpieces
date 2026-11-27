import ExactGamesLeximin.ExactGames.Skel.Defs
import ExactGamesLeximin.ExactGames.Skel.L87_F3_core
import ExactGamesLeximin.ExactGames.Skel.L84_F3_total_abc
import ExactGamesLeximin.ExactGames.Skel.L05_cf_facts
import ExactGamesLeximin.ExactGames.Skel.L06_cf_set_facts
import ExactGamesLeximin.ExactGames.Skel.L07_sum_pin

/-!
# Lemma L92: `F3_stage3`

Group: fam3. Uses: `F3_core` (L87_F3_core), `F3_total_abc` (L84_F3_total_abc), `cf_facts` (L05_cf_facts), `cf_set_facts` (L06_cf_set_facts), `sum_pin` (L07_sum_pin).
-/

namespace ExactGames.Skel

open Finset ExactGames

private lemma F3_stage3_phi_sum (h : ℕ) :
    ∀ n : ℕ, 3 ≤ n → ∑ k ∈ range n, ((if k < 2 then (1 : ℝ) else 0) + (if k = 2 then 2 else 0) +
      (if 3 ≤ k then 1 else 0)) = (n : ℝ) + 1 := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num [Finset.sum_range_succ]
  | succ n hn ih =>
    rw [Finset.sum_range_succ, ih]
    split_ifs <;> first | (exfalso; omega) | (push_cast; ring) | omega

/-- Proposition 6.3, Leximin (l. 987–988), stage 3: `x = φ` below `H` and `x ≥ 3` on `H` force `x = 3` on `H` (`x(H) = 3h`).

**Proof hint.** `xs x (cf (range m)) = xs (F3.psi m h) (cf (range m)) = m + 1`, so `xs x (cf H) = 3h = ∑_{cf H} 3`; `sum_pin`. -/
theorem F3_stage3 (m h : ℕ) (hm : 3 ≤ m) (hh : 2 ≤ h) :
    ∀ x ∈ Core (F3.game m h), (∀ i : Fin (m + h), i.val < m → x i = F3.psi m h i) →
      (∀ i : Fin (m + h), m ≤ i.val → 3 ≤ x i) → ∀ i : Fin (m + h), m ≤ i.val → x i = 3 := by
  intro x hx hpsi hH i hi
  have memS : ∀ j : Fin (m + h), j ∈ cf (m + h) (range m) ↔ j.val < m := by
    intro j; simp [cf]
  have memT : ∀ j : Fin (m + h), j ∈ cf (m + h) (F3.H m h) ↔ m ≤ j.val := by
    intro j; have := j.isLt; simp only [cf, F3.H, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]; omega
  have hcompl : (cf (m + h) (range m))ᶜ = cf (m + h) (F3.H m h) := by
    ext j; simp only [Finset.mem_compl, memS, memT]; omega
  have hsplit : xs x (cf (m + h) (range m)) + xs x (cf (m + h) (F3.H m h)) = xs x univ := by
    rw [← hcompl]; exact Finset.sum_add_sum_compl _ x
  have hpsiS : xs (F3.psi m h) (cf (m + h) (range m)) = (m : ℝ) + 1 := by
    have hc := (cf_facts (n := m + h) (range m) (fun k hk => by simp at hk; omega)).1 (F3.phi m h)
    have key : ∀ k ∈ range m, F3.phi m h k = (if k < 2 then (1 : ℝ) else 0) +
        (if k = 2 then 2 else 0) + (if 3 ≤ k then 1 else 0) := by
      intro k hk
      have hk' := Finset.mem_range.mp hk
      have e1 : k ∈ F3.Q m ↔ 3 ≤ k := by simp [F3.Q, Finset.mem_Ico]; omega
      have e2 : k ∉ F3.H m h := by simp [F3.H]; omega
      simp [F3.phi, e1, e2]
    have hphi : ∑ k ∈ range m, F3.phi m h k = (m : ℝ) + 1 := by
      rw [Finset.sum_congr rfl key]
      exact F3_stage3_phi_sum h m hm
    unfold xs
    exact hc.trans hphi
  have hxS : xs x (cf (m + h) (range m)) = (m : ℝ) + 1 := by
    rw [← hpsiS]
    exact Finset.sum_congr rfl (fun j hj => hpsi j ((memS j).mp hj))
  have htot : xs (F3.G m h (Sum.inl 0)) univ = (m : ℝ) + 3 * h + 1 := by
    have := (F3_total_abc m h hm hh).1
    unfold xs
    simp only [F3.G, F3.gen, Matrix.cons_val_zero]
    rw [Fin.sum_univ_eq_sum_range (fun k => F3.a m h k) (m + h)]
    exact this
  have hv : xs x univ ≤ (m : ℝ) + 3 * h + 1 := by
    rw [hx.1, ← htot]
    exact (envOf_spec (F3.G m h) univ).1 (Sum.inl 0)
  have hcard : (cf (m + h) (F3.H m h)).card = h := by
    rw [(cf_facts (n := m + h) (F3.H m h) (fun k hk => by simp [F3.H] at hk; omega)).2]
    simp [F3.H]
  have hpin := sum_pin x (fun _ => (3 : ℝ)) (cf (m + h) (F3.H m h))
    (fun j hj => hH j ((memT j).mp hj)) (by
      rw [Finset.sum_const, hcard, nsmul_eq_mul]
      push_cast
      linarith)
  exact hpin i ((memT i).mpr hi)

end ExactGames.Skel
