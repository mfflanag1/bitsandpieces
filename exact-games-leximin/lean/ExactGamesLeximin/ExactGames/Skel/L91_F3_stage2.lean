import ExactGamesLeximin.ExactGames.Skel.Defs
import ExactGamesLeximin.ExactGames.Skel.L87_F3_core
import ExactGamesLeximin.ExactGames.Skel.L84_F3_total_abc
import ExactGamesLeximin.ExactGames.Skel.L89_F3_H_lb
import ExactGamesLeximin.ExactGames.Skel.L04_envOf_bounds
import ExactGamesLeximin.ExactGames.Skel.L05_cf_facts
import ExactGamesLeximin.ExactGames.Skel.L06_cf_set_facts

/-!
# Lemma L91: `F3_stage2`

Group: fam3. Uses: `F3_core` (L87_F3_core), `F3_total_abc` (L84_F3_total_abc), `F3_H_lb` (L89_F3_H_lb), `envOf_bounds` (L04_envOf_bounds), `cf_facts` (L05_cf_facts), `cf_set_facts` (L06_cf_set_facts).
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- Proposition 6.3, Leximin (l. 985–987), stage 2: if `x = 1` on `{p₁, p₂} ∪ Q` and `x ≥ 2` on `{p₃} ∪ H`, then `x(H ∪ {p₁}) ≥ 3h+1` gives `x(H) ≥ 3h`, and `x(H) + x_{p₃} = 3h + 2` gives `x_{p₃} ≤ 2`.

**Proof hint.** `xs x univ = m + 3h + 1`, `x = 1` on the `m - 1` players of `{0, 1} ∪ Q`, so `x₂ + x(H) = 3h + 2`; `x(cf (insert 0 H)) ≥ 3h + 1` with `x₀ = 1`. `linarith`. -/
theorem F3_stage2 (m h : ℕ) (hm : 3 ≤ m) (hh : 2 ≤ h) :
    ∀ x ∈ Core (F3.game m h), (∀ i : Fin (m + h), (i.val < 2 ∨ i.val ∈ F3.Q m) → x i = 1) →
      (∀ i : Fin (m + h), (i.val = 2 ∨ m ≤ i.val) → 2 ≤ x i) →
      ∀ i : Fin (m + h), i.val = 2 → x i = 2 := by
  intro x hx hP hH i hi
  have hm' : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hcore := F3_core m h hm hh
  have hG : ∀ j, xs (F3.G m h j) univ = F3.game m h univ := fun j => (hcore.1 j).1
  have hAtot : xs (F3.G m h (Sum.inl 0)) univ = m + 3 * h + 1 := by
    rw [← (F3_total_abc m h hm hh).1]
    exact Fin.sum_univ_eq_sum_range (fun k => F3.a m h k) (m + h)
  have htau : F3.game m h univ = m + 3 * h + 1 := by
    rw [← hG (Sum.inl 0)]; exact hAtot
  have hτ : ∀ j, xs (F3.G m h j) univ = m + 3 * h + 1 := fun j => (hG j).trans htau
  have hEB := envOf_bounds (F3.G m h) hτ
  have hxU : xs x univ = m + 3 * h + 1 := hx.1.trans htau
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, ∀ i : Fin (m + h), g i.val = x i :=
    ⟨fun k => if hk : k < m + h then x ⟨k, hk⟩ else 0, fun i => by simp⟩
  have hGcf : ∀ j (T : Finset ℕ), (∀ k ∈ T, k < m + h) →
      xs (F3.G m h j) (cf (m + h) T) = ∑ k ∈ T, F3.gen m h j k :=
    fun j T hT => (cf_facts T hT).1 (fun k => F3.gen m h j k)
  have hcf : ∀ T : Finset ℕ, (∀ k ∈ T, k < m + h) → xs x (cf (m + h) T) = ∑ k ∈ T, g k := by
    intro T hT
    rw [← (cf_facts T hT).1 g]
    exact Finset.sum_congr rfl (fun i _ => (hg i).symm)
  have hU : xs x univ = ∑ k ∈ range (m + h), g k := by
    rw [← Fin.sum_univ_eq_sum_range g (m + h)]
    exact Finset.sum_congr rfl (fun i _ => (hg i).symm)
  have hQ_lt : ∀ k ∈ F3.Q m, k < m + h := by
    intro k hk; simp only [F3.Q, Finset.mem_Ico] at hk; omega
  have hH_lt : ∀ k ∈ F3.H m h, k < m + h := by
    intro k hk; simp only [F3.H, Finset.mem_Ico] at hk; omega
  have h0H_lt : ∀ k ∈ insert 0 (F3.H m h), k < m + h := by
    intro k hk
    rcases Finset.mem_insert.1 hk with rfl | hk
    · omega
    · exact hH_lt k hk
  have hlow : ∀ S : Finset (Fin (m + h)), ∀ c : ℝ, (∀ j, c ≤ xs (F3.G m h j) S) → c ≤ xs x S :=
    fun S c hS => ((hEB S c).1 hS).2 x hx
  have hgP : ∀ k (hk : k < m + h), (k < 2 ∨ k ∈ F3.Q m) → g k = 1 := fun k hk hk' =>
    (hg ⟨k, hk⟩).trans (hP ⟨k, hk⟩ hk')
  have n2H : 2 ∉ F3.H m h := by simp only [F3.H, Finset.mem_Ico]; omega
  have n0H : 0 ∉ F3.H m h := by simp only [F3.H, Finset.mem_Ico]; omega
  have hpart : ∑ k ∈ range (m + h), g k =
      g 0 + g 1 + ∑ k ∈ F3.Q m, g k + (g 2 + ∑ k ∈ F3.H m h, g k) := by
    have hdecomp : range (m + h) = insert 0 (insert 1 (F3.Q m ∪ insert 2 (F3.H m h))) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, F3.Q, F3.H, Finset.mem_Ico]
      omega
    have d1 : Disjoint (F3.Q m) (insert 2 (F3.H m h)) := by
      refine Finset.disjoint_left.2 ?_
      intro a ha hb
      simp only [F3.Q, F3.H, Finset.mem_Ico, Finset.mem_insert] at ha hb
      omega
    have n0 : (0 : ℕ) ∉ insert 1 (F3.Q m ∪ insert 2 (F3.H m h)) := by
      simp only [Finset.mem_insert, Finset.mem_union, F3.Q, F3.H, Finset.mem_Ico]; omega
    have n1 : (1 : ℕ) ∉ F3.Q m ∪ insert 2 (F3.H m h) := by
      simp only [Finset.mem_insert, Finset.mem_union, F3.Q, F3.H, Finset.mem_Ico]; omega
    rw [hdecomp, Finset.sum_insert n0, Finset.sum_insert n1, Finset.sum_union d1,
      Finset.sum_insert n2H]
    ring
  have htot : g 0 + g 1 + ∑ k ∈ F3.Q m, g k + (g 2 + ∑ k ∈ F3.H m h, g k) = m + 3 * h + 1 := by
    rw [← hpart, ← hU, hxU]
  have hQsum : ∑ k ∈ F3.Q m, g k = (m : ℝ) - 3 := by
    rw [Finset.sum_congr rfl (fun k hk => hgP k (hQ_lt k hk) (Or.inr hk)), Finset.sum_const,
      nsmul_eq_mul]
    simp only [F3.Q, Nat.card_Ico]
    rw [Nat.cast_sub hm]; norm_num
  have hv0 : g 0 = 1 := hgP 0 (by omega) (Or.inl (by omega))
  have hv1 : g 1 = 1 := hgP 1 (by omega) (Or.inl (by omega))
  have hHlb : 3 * (h : ℝ) + 1 ≤ g 0 + ∑ k ∈ F3.H m h, g k := by
    have := hlow (cf (m + h) (insert 0 (F3.H m h))) (3 * (h : ℝ) + 1) (fun j => by
      rw [hGcf j _ h0H_lt]
      exact (F3_H_lb m h hm hh).2.1 j)
    rw [hcf _ h0H_lt, Finset.sum_insert n0H] at this
    exact this
  have hg2 : 2 ≤ g 2 := by
    have := hH ⟨2, by omega⟩ (Or.inl rfl)
    rw [← hg ⟨2, by omega⟩] at this
    exact this
  have hiv : i.val = 2 := hi
  have : g 2 = 2 := by linarith
  rw [← hg i, hiv]; exact this

end ExactGames.Skel
