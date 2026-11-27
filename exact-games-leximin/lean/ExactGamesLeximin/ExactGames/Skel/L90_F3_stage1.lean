import ExactGamesLeximin.ExactGames.Skel.Defs
import ExactGamesLeximin.ExactGames.Skel.L87_F3_core
import ExactGamesLeximin.ExactGames.Skel.L84_F3_total_abc
import ExactGamesLeximin.ExactGames.Skel.L88_F3_Q_ub
import ExactGamesLeximin.ExactGames.Skel.L89_F3_H_lb
import ExactGamesLeximin.ExactGames.Skel.L04_envOf_bounds
import ExactGamesLeximin.ExactGames.Skel.L05_cf_facts
import ExactGamesLeximin.ExactGames.Skel.L06_cf_set_facts
import ExactGamesLeximin.ExactGames.Skel.L07_sum_pin

/-!
# Lemma L90: `F3_stage1`

Group: fam3. Uses: `F3_core` (L87_F3_core), `F3_total_abc` (L84_F3_total_abc), `F3_Q_ub` (L88_F3_Q_ub), `F3_H_lb` (L89_F3_H_lb), `envOf_bounds` (L04_envOf_bounds), `cf_facts` (L05_cf_facts), `cf_set_facts` (L06_cf_set_facts), `sum_pin` (L07_sum_pin).
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- Proposition 6.3, Leximin (l. 982–985), stage 1: `x ≥ 1_N` gives `x = 1` on `Q` and on `{p₁, p₂}`.

**Proof hint.** `x_j ≤ 1` on `Q` (`envOf_bounds` with `S = cf {j.val}`, `F3_Q_ub`), so `x_j = 1`. `x(cf (insert 2 H)) ≥ 3h+2` and `xs x univ = m + 3h + 1` give `x₀ + x₁ + x(Q) ≤ m - 1`, so `x₀ + x₁ ≤ 2` and `x₀ = x₁ = 1`. Split `univ` as `cf {0} ∪ cf {1} ∪ cf Q ∪ cf (insert 2 H)` (`cf_set_facts`). -/
theorem F3_stage1 (m h : ℕ) (hm : 3 ≤ m) (hh : 2 ≤ h) :
    ∀ x ∈ Core (F3.game m h), (∀ i, 1 ≤ x i) →
      ∀ i : Fin (m + h), (i.val < 2 ∨ i.val ∈ F3.Q m) → x i = 1 := by
  intro x hx hx1 i hi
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
  have h2H_lt : ∀ k ∈ insert 2 (F3.H m h), k < m + h := by
    intro k hk
    rcases Finset.mem_insert.1 hk with rfl | hk
    · omega
    · exact hH_lt k hk
  have hup : ∀ S : Finset (Fin (m + h)), ∀ c : ℝ, (∀ j, xs (F3.G m h j) S ≤ c) → xs x S ≤ c :=
    fun S c hS => (hEB S c).2 hS x hx
  have hlow : ∀ S : Finset (Fin (m + h)), ∀ c : ℝ, (∀ j, c ≤ xs (F3.G m h j) S) → c ≤ xs x S :=
    fun S c hS => ((hEB S c).1 hS).2 x hx
  have hg1 : ∀ k (hk : k < m + h), 1 ≤ g k := fun k hk => by
    have := hx1 ⟨k, hk⟩
    rw [← hg ⟨k, hk⟩] at this
    exact this
  -- Q coordinates are at most 1
  have hQ1 : ∀ k ∈ F3.Q m, g k = 1 := by
    intro k hk
    have hk' := hQ_lt k hk
    have := hup (cf (m + h) {k}) 1 (fun j => by
      rw [hGcf j {k} (by intro k' hk'; simp only [Finset.mem_singleton] at hk'; omega),
        Finset.sum_singleton]
      exact F3_Q_ub m h hm hh j k hk)
    rw [hcf {k} (by intro k' hk'; simp only [Finset.mem_singleton] at hk'; omega),
      Finset.sum_singleton] at this
    exact le_antisymm this (hg1 k hk')
  -- partition
  have n2Q : 2 ∉ F3.Q m := by simp only [F3.Q, Finset.mem_Ico]; omega
  have n2H : 2 ∉ F3.H m h := by simp only [F3.H, Finset.mem_Ico]; omega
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
    rw [Finset.sum_congr rfl hQ1, Finset.sum_const, nsmul_eq_mul]
    simp only [F3.Q, Nat.card_Ico]
    rw [Nat.cast_sub hm]; norm_num
  have hHlb : 3 * (h : ℝ) + 2 ≤ g 2 + ∑ k ∈ F3.H m h, g k := by
    have := hlow (cf (m + h) (insert 2 (F3.H m h))) (3 * (h : ℝ) + 2) (fun j => by
      rw [hGcf j _ h2H_lt]
      exact (F3_H_lb m h hm hh).1 j)
    rw [hcf _ h2H_lt, Finset.sum_insert n2H] at this
    exact this
  have h0 := hg1 0 (by omega)
  have h1 := hg1 1 (by omega)
  have hv0 : g 0 = 1 := by linarith
  have hv1 : g 1 = 1 := by linarith
  by_cases hiQ : i.val ∈ F3.Q m
  · rw [← hg i]; exact hQ1 _ hiQ
  · have hlt : i.val < 2 := by
      rcases hi with h' | h'
      · exact h'
      · exact absurd h' hiQ
    have hi01 : i.val = 0 ∨ i.val = 1 := by omega
    rcases hi01 with h0v | h1v
    · rw [← hg i, h0v]; exact hv0
    · rw [← hg i, h1v]; exact hv1

end ExactGames.Skel
