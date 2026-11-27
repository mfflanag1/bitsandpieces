import ExactGamesLeximin.ExactGames.Skel.Defs
import ExactGamesLeximin.ExactGames.Skel.L57_F1_total
import ExactGamesLeximin.ExactGames.Skel.L58_F1_basic
import ExactGamesLeximin.ExactGames.Skel.L02_envOf_core_exact
import ExactGamesLeximin.ExactGames.Skel.L03_envOf_zero_int

/-!
# Lemma L59: `F1_core`

Group: fam1. Uses: `F1_total` (L57_F1_total), `F1_basic` (L58_F1_basic), `envOf_core_exact` (L02_envOf_core_exact), `envOf_zero_int` (L03_envOf_zero_int).
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- Proposition 6.1: Lemma 3.1 applies (exact, zero-normalized, integer-valued, generators in the core).

**Proof hint.** `xs (F1.G m j) univ = ∑ k ∈ range (m+1), F1.gen m j k` by `Fin.sum_univ_eq_sum_range (fun k => F1.gen m j k)`; then `envOf_core_exact` with `τ = 2m - 2` and `envOf_zero_int` (zeros: `i.val ≤ m` from `i.isLt`). -/
theorem F1_core (m : ℕ) (hm : 4 ≤ m) :
    (∀ j, F1.G m j ∈ Core (F1.game m)) ∧ IsExact (F1.game m) ∧ ZeroNormalized (F1.game m) ∧
      IntegerValued (F1.game m) := by
  unfold F1.game
  have hT' : ∀ j, ∑ k ∈ range (m + 1), F1.gen m j k = 2 * (m : ℝ) - 2 := by
    intro j
    have h2 : 2 ≤ m := by omega
    have h3 : 3 ≤ m := by omega
    have hf3 : (range (m + 1)).filter (fun k => k < 3) = range 3 := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
    have hfm : (range (m + 1)).filter (fun k => k < m) = range m := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
    by_cases h4 : 4 < m
    · have h5 : 4 < m + 1 := by omega
      fin_cases j <;> simp [F1.gen, F1.g1, F1.g2, F1.g3, F1.phi, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_boole, Finset.mem_range, hf3, hfm, h2, h3, h4, h5] <;> ring
    · obtain rfl : m = 4 := by omega
      fin_cases j <;> simp [F1.gen, F1.g1, F1.g2, F1.g3, F1.phi, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_boole, Finset.mem_range, hf3, hfm] <;> norm_num
  have hB : (∀ j k, 0 ≤ F1.gen m j k) ∧ (∀ k ≤ m, ∃ j, F1.gen m j k = 0) ∧
      (∀ j k, ∃ z : ℤ, F1.gen m j k = z) := by
    refine ⟨fun j k => ?_, fun k hk => ?_, fun j k => ?_⟩
    · have hm' : (4:ℝ) ≤ m := by exact_mod_cast hm
      fin_cases j <;> simp [F1.gen, F1.g1, F1.g2, F1.g3, F1.phi] <;> split_ifs <;> linarith
    · by_cases h3 : k = 3
      · refine ⟨2, ?_⟩
        have h3m : (3:ℕ) ≠ m := by omega
        simp [F1.gen, F1.g3, h3, h3m]
      · by_cases hmk : k = m
        · refine ⟨1, ?_⟩
          have h2 : m ≠ 2 := by omega
          have h3' : m ≠ 3 := by omega
          simp [F1.gen, F1.g2, hmk, h2, h3']
        · refine ⟨0, ?_⟩
          simp [F1.gen, F1.g1, h3, hmk]
    · fin_cases j
      · refine ⟨(if k = 3 then (m:ℤ) - 1 else 0) + (if k = m then (m:ℤ) - 1 else 0), ?_⟩
        simp [F1.gen, F1.g1]
      · refine ⟨(if k = 2 then (m:ℤ) - 1 else 0) + (if k = 3 then (m:ℤ) - 1 else 0), ?_⟩
        simp [F1.gen, F1.g2]
      · refine ⟨(if k < 3 then 1 else 0) + (if k = 4 ∧ 4 < m then (m:ℤ) - 4 else 0) + (if k = m then (m:ℤ) - 1 else 0), ?_⟩
        simp [F1.gen, F1.g3]
      · refine ⟨(if k < m then 1 else 0) + (if k = m then (m:ℤ) - 2 else 0), ?_⟩
        simp [F1.gen, F1.phi]
  have hT : ∀ j, xs (F1.G m j) univ = 2 * (m : ℝ) - 2 := by
    intro j
    have e : xs (F1.G m j) univ = ∑ k ∈ range (m + 1), F1.gen m j k :=
      Fin.sum_univ_eq_sum_range (fun k => F1.gen m j k) (m + 1)
    rw [e]
    exact hT' j
  have key : ∀ S : Finset (Fin (m + 1)), ∃ j, envOf (F1.G m) S = xs (F1.G m j) S := by
    intro S
    unfold envOf
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' (s := (Finset.univ : Finset (Fin 4)))
      Finset.univ_nonempty (fun j => xs (F1.G m j) S)
    exact ⟨j, hj⟩
  have le : ∀ (j : Fin 4) (S : Finset (Fin (m + 1))), envOf (F1.G m) S ≤ xs (F1.G m j) S := by
    intro j S
    unfold envOf
    exact Finset.inf'_le _ (Finset.mem_univ j)
  have hU : ∀ j, xs (F1.G m j) univ = envOf (F1.G m) univ := by
    intro j
    obtain ⟨j', hj'⟩ := key univ
    rw [hj', hT j, hT j']
  have hmem : ∀ j, F1.G m j ∈ Core (envOf (F1.G m)) := fun j => ⟨hU j, fun S => le j S⟩
  have hZ : ZeroNormalized (envOf (F1.G m)) := by
    intro i
    obtain ⟨j, hj⟩ := hB.2.1 i.val (by have := i.isLt; omega)
    apply le_antisymm
    · have h1 : envOf (F1.G m) {i} ≤ xs (F1.G m j) {i} := le j {i}
      have h2 : xs (F1.G m j) {i} = 0 := by
        simp only [xs, Finset.sum_singleton]
        exact hj
      linarith
    · unfold envOf
      apply Finset.le_inf'
      intro j' _
      simp only [xs, Finset.sum_singleton]
      exact hB.1 j' i.val
  have hI : IntegerValued (envOf (F1.G m)) := by
    intro S
    choose zf hzf using (fun j (i : Fin (m + 1)) => hB.2.2 j i.val)
    obtain ⟨j, hj⟩ := key S
    refine ⟨∑ i ∈ S, zf j i, ?_⟩
    rw [hj]
    simp only [xs, Int.cast_sum]
    exact Finset.sum_congr rfl (fun i _ => hzf j i)
  refine ⟨hmem, ?_, hZ, hI⟩
  intro S _
  obtain ⟨j, hj⟩ := key S
  exact ⟨F1.G m j, hmem j, hj.symm⟩

end ExactGames.Skel
