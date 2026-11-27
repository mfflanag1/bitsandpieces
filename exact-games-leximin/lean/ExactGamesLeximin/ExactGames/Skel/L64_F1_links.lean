import ExactGamesLeximin.ExactGames.Skel.Defs
import ExactGamesLeximin.ExactGames.Skel.L59_F1_core
import ExactGamesLeximin.ExactGames.Skel.L01_envOf_spec
import ExactGamesLeximin.ExactGames.Skel.L04_envOf_bounds
import ExactGamesLeximin.ExactGames.Skel.L57_F1_total
import ExactGamesLeximin.ExactGames.Skel.L05_cf_facts

/-!
# Lemma L64: `F1_links`

Group: fam1. Uses: `F1_core` (L59_F1_core), `envOf_spec` (L01_envOf_spec), `envOf_bounds` (L04_envOf_bounds), `F1_total` (L57_F1_total), `cf_facts` (L05_cf_facts).
-/

namespace ExactGames.Skel

open Finset ExactGames

set_option maxHeartbeats 1000000 in
/-- Proposition 6.1, Indecomposability (l. 884–892), paper players shifted by one: `v({1,4}), v({2,4}), v({3,4}) = 1`, `v({4,r}) = m - 1`, `v({4,5}) = min(m-4, 2) > 0` (`m ≥ 5`), `v(T) = 7 < 8 = v(T ∪ {6})` for `T = {3,4,5,r}` (`m = 6`), and `v({4,5}) = 2 < 3 = v({4,5,j})` (`m ≥ 7`, `j ≥ 6`).

**Proof hint.** Lower bounds by `envOf_bounds` (`∀ j, c ≤ xs (F1.G m j) S`, `fin_cases j`, `cf_facts` to turn the sum into `∑ k ∈ K, F1.gen m j k`, then `simp [Finset.sum_insert, F1.gen, F1.g1, …]` with `omega` for the `if`s). Upper bounds by `(envOf_spec _ _).1 j` at the generator attaining the value (e.g. `g⁴ = φ` for `{4,5}` when `m ≥ 7`: value `2`; `g¹` or `g²` for the singleton-type bounds). Positivity of a pair: lower bound `≥ 1`. -/
theorem F1_links (m : ℕ) (hm : 4 ≤ m) :
    (∀ k < 3, 0 < F1.game m (cf (m + 1) {k, 3})) ∧ 0 < F1.game m (cf (m + 1) {m, 3}) ∧
    (5 ≤ m → 0 < F1.game m (cf (m + 1) {4, 3})) ∧
    (m = 6 → F1.game m (cf (m + 1) {2, 3, 4, 6}) < F1.game m (cf (m + 1) {5, 2, 3, 4, 6})) ∧
    (7 ≤ m → ∀ k, 5 ≤ k → k < m →
      F1.game m (cf (m + 1) {3, 4}) < F1.game m (cf (m + 1) {k, 3, 4})) := by
  have hm' : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hcf : ∀ K : Finset ℕ, (∀ k ∈ K, k < m + 1) → ∀ j : Fin 4,
      xs (F1.G m j) (cf (m + 1) K) = ∑ k ∈ K, F1.gen m j k := by
    intro K hK j
    have hmap : (cf (m + 1) K).map Fin.valEmbedding = K := by
      ext k
      simp only [cf, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.valEmbedding_apply]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact hi
      · intro hk
        exact ⟨⟨k, hK k hk⟩, hk, rfl⟩
    conv_rhs => rw [← hmap]
    rw [Finset.sum_map]
    rfl
  have hlower : ∀ (S : Finset ℕ), (∀ k ∈ S, k < m + 1) → ∀ c : ℝ,
      (∀ j : Fin 4, c ≤ ∑ k ∈ S, F1.gen m j k) → c ≤ F1.game m (cf (m + 1) S) := by
    intro S hS c h
    unfold F1.game envOf
    apply Finset.le_inf'
    intro j _
    show c ≤ xs (F1.G m j) (cf (m + 1) S)
    rw [hcf S hS j]
    exact h j
  have hupper : ∀ (S : Finset ℕ) (j : Fin 4), (∀ k ∈ S, k < m + 1) →
      F1.game m (cf (m + 1) S) ≤ ∑ k ∈ S, F1.gen m j k := by
    intro S j hS
    rw [← hcf S hS j]
    unfold F1.game envOf
    exact Finset.inf'_le (fun j' => xs (F1.G m j') (cf (m + 1) S)) (Finset.mem_univ j)
  have hpos : ∀ S : Finset ℕ, (∀ k ∈ S, k < m + 1) → (∀ j : Fin 4, (1 : ℝ) ≤ ∑ k ∈ S, F1.gen m j k) →
      0 < F1.game m (cf (m + 1) S) :=
    fun S hS h => lt_of_lt_of_le one_pos (hlower S hS 1 h)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    apply hpos
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      omega
    · intro j
      rw [Finset.sum_pair (by omega : k ≠ 3)]
      interval_cases k <;> fin_cases j <;> simp [F1.gen, F1.g1, F1.g2, F1.g3, F1.phi] <;>
        (try split_ifs) <;> first | linarith | (exfalso; omega)
  · apply hpos
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      omega
    · intro j
      rw [Finset.sum_pair (by omega : m ≠ 3)]
      fin_cases j <;> simp [F1.gen, F1.g1, F1.g2, F1.g3, F1.phi] <;>
        (try split_ifs) <;> first | linarith | (exfalso; omega)
  · intro h5
    have h5' : (5 : ℝ) ≤ m := by exact_mod_cast h5
    apply hpos
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      omega
    · intro j
      rw [Finset.sum_pair (by norm_num : (4 : ℕ) ≠ 3)]
      fin_cases j <;> simp [F1.gen, F1.g1, F1.g2, F1.g3, F1.phi] <;>
        (try split_ifs) <;> first | linarith | (exfalso; omega)
  · intro h6
    subst h6
    have h1 := hupper {2, 3, 4, 6} 3 (by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      omega)
    have h2 := hlower {5, 2, 3, 4, 6} (by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      omega) 8 (by
      intro j
      fin_cases j <;> norm_num [Finset.sum_insert, F1.gen, F1.g1, F1.g2, F1.g3, F1.phi])
    have hph : ∀ k, F1.gen 6 3 k = F1.phi 6 k := fun k => rfl
    have h3 : ∑ k ∈ ({2, 3, 4, 6} : Finset ℕ), F1.gen 6 3 k = 7 := by
      simp only [hph]
      norm_num [Finset.sum_insert, F1.phi]
    linarith
  · intro h7 k hk5 hkm
    have h7' : (7 : ℝ) ≤ m := by exact_mod_cast h7
    have hup : F1.game m (cf (m + 1) {3, 4}) ≤ 2 := by
      have h := hupper {3, 4} 3 (by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        omega)
      have hph : ∀ k, F1.gen m 3 k = F1.phi m k := fun k => rfl
      have e : ∑ x ∈ ({3, 4} : Finset ℕ), F1.gen m 3 x = 2 := by
        simp only [hph]
        rw [Finset.sum_pair (by norm_num : (3 : ℕ) ≠ 4)]
        simp [F1.phi, show (3 : ℕ) < m by omega, show (4 : ℕ) < m by omega,
          show (3 : ℕ) ≠ m by omega, show (4 : ℕ) ≠ m by omega]
        norm_num
      linarith
    have hlo : (3 : ℝ) ≤ F1.game m (cf (m + 1) {k, 3, 4}) := by
      apply hlower
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        omega
      · intro j
        rw [Finset.sum_insert (show k ∉ ({3, 4} : Finset ℕ) by simp; omega),
          Finset.sum_pair (by norm_num : (3 : ℕ) ≠ 4)]
        fin_cases j <;> simp [F1.gen, F1.g1, F1.g2, F1.g3, F1.phi] <;>
          (try split_ifs) <;> first | linarith | (exfalso; omega)
    linarith

end ExactGames.Skel
