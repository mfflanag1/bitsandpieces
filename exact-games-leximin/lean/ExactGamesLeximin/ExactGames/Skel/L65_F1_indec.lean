import ExactGamesLeximin.ExactGames.Skel.Defs
import ExactGamesLeximin.ExactGames.Skel.L64_F1_links
import ExactGamesLeximin.ExactGames.Skel.L59_F1_core
import ExactGamesLeximin.ExactGames.Skel.L09_indec_of_anchor
import ExactGamesLeximin.ExactGames.Skel.L10_link_ext
import ExactGamesLeximin.ExactGames.Skel.L06_cf_set_facts

/-!
# Lemma L65: `F1_indec`

Group: fam1. Uses: `F1_links` (L64_F1_links), `F1_core` (L59_F1_core), `indec_of_anchor` (L09_indec_of_anchor), `link_ext` (L10_link_ext), `cf_set_facts` (L06_cf_set_facts).
-/

namespace ExactGames.Skel

open Finset ExactGames

set_option maxHeartbeats 1000000 in
set_option maxHeartbeats 1000000 in
/-- **Proposition 6.1**: `v` is indecomposable (l. 884–892).

**Proof hint.** `indec_of_anchor ⟨3, _⟩`. Given `A ∋ 3` with `hadd`, show every `i ∈ A` by cases on `k = i.val`: `k < 3`, `k = m`, `k = 4` (`m ≥ 5`): `link_ext` with `T = cf (m+1) {3} = {⟨3,_⟩}` (`v T = 0`, zero-normalized) and `insert i T = cf (m+1) {k, 3}` (`cf_set_facts`). Then `m ≤ 5`: done. `m = 6`, `k = 5`: `T = cf {2,3,4,6} ⊆ A`. `m ≥ 7`, `5 ≤ k < m`: `T = cf {3, 4} ⊆ A`. Use `F1_links` for every inequality. -/
theorem F1_indec (m : ℕ) (hm : 4 ≤ m) : ¬ Decomposable (F1.game m) := by
  have hlinks : (∀ k < 3, 0 < F1.game m (cf (m + 1) {k, 3})) ∧ 0 < F1.game m (cf (m + 1) {m, 3}) ∧
      (5 ≤ m → 0 < F1.game m (cf (m + 1) {4, 3})) ∧
      (m = 6 → F1.game m (cf (m + 1) {2, 3, 4, 6}) < F1.game m (cf (m + 1) {5, 2, 3, 4, 6})) ∧
      (7 ≤ m → ∀ k, 5 ≤ k → k < m → F1.game m (cf (m + 1) {3, 4}) < F1.game m (cf (m + 1) {k, 3, 4})) := by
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
  obtain ⟨hl1, hl2, hl3, hl4, hl5⟩ := hlinks
  have hZ : ZeroNormalized (F1.game m) := by
    intro i
    obtain ⟨j, hj⟩ := hB.2.1 i.val (by have := i.isLt; omega)
    apply le_antisymm
    · unfold F1.game envOf
      refine (Finset.inf'_le (fun j' => xs (F1.G m j') {i}) (Finset.mem_univ j)).trans (le_of_eq ?_)
      simp only [xs, Finset.sum_singleton]
      exact hj
    · unfold F1.game envOf
      apply Finset.le_inf'
      intro j' _
      simp only [xs, Finset.sum_singleton]
      exact hB.1 j' i.val
  obtain ⟨z, hz3⟩ : ∃ z : Fin (m + 1), z.val = 3 := ⟨⟨3, by omega⟩, rfl⟩
  have key : ∀ A : Finset (Fin (m + 1)),
      (∀ S, F1.game m S = F1.game m (S ∩ A) + F1.game m (S ∩ Aᶜ)) → z ∈ A → ∀ j, j ∈ A := by
    intro A hadd h3
    have hext : ∀ (T : Finset (Fin (m + 1))) (j : Fin (m + 1)), T ⊆ A → j ∉ T →
        F1.game m T < F1.game m (insert j T) → j ∈ A := by
      intro T j hTA hjT hlt
      by_contra hjA
      have hI1 : insert j T ∩ A = T := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hx, hxA⟩
          · exact absurd hxA hjA
          · exact hx
        · intro hx
          exact ⟨Or.inr hx, hTA hx⟩
      have hI2 : insert j T ∩ Aᶜ = {j} := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_compl, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | hx, hxA⟩
          · rfl
          · exact absurd (hTA hx) hxA
        · rintro rfl
          exact ⟨Or.inl rfl, hjA⟩
      have h3' := hadd (insert j T)
      rw [hI1, hI2, hZ j, add_zero] at h3'
      linarith
    have hpair : ∀ (i j : Fin (m + 1)), i ∈ A → i ≠ j → 0 < F1.game m {i, j} → j ∈ A := by
      intro i j hi hij hpos
      apply hext {i} j (Finset.singleton_subset_iff.mpr hi) (fun h => hij (Finset.mem_singleton.mp h).symm)
      rw [hZ i, Finset.pair_comm j i]
      exact hpos
    have hpos_pair : ∀ i : Fin (m + 1), i.val ≠ 3 → 0 < F1.game m (cf (m + 1) {i.val, 3}) → i ∈ A := by
      intro i hi3 hpos
      apply hpair z i h3 (fun h => hi3 (by rw [← h]; exact hz3))
      have hset : ({z, i} : Finset (Fin (m + 1))) = cf (m + 1) {i.val, 3} := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_singleton, cf, Finset.mem_filter, Finset.mem_univ,
          true_and, Fin.ext_iff, hz3]
        omega
      rw [hset]
      exact hpos
    have hmemA : ∀ x : Fin (m + 1), (x.val < 3 ∨ x.val = 3 ∨ (x.val = 4 ∧ 5 ≤ m) ∨ x.val = m) → x ∈ A := by
      intro x hx
      rcases hx with h | h | ⟨h4, h5⟩ | hm'
      · exact hpos_pair x (by omega) (hl1 x.val h)
      · have hxz : x = z := Fin.ext (by rw [hz3]; exact h)
        rw [hxz]
        exact h3
      · exact hpos_pair x (by omega) (by rw [h4]; exact hl3 h5)
      · exact hpos_pair x (by omega) (by rw [hm']; exact hl2)
    intro j
    rcases (show j.val < 3 ∨ j.val = 3 ∨ (j.val = 4 ∧ 5 ≤ m) ∨ j.val = m ∨ (m = 6 ∧ j.val = 5) ∨
        (7 ≤ m ∧ 5 ≤ j.val ∧ j.val < m) by have := j.isLt; omega)
      with h | h | ⟨h4, h5⟩ | h | ⟨h6, h5⟩ | ⟨h7, h5, h5'⟩
    · exact hmemA j (Or.inl h)
    · exact hmemA j (Or.inr (Or.inl h))
    · exact hmemA j (Or.inr (Or.inr (Or.inl ⟨h4, h5⟩)))
    · exact hmemA j (Or.inr (Or.inr (Or.inr h)))
    · have hTA : cf (m + 1) {2, 3, 4, 6} ⊆ A := by
        intro x hx
        simp only [cf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton] at hx
        exact hmemA x (by omega)
      have hjT : j ∉ cf (m + 1) {2, 3, 4, 6} := by
        simp only [cf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        omega
      have hins : insert j (cf (m + 1) {2, 3, 4, 6}) = cf (m + 1) {5, 2, 3, 4, 6} := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_singleton, cf, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff] <;> omega
      exact hext _ j hTA hjT (by rw [hins]; exact hl4 h6)
    · have hTA : cf (m + 1) {3, 4} ⊆ A := by
        intro x hx
        simp only [cf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton] at hx
        exact hmemA x (by omega)
      have hjT : j ∉ cf (m + 1) {3, 4} := by
        simp only [cf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        omega
      have hins : insert j (cf (m + 1) {3, 4}) = cf (m + 1) {j.val, 3, 4} := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_singleton, cf, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff] <;> omega
      exact hext _ j hTA hjT (by rw [hins]; exact hl5 h7 j.val h5 h5')
  rintro ⟨N1, ⟨b, hb⟩, ⟨c, hc⟩, hadd⟩
  by_cases ha : z ∈ N1
  · exact (Finset.mem_compl.mp hc) (key N1 hadd ha c)
  · have hadd' : ∀ S, F1.game m S = F1.game m (S ∩ N1ᶜ) + F1.game m (S ∩ N1ᶜᶜ) := by
      intro S
      rw [compl_compl, add_comm]
      exact hadd S
    exact (Finset.mem_compl.mp (key N1ᶜ hadd' (Finset.mem_compl.mpr ha) b)) hb

end ExactGames.Skel
