import ExactGamesLeximin.ExactGames.Skel.Defs

/-!
# Lemma L86: `F3_basic`

Group: fam3. Uses: none.
-/

namespace ExactGames.Skel

open Finset ExactGames

private lemma add_int {x y : ℝ} (hx : ∃ z : ℤ, x = z) (hy : ∃ z : ℤ, y = z) : ∃ z : ℤ, x + y = z := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a + b, by push_cast; ring⟩

private lemma sub_int {x y : ℝ} (hx : ∃ z : ℤ, x = z) (hy : ∃ z : ℤ, y = z) : ∃ z : ℤ, x - y = z := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a - b, by push_cast; ring⟩

private lemma ite_int (p : Prop) [Decidable p] (c : ℝ) (hc : ∃ z : ℤ, c = z) :
    ∃ z : ℤ, (if p then c else 0) = z := by
  by_cases hp : p
  · simpa [hp] using hc
  · exact ⟨0, by simp [hp]⟩

private lemma cint (h : ℕ) (c : ℝ) : (∃ z : ℤ, c = z) ∨ True → True := fun _ => trivial

private lemma phi_int (m h k : ℕ) : ∃ z : ℤ, F3.phi m h k = z := by
  unfold F3.phi
  refine add_int (add_int (add_int ?_ ?_) ?_) ?_ <;>
    exact ite_int _ _ (by first | (refine ⟨1, ?_⟩; norm_num; done) | (refine ⟨2, ?_⟩; norm_num; done) | (refine ⟨3, ?_⟩; norm_num; done) | (refine ⟨4, ?_⟩; norm_num; done) | (refine ⟨5, ?_⟩; norm_num; done) | (refine ⟨3 * (h : ℤ) + 4, ?_⟩; push_cast; ring_nf; done))

private lemma phi_nonneg (m h k : ℕ) : 0 ≤ F3.phi m h k := by
  unfold F3.phi; split_ifs <;> norm_num

private lemma phi_Q (m h k : ℕ) (hk : k ∈ F3.Q m) : 1 ≤ F3.phi m h k := by
  have h1 : 3 ≤ k := by simp only [F3.Q, Finset.mem_Ico] at hk; omega
  have h2 : k < m := by simp only [F3.Q, Finset.mem_Ico] at hk; omega
  have h3 : k ∉ F3.H m h := by simp only [F3.H, Finset.mem_Ico]; omega
  unfold F3.phi
  simp [hk, h3, show ¬ k < 2 by omega, show k ≠ 2 by omega]

/-- Proposition 6.3 (l. 972–974): nonnegative integral generators, every coordinate vanishing in one of them.

**Proof hint.** Entries are sums of nonnegative integer `if`s, except `q^j = φ + e₀ - e_j` (`φ_j = 1` for `j ∈ Q`). Zeros: `𝖼` vanishes at `p₁, p₂, p₃` and on `H ∖ {r_h}`, `𝖺` at `r_h`, and `j ∈ Q` in `q^j` (`.inr ⟨j, _⟩`). -/
theorem F3_basic (m h : ℕ) (hm : 3 ≤ m) (hh : 2 ≤ h) :
    (∀ j k, 0 ≤ F3.gen m h j k) ∧ (∀ k < m + h, ∃ j, F3.gen m h j k = 0) ∧
      (∀ j k, ∃ z : ℤ, F3.gen m h j k = z) := by
  have hphi := phi_nonneg m h
  refine ⟨?_, ?_, ?_⟩
  · intro j k
    rcases j with a | j
    · fin_cases a
      · show 0 ≤ F3.a m h k; unfold F3.a; split_ifs <;> norm_num
      · show 0 ≤ F3.b m h k; unfold F3.b; split_ifs <;> norm_num
      · show 0 ≤ F3.c m h k; unfold F3.c; split_ifs <;> positivity
      · exact phi_nonneg m h k
    · by_cases hj : j.val ∈ F3.Q m
      · simp only [F3.gen, hj, if_true]
        unfold F3.q
        by_cases hk : k = j.val
        · subst hk
          have := phi_Q m h j.val hj
          split_ifs <;> linarith
        · have := phi_nonneg m h k
          simp only [hk, if_false]; split_ifs <;> linarith
      · simp only [F3.gen, hj, if_false]; exact phi_nonneg m h k
  · intro k hk
    by_cases hQ : k ∈ F3.Q m
    · refine ⟨Sum.inr ⟨k, hk⟩, ?_⟩
      simp only [F3.gen, hQ, if_true, F3.q]
      have h1 : 3 ≤ k := by simp only [F3.Q, Finset.mem_Ico] at hQ; omega
      have h2 : k < m := by simp only [F3.Q, Finset.mem_Ico] at hQ; omega
      have h3 : k ∉ F3.H m h := by simp only [F3.H, Finset.mem_Ico]; omega
      unfold F3.phi
      simp [hQ, h3, show ¬ k < 2 by omega, show k ≠ 2 by omega, show k ≠ 0 by omega]
    · by_cases hlast : k = m + h - 1
      · refine ⟨Sum.inl 0, ?_⟩
        simp only [F3.gen]
        simp only [Matrix.cons_val_zero]
        unfold F3.a
        have hQ' : k ∉ F3.Q m := hQ
        simp [hQ', show k ≠ 0 by omega, show k ≠ 2 by omega, show k ≠ m by omega,
          show ¬ (m < k ∧ k < m + h - 1) by omega]
      · refine ⟨Sum.inl 2, ?_⟩
        simp only [F3.gen]
        simp only [Matrix.cons_val_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        unfold F3.c
        simp [hQ, hlast]
  · intro j k
    rcases j with a | j
    · fin_cases a
      · show ∃ z : ℤ, F3.a m h k = z; unfold F3.a
        refine add_int (add_int (add_int (add_int ?_ ?_) ?_) ?_) ?_ <;>
          exact ite_int _ _ (by first | (refine ⟨1, ?_⟩; norm_num; done) | (refine ⟨2, ?_⟩; norm_num; done) | (refine ⟨3, ?_⟩; norm_num; done) | (refine ⟨4, ?_⟩; norm_num; done) | (refine ⟨5, ?_⟩; norm_num; done) | (refine ⟨3 * (h : ℤ) + 4, ?_⟩; push_cast; ring_nf; done))
      · show ∃ z : ℤ, F3.b m h k = z; unfold F3.b
        refine add_int (add_int (add_int (add_int ?_ ?_) ?_) ?_) ?_ <;>
          exact ite_int _ _ (by first | (refine ⟨1, ?_⟩; norm_num; done) | (refine ⟨2, ?_⟩; norm_num; done) | (refine ⟨3, ?_⟩; norm_num; done) | (refine ⟨4, ?_⟩; norm_num; done) | (refine ⟨5, ?_⟩; norm_num; done) | (refine ⟨3 * (h : ℤ) + 4, ?_⟩; push_cast; ring_nf; done))
      · show ∃ z : ℤ, F3.c m h k = z; unfold F3.c
        refine add_int ?_ ?_ <;>
          exact ite_int _ _ (by first | (refine ⟨1, ?_⟩; norm_num; done) | (refine ⟨2, ?_⟩; norm_num; done) | (refine ⟨3, ?_⟩; norm_num; done) | (refine ⟨4, ?_⟩; norm_num; done) | (refine ⟨5, ?_⟩; norm_num; done) | (refine ⟨3 * (h : ℤ) + 4, ?_⟩; push_cast; ring_nf; done))
      · exact phi_int m h k
    · by_cases hj : j.val ∈ F3.Q m
      · simp only [F3.gen, hj, if_true]; unfold F3.q
        exact sub_int (add_int (phi_int m h k) (ite_int _ _ ⟨1, by norm_num⟩)) (ite_int _ _ ⟨1, by norm_num⟩)
      · simp only [F3.gen, hj, if_false]; exact phi_int m h k

end ExactGames.Skel
