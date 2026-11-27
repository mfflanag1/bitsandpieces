import ExactGamesLeximin.ExactGames.Skel.Defs

/-!
# Lemma L106: `FB_basic`

Group: famB. Uses: none.
-/

namespace ExactGames.Skel

open Finset ExactGames

/-- Proposition 7.6 (l. 1214–1216): nonnegative integral rows; every coordinate vanishes in one of them.

**Proof hint.** `fin_cases j`, `simp [FB.gen, FB.B0, …]`, `split_ifs`; zeros: `a` in `B₁`, `y₁` in `B₂`, `y₂` in `B₃`, `y_j` (`j ≥ 3`) in `B₁`, `f` in `B₂`, `g` in `B₁`. -/
private lemma ex_int_add {a b : ℝ} (ha : ∃ z : ℤ, a = z) (hb : ∃ z : ℤ, b = z) :
    ∃ z : ℤ, a + b = z := by
  obtain ⟨x, rfl⟩ := ha; obtain ⟨y, rfl⟩ := hb; exact ⟨x + y, by push_cast; rfl⟩
private lemma ex_int_sub {a b : ℝ} (ha : ∃ z : ℤ, a = z) (hb : ∃ z : ℤ, b = z) :
    ∃ z : ℤ, a - b = z := by
  obtain ⟨x, rfl⟩ := ha; obtain ⟨y, rfl⟩ := hb; exact ⟨x - y, by push_cast; rfl⟩
private lemma ex_int_ite (c : Prop) [Decidable c] {a b : ℝ} (ha : ∃ z : ℤ, a = z)
    (hb : ∃ z : ℤ, b = z) : ∃ z : ℤ, (if c then a else b) = z := by
  split_ifs
  · exact ha
  · exact hb
private lemma ex_z0 : ∃ z : ℤ, (0 : ℝ) = z := ⟨0, by norm_num⟩
private lemma ex_z1 : ∃ z : ℤ, (1 : ℝ) = z := ⟨1, by norm_num⟩
private lemma ex_q (q : ℕ) : ∃ z : ℤ, (q : ℝ) = z := ⟨q, by norm_num⟩
private lemma ex_qm1 (q : ℕ) : ∃ z : ℤ, (q : ℝ) - 1 = z := ⟨(q : ℤ) - 1, by push_cast; rfl⟩

theorem FB_basic (q : ℕ) (hq : 3 ≤ q) :
    (∀ j k, 0 ≤ FB.gen q j k) ∧ (∀ k < q + 3, ∃ j, FB.gen q j k = 0) ∧
      (∀ j k, ∃ z : ℤ, FB.gen q j k = z) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j k
    have hq1 : (3 : ℝ) ≤ q := by exact_mod_cast hq
    have hq0 : (0 : ℝ) ≤ (q : ℝ) - 1 := by
      have : (3 : ℝ) ≤ q := by exact_mod_cast hq
      linarith
    fin_cases j <;> simp only [FB.gen] <;> simp [FB.B0, FB.B1, FB.B2, FB.B3] <;>
      (try split_ifs) <;> first | (norm_num; done) | omega | (exfalso; omega) | linarith | (norm_num; linarith)
  · intro k hk
    by_cases h1 : k = 1 ∨ k = q + 1
    · refine ⟨2, ?_⟩
      show FB.B2 q k = 0
      unfold FB.B2; split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega
    by_cases h2 : k = 2
    · refine ⟨3, ?_⟩
      show FB.B3 q k = 0
      unfold FB.B3; split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega
    · refine ⟨1, ?_⟩
      show FB.B1 q k = 0
      unfold FB.B1; split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega
  · intro j k
    fin_cases j
    · show ∃ z : ℤ, FB.B0 q k = z
      unfold FB.B0
      repeat (first | exact ex_z0 | exact ex_z1 | exact ex_q q | exact ex_qm1 q | apply ex_int_ite | apply ex_int_add | apply ex_int_sub)
    · show ∃ z : ℤ, FB.B1 q k = z
      unfold FB.B1
      repeat (first | exact ex_z0 | exact ex_z1 | exact ex_q q | exact ex_qm1 q | apply ex_int_ite | apply ex_int_add | apply ex_int_sub)
    · show ∃ z : ℤ, FB.B2 q k = z
      unfold FB.B2
      repeat (first | exact ex_z0 | exact ex_z1 | exact ex_q q | exact ex_qm1 q | apply ex_int_ite | apply ex_int_add | apply ex_int_sub)
    · show ∃ z : ℤ, FB.B3 q k = z
      unfold FB.B3
      repeat (first | exact ex_z0 | exact ex_z1 | exact ex_q q | exact ex_qm1 q | apply ex_int_ite | apply ex_int_add | apply ex_int_sub)

end ExactGames.Skel
