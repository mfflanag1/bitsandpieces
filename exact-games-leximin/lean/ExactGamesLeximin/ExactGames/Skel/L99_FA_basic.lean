import ExactGamesLeximin.ExactGames.Skel.Defs

/-!
# Lemma L99: `FA_basic`

Group: famA. Uses: none.
-/

namespace ExactGames.Skel

open Finset ExactGames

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
private lemma ex_z2 : ∃ z : ℤ, (2 : ℝ) = z := ⟨2, by norm_num⟩
private lemma ex_z3 : ∃ z : ℤ, (3 : ℝ) = z := ⟨3, by norm_num⟩
private lemma ex_z4 : ∃ z : ℤ, (4 : ℝ) = z := ⟨4, by norm_num⟩

/-- Proposition 7.5 (l. 1173–1177): nonnegative integral rows; zeros: `x_i` in `A₃^i`, `y₁` and `f` in `A₁`, `y_j` (`j ≥ 2`) in `A₄^j`, `g` in `A₂`.

**Proof hint.** All entries are sums of `if … then c else 0` with `c ∈ {1, 2, 4}`. Zeros via `.inr ⟨k, _⟩` for `k < p` and for `p + 1 ≤ k < p + q`, `.inl 1` for `k = p, p + q`, `.inl 2` for `k = p + q + 1`. -/
theorem FA_basic (p q : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    (∀ j k, 0 ≤ FA.gen p q j k) ∧ (∀ k < p + q + 2, ∃ j, FA.gen p q j k = 0) ∧
      (∀ j k, ∃ z : ℤ, FA.gen p q j k = z) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (i | j) k
    · fin_cases i <;> simp [FA.gen, FA.A0, FA.A1, FA.A2, FA.pi, FA.sig, FA.sig'] <;>
        (try split_ifs) <;> norm_num
    · simp only [FA.gen]
      split_ifs <;> simp only [FA.A3, FA.A4, FA.A0, FA.pi, FA.sig] <;> (try split_ifs) <;> norm_num
  · intro k hk
    by_cases h1 : k < p
    · refine ⟨Sum.inr ⟨k, by omega⟩, ?_⟩
      simp [FA.gen, FA.A3, FA.sig, h1]
      split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega
    by_cases h2 : k = p
    · refine ⟨Sum.inl 1, ?_⟩
      rw [h2]
      simp [FA.gen, FA.A1, FA.pi, FA.sig]
      split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega
    by_cases h3 : k < p + q
    · refine ⟨Sum.inr ⟨k, by omega⟩, ?_⟩
      show (if k < p then FA.A3 p q k else if p + 1 ≤ k ∧ k < p + q then FA.A4 p q k else FA.A0 p q) k = 0
      rw [if_neg h1, if_pos (show p + 1 ≤ k ∧ k < p + q by omega)]
      simp only [FA.A4, FA.pi]
      split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega
    by_cases h4 : k = p + q
    · refine ⟨Sum.inl 1, ?_⟩
      rw [h4]
      simp [FA.gen, FA.A1, FA.pi, FA.sig]
      split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega
    · refine ⟨Sum.inl 2, ?_⟩
      have h5 : k = p + q + 1 := by omega
      rw [h5]
      simp [FA.gen, FA.A2, FA.pi, FA.sig']
      split_ifs <;> first | (norm_num; done) | (exfalso; omega) | omega
  · rintro (i | j) k
    · fin_cases i <;> simp [FA.gen, FA.A0, FA.A1, FA.A2, FA.pi, FA.sig, FA.sig'] <;>
        repeat (first | apply ex_int_add | apply ex_int_sub | apply ex_int_ite | exact ex_z0 | exact ex_z1 | exact ex_z2 | exact ex_z3 | exact ex_z4)
    · simp only [FA.gen]
      split_ifs <;> simp only [FA.A3, FA.A4, FA.A0, FA.pi, FA.sig] <;>
        repeat (first | apply ex_int_add | apply ex_int_sub | apply ex_int_ite | exact ex_z0 | exact ex_z1 | exact ex_z2 | exact ex_z3 | exact ex_z4)

end ExactGames.Skel
