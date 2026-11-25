import GoldbachFormal.Dyadic.Defs

/-!
# The two-row construction (SEED_THEOREM Lemma 2), pure algebra

Let `k ≥ 3`, `N = 2 ^ k`, and let `p, s, b, d, U, V` be naturals with `d < b`,
`b - d ≡ 2 (mod 4)`, `d ∣ s`, `b ∣ V ^ 2`, `V` odd, `V ^ 2 = p s U ^ 2 + 2 N` and
`b · p s U ^ 2 < d · V ^ 2`. Put `A = (b - d) / 2`, `c = V ^ 2 / b`, `a₁ = s U ^ 2 / d` and
`B = (c - p s U ^ 2 / d) / 2`. Then `A, B` are odd and positive and
`N = p a₁ A + b B = c A + d B`, with odd summands whose product is `p s (U V A B) ^ 2`.
Hence every `h` admissible at `2 ^ k` has `h p = h s`. (Oddness of `U`, `p`, `s` is implied by
the hypotheses; `d < b` is kept to match the source although `(b - d) % 4 = 2` implies it.)

Only the algebra is formalised here. The existence of suitable `U, V` (SEED_THEOREM Lemmas 3–4,
Pell units and equidistribution over primes) is NOT formalised; `two_row` takes `U, V` as
hypotheses.
-/

namespace DyadicSign

theorem mod4_key : ∀ b c d X : ZMod 4, b * c = 1 → d * X = 1 → b = d + 2 → c = X + 2 := by
  decide

theorem sq_mod_four {V : ℕ} (hV : Odd V) : V * V % 4 = 1 := by
  have : V % 4 = 1 ∨ V % 4 = 3 := by have := Nat.odd_iff.mp hV; omega
  rw [Nat.mul_mod]; rcases this with e | e <;> rw [e]

theorem natCast_zmod4 {a r : ℕ} (h : a % 4 = r) : (a : ZMod 4) = r := by
  rw [← h, ZMod.natCast_mod]

/-- The explicit pair of rows of Lemma 2. -/
theorem two_row_rows {k p s b d U V : ℕ} (hk : 3 ≤ k) (hdb : d < b) (hbd4 : (b - d) % 4 = 2)
    (hds : d ∣ s) (hbV : b ∣ V * V) (hV : Odd V)
    (hpell : V * V = p * s * (U * U) + 2 * 2 ^ k) (hpos : b * (p * s * (U * U)) < d * (V * V)) :
    ∃ a₁ A B c : ℕ, Odd (p * a₁ * A) ∧ Odd (b * B) ∧ Odd (c * A) ∧ Odd (d * B) ∧
      p * a₁ * A + b * B = 2 ^ k ∧ c * A + d * B = 2 ^ k ∧
      (p * a₁ * A) * (b * B) * ((c * A) * (d * B)) = p * s * ((U * V * A * B) * (U * V * A * B)) := by
  obtain ⟨c, hc⟩ := hbV
  obtain ⟨s', hs'⟩ := hds
  subst hs'
  set X := p * s' * (U * U) with hX
  have hdX : p * (d * s') * (U * U) = d * X := by rw [hX]; ring
  rw [hdX] at hpell hpos
  -- A
  obtain ⟨A, hA, hAodd⟩ : ∃ A, b = d + 2 * A ∧ Odd A :=
    ⟨(b - d) / 2, by omega, Nat.odd_iff.mpr (by omega)⟩
  -- parity facts
  have hVV := sq_mod_four hV
  have hk2 : 2 * 2 ^ k % 4 = 0 := by
    obtain ⟨t, ht⟩ : ∃ t, 2 ^ k = 2 * t := ⟨2 ^ (k - 1), by rw [← pow_succ']; congr 1; omega⟩
    rw [ht]; omega
  have hbc : b * c % 4 = 1 := by rw [← hc]; exact hVV
  have hdXm : d * X % 4 = 1 := by
    have : V * V % 4 = (d * X + 2 * 2 ^ k) % 4 := by rw [hpell]
    rw [Nat.add_mod, hk2] at this; omega
  have hb2 : (b : ZMod 4) = d + 2 := by
    rw [hA]; push_cast
    have : (A : ZMod 4) = 1 ∨ (A : ZMod 4) = 3 := by
      have := Nat.odd_iff.mp hAodd
      rcases (by omega : A % 4 = 1 ∨ A % 4 = 3) with e | e
      · left; exact natCast_zmod4 e
      · right; exact natCast_zmod4 e
    have h2A : (2 : ZMod 4) * A = 2 := by rcases this with e | e <;> rw [e] <;> decide
    rw [h2A]
  have hcX : (c : ZMod 4) = X + 2 := by
    have h1 : (b : ZMod 4) * c = 1 := by have := natCast_zmod4 hbc; push_cast at this; exact this
    have h2 : (d : ZMod 4) * X = 1 := by have := natCast_zmod4 hdXm; push_cast at this; exact this
    exact mod4_key _ _ _ _ h1 h2 hb2
  have hcX' : c % 4 = (X + 2) % 4 := by
    have := (ZMod.natCast_eq_natCast_iff' c (X + 2) 4).mp (by push_cast; exact hcX)
    exact this
  -- positivity of B
  have hd0 : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · subst h0; simp at hdXm
    · exact h0
  have hXc : X < c := by
    have : b * (d * X) < b * (d * c) := by
      calc b * (d * X) < d * (V * V) := hpos
        _ = b * (d * c) := by rw [hc]; ring
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_left this)
  obtain ⟨B, hB, hBodd⟩ : ∃ B, c = X + 2 * B ∧ Odd B :=
    ⟨(c - X) / 2, by omega, Nat.odd_iff.mpr (by omega)⟩
  -- oddness of the factors
  have hbcodd : Odd (b * c) := by rw [← hc]; exact hV.mul hV
  have hdXodd : Odd (d * X) := Nat.odd_iff.mpr (by omega)
  have hbodd := (Nat.odd_mul.mp hbcodd).1
  have hcodd := (Nat.odd_mul.mp hbcodd).2
  have hdodd := (Nat.odd_mul.mp hdXodd).1
  have hXodd := (Nat.odd_mul.mp hdXodd).2
  refine ⟨s' * (U * U), A, B, c, ?_, hbodd.mul hBodd, hcodd.mul hAodd, hdodd.mul hBodd, ?_, ?_, ?_⟩
  · have : p * (s' * (U * U)) * A = X * A := by rw [hX]; ring
    rw [this]; exact hXodd.mul hAodd
  · -- 2 (p a₁ A + b B) = 2 N
    have key : b * c = d * X + 2 * 2 ^ k := by rw [← hc, hpell]
    rw [hA, hB] at key
    have : p * (s' * (U * U)) * A = X * A := by rw [hX]; ring
    rw [this, hA]
    nlinarith [key]
  · have key : b * c = d * X + 2 * 2 ^ k := by rw [← hc, hpell]
    rw [hA, hB] at key
    rw [hB]
    nlinarith [key]
  · have : p * (s' * (U * U)) * A * (b * B) * (c * A * (d * B)) =
        p * (d * s') * (U * U) * (b * c) * (A * A) * (B * B) := by ring
    rw [this, ← hc]; ring

/-- **Lemma 2 (two rows).** Under the hypotheses of `two_row_rows`, every `h` admissible at
`2 ^ k` satisfies `h p = h s`. -/
theorem two_row {k p s b d U V : ℕ} (hk : 3 ≤ k) (hdb : d < b) (hbd4 : (b - d) % 4 = 2)
    (hds : d ∣ s) (hbV : b ∣ V * V) (hV : Odd V)
    (hpell : V * V = p * s * (U * U) + 2 * 2 ^ k) (hpos : b * (p * s * (U * U)) < d * (V * V))
    {h : ℕ → ℤ} (H : Admissible k h) : h p = h s := by
  obtain ⟨a₁, A, B, c, h1, h2, h3, h4, e1, e2, eprod⟩ :=
    two_row_rows hk hdb hbd4 hds hbV hV hpell hpos
  have hps : Odd (p * s * (U * U)) := by
    have : Odd (V * V) := hV.mul hV
    rw [hpell] at this
    exact (Nat.odd_add.mp this).mpr (by exact even_two_mul _)
  have hp := (Nat.odd_mul.mp (Nat.odd_mul.mp hps).1).1
  have hs := (Nat.odd_mul.mp (Nat.odd_mul.mp hps).1).2
  have hU : Odd U := (Nat.odd_mul.mp (Nat.odd_mul.mp hps).2).1
  have hW : Odd (U * V * A * B) := by
    have hA := (Nat.odd_mul.mp h3).2
    have hB := (Nat.odd_mul.mp h2).2
    exact ((hU.mul hV).mul hA).mul hB
  have r1 : h (p * a₁ * A) = h (b * B) := by
    have := H.refl _ h1 (by have := h2.pos; omega)
    rwa [show 2 ^ k - p * a₁ * A = b * B by omega] at this
  have r2 : h (c * A) = h (d * B) := by
    have := H.refl _ h3 (by have := h4.pos; omega)
    rwa [show 2 ^ k - c * A = d * B by omega] at this
  have q1 : h ((p * a₁ * A) * (b * B)) = 1 := by
    rw [H.mul _ _ h1 h2, r1]; exact H.sq_eq_one h2
  have q2 : h ((c * A) * (d * B)) = 1 := by
    rw [H.mul _ _ h3 h4, r2]; exact H.sq_eq_one h4
  have q : h ((p * a₁ * A) * (b * B) * ((c * A) * (d * B))) = 1 := by
    rw [H.mul _ _ (h1.mul h2) (h3.mul h4), q1, q2]; norm_num
  rw [eprod, H.mul_sq (hp.mul hs) hW, H.mul _ _ hp hs] at q
  exact H.toOddSign.eq_of_mul_eq_one hs q

end DyadicSign
