import Mathlib

/-!
# Exact Elementary Proof of the Remark 1.5 Counterexample (`N ≡ 2 (mod 8)`)

This module formalizes Remark 1.5 of `paper/smooth_shifted_liouville_bilinear.pdf`,
proving why the coprimality restriction `(b₁, N) = 1` is strictly necessary in
any Siegel--Walfisz `(A2)` extension of Proposition 4.1 or Theorem 2:

For any `N ≡ 2 (mod 8)`, take `α(a₁) = χ₄(a₁)` and `β₁(b₁) = χ₄(b₁/2) · 1_{2 ∣ b₁}`:
1. `β₁` cancels identically on every complete arithmetic progression modulo `k`
   with `(r, k) = 1` and coprimality `(n, d) = 1` (vanishing termwise when `2 ∣ k`
   or `2 ∣ d`, and flipping sign under the period-preserving involution
   `n ↦ n + 4 k d` when `k, d` are odd).
2. Yet whenever `8 ∣ a₂` and `a₁ b₁ + a₂ b₂ = N`, every odd `a₁` and even `b₁`
   satisfies `α(a₁) β₁(b₁) = χ₄(N / 2) = +1` identically (and all other solutions
   contribute `0`), creating a constant-sign `Ω(N)` bias against the reduced-class
   main term.
3. Imposing `(b₁, N) = 1` forces `g₂ = 1` identically in `g = (a₂, N) = g₁ g₂`
   (eliminating the counterexample for all even `N`).
-/

namespace SmoothShiftedBilinear.ParityCounterexample

/-- The primitive non-principal Dirichlet character `χ₄` modulo `4`. -/
def chi4 (n : ℤ) : ℤ :=
  if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0

/-- Sequence `α(a₁) = χ₄(a₁)` from Remark 1.5. -/
def alphaSeq (a₁ : ℤ) : ℤ := chi4 a₁

/-- Sequence `β₁(b₁) = χ₄(b₁ / 2) · 1_{2 ∣ b₁}` from Remark 1.5. -/
def beta1Seq (b₁ : ℤ) : ℤ :=
  if 2 ∣ b₁ then chi4 (b₁ / 2) else 0

theorem chi4_eq_of_mod_eq {x y : ℤ} (h : x % 4 = y % 4) : chi4 x = chi4 y := by
  unfold chi4
  rw [h]

theorem chi4_periodic (n k : ℤ) : chi4 (n + 4 * k) = chi4 n := by
  apply chi4_eq_of_mod_eq
  omega

theorem chi4_add_two (n : ℤ) : chi4 (n + 2) = -chi4 n := by
  unfold chi4
  have h : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases h with h | h | h | h <;>
    (have h2 : (n + 2) % 4 = (n % 4 + 2) % 4 := by omega) <;>
    simp [h, h2]

/-- `χ₄` is completely multiplicative on `ℤ`. -/
theorem chi4_mul (x y : ℤ) : chi4 (x * y) = chi4 x * chi4 y := by
  have hx : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  have hy : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3 := by omega
  have hmul : (x * y) % 4 = ((x % 4) * (y % 4)) % 4 := by
    rw [Int.mul_emod]
  unfold chi4
  rw [hmul]
  rcases hx with hx | hx | hx | hx <;> rcases hy with hy | hy | hy | hy <;>
    simp [hx, hy]

/-- **Main Remark 1.5 Constant-Sign Bias Identity:**
For any `N ≡ 2 (mod 8)`, odd `a₁`, even `b₁`, and `8 ∣ a₂` solving `a₁ b₁ + a₂ b₂ = N`,
we have `α(a₁) β₁(b₁) = χ₄(N / 2) = +1` identically. -/
theorem remark15_bias_eq_one {N a₁ b₁ a₂ b₂ : ℤ}
    (hN : N % 8 = 2) (ha1 : a₁ % 2 = 1) (hb1 : 2 ∣ b₁) (ha2 : 8 ∣ a₂)
    (heq : a₁ * b₁ + a₂ * b₂ = N) :
    alphaSeq a₁ * beta1Seq b₁ = chi4 (N / 2) ∧ chi4 (N / 2) = 1 := by
  have _ := ha1
  rcases hb1 with ⟨b₁', rfl⟩
  rcases ha2 with ⟨a₂', rfl⟩
  have hdiv : (2 * b₁') / 2 = b₁' := by omega
  have hN2 : (a₁ * b₁') % 4 = (N / 2) % 4 := by
    have h2 : 2 * (a₁ * b₁') + 8 * (a₂' * b₂) = N := by linarith
    omega
  have hN2_mod : (N / 2) % 4 = 1 := by omega
  have hchiN : chi4 (N / 2) = 1 := by
    unfold chi4
    simp [hN2_mod]
  refine ⟨?_, hchiN⟩
  unfold alphaSeq beta1Seq
  rw [if_pos ⟨b₁', rfl⟩, hdiv, ← chi4_mul]
  exact chi4_eq_of_mod_eq hN2

/-- Even without pre-restricting the parity of `a₁` or `b₁`, every solution to
`a₁ b₁ + a₂ b₂ = N` with `N ≡ 2 (mod 8)` and `8 ∣ a₂` has `α(a₁) β₁(b₁) ∈ {0, 1}`,
so zero sign cancellation ever occurs across `8 ∣ a₂`. -/
theorem remark15_product_nonneg_on_eight_dvd {N a₁ b₁ a₂ b₂ : ℤ}
    (hN : N % 8 = 2) (ha2 : 8 ∣ a₂) (heq : a₁ * b₁ + a₂ * b₂ = N) :
    (alphaSeq a₁ * beta1Seq b₁ = 1 ∨ alphaSeq a₁ * beta1Seq b₁ = 0) ∧
    0 ≤ alphaSeq a₁ * beta1Seq b₁ := by
  by_cases ha1 : a₁ % 2 = 1
  · have hb1 : 2 ∣ b₁ := by
      rcases ha2 with ⟨a₂', rfl⟩
      have hprod_eq : a₁ * b₁ = N - 8 * (a₂' * b₂) := by linarith
      have hprod : (a₁ * b₁) % 2 = 0 := by omega
      have hb1_mod : b₁ % 2 = 0 := by
        have hmul : (a₁ * b₁) % 2 = ((a₁ % 2) * (b₁ % 2)) % 2 := Int.mul_emod a₁ b₁ 2
        rw [ha1, one_mul, Int.emod_emod] at hmul
        omega
      exact Int.dvd_of_emod_eq_zero hb1_mod
    have h1 := remark15_bias_eq_one hN ha1 hb1 ha2 heq
    have hval : alphaSeq a₁ * beta1Seq b₁ = 1 := h1.1.trans h1.2
    exact ⟨Or.inl hval, by omega⟩
  · have ha1_even : a₁ % 4 = 0 ∨ a₁ % 4 = 2 := by omega
    have halpha0 : alphaSeq a₁ = 0 := by
      unfold alphaSeq chi4
      rcases ha1_even with h | h <;> simp [h]
    have hval : alphaSeq a₁ * beta1Seq b₁ = 0 := by simp [halpha0]
    exact ⟨Or.inr hval, by omega⟩

/-- For any even modulus `k` and reduced residue `r` (`r` odd), `β₁(n) = 0` identically
on the progression `n ≡ r (mod k)`. -/
theorem remark15_beta1_even_mod_zero {k r n : ℤ}
    (hk : 2 ∣ k) (hr : r % 2 = 1) (hn : n % k = r % k) :
    beta1Seq n = 0 := by
  rcases hk with ⟨k', rfl⟩
  have hodd : ¬ (2 ∣ n) := by
    intro ⟨m, hm⟩
    have hdiv : 2 ∣ (n - r) := by
      have hkd : (2 * k') ∣ (n - r) := by
        exact Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, hn, sub_self, Int.zero_emod])
      exact dvd_trans ⟨k', rfl⟩ hkd
    rcases hdiv with ⟨t, ht⟩
    omega
  unfold beta1Seq
  exact if_neg hodd

/-- For any odd `k` and odd `d : ℕ`, shifting `n ↦ n + 4 k d` preserves both
the progression modulo `k` and `gcd(n, d)`, while flipping `β₁` to `-β₁`. -/
theorem remark15_beta1_odd_period_involution {k n : ℤ} {d : ℕ}
    (hk : k % 2 = 1) (hd : d % 2 = 1) :
    (n + 4 * k * (d : ℤ)) % k = n % k ∧
    Int.gcd (n + 4 * k * (d : ℤ)) d = Int.gcd n d ∧
    beta1Seq (n + 4 * k * (d : ℤ)) = -beta1Seq n := by
  have hmod : (n + 4 * k * (d : ℤ)) % k = n % k := by
    have hmul : 4 * k * (d : ℤ) = k * (4 * (d : ℤ)) := by ring
    rw [hmul, Int.add_mul_emod_self_left]
  have hgcd : Int.gcd (n + 4 * k * (d : ℤ)) d = Int.gcd n d := by
    apply Nat.dvd_antisymm
    · apply Nat.dvd_gcd
      · have h1 : ((Int.gcd (n + 4 * k * (d : ℤ)) d : ℕ) : ℤ) ∣ (n + 4 * k * (d : ℤ)) :=
          Int.gcd_dvd_left _ _
        have h2 : ((Int.gcd (n + 4 * k * (d : ℤ)) d : ℕ) : ℤ) ∣ (d : ℤ) :=
          Int.gcd_dvd_right _ _
        have h3 : ((Int.gcd (n + 4 * k * (d : ℤ)) d : ℕ) : ℤ) ∣ (4 * k * (d : ℤ)) :=
          dvd_mul_of_dvd_right h2 (4 * k)
        have h4 : ((Int.gcd (n + 4 * k * (d : ℤ)) d : ℕ) : ℤ) ∣ n := by
          have := dvd_sub h1 h3
          simpa using this
        exact Int.ofNat_dvd_left.mp h4
      · exact Nat.gcd_dvd_right _ _
    · apply Nat.dvd_gcd
      · have h1 : ((Int.gcd n d : ℕ) : ℤ) ∣ n := Int.gcd_dvd_left _ _
        have h2 : ((Int.gcd n d : ℕ) : ℤ) ∣ (d : ℤ) := Int.gcd_dvd_right _ _
        have h3 : ((Int.gcd n d : ℕ) : ℤ) ∣ (4 * k * (d : ℤ)) :=
          dvd_mul_of_dvd_right h2 (4 * k)
        exact Int.ofNat_dvd_left.mp (dvd_add h1 h3)
      · exact Nat.gcd_dvd_right _ _
  have hflip : beta1Seq (n + 4 * k * (d : ℤ)) = -beta1Seq n := by
    by_cases hn : 2 ∣ n
    · rcases hn with ⟨m, rfl⟩
      have hn' : 2 ∣ (2 * m + 4 * k * (d : ℤ)) := ⟨m + 2 * k * (d : ℤ), by ring⟩
      unfold beta1Seq
      rw [if_pos hn', if_pos ⟨m, rfl⟩]
      have hdiv1 : (2 * m + 4 * k * (d : ℤ)) / 2 = m + 2 * k * (d : ℤ) := by
        have heq : 2 * m + 4 * k * (d : ℤ) = 2 * (m + 2 * k * (d : ℤ)) := by ring
        rw [heq, Int.mul_ediv_cancel_left _ (by norm_num)]
      have hdiv2 : (2 * m) / 2 = m := by omega
      rw [hdiv1, hdiv2]
      have hkd_odd : (k * (d : ℤ)) % 2 = 1 := by
        have hdZ : ((d : ℤ) % 2) = 1 := by omega
        rw [Int.mul_emod, hk, hdZ]
        norm_num
      have hmod4 : (m + 2 * k * (d : ℤ)) % 4 = (m + 2) % 4 := by
        have hkd_eq : k * (d : ℤ) = 2 * ((k * (d : ℤ)) / 2) + 1 := by omega
        have h4 : m + 2 * k * (d : ℤ) = (m + 2) + 4 * ((k * (d : ℤ)) / 2) := by linarith
        omega
      rw [chi4_eq_of_mod_eq hmod4, chi4_add_two]
    · have hn' : ¬ (2 ∣ (n + 4 * k * (d : ℤ))) := by
        intro ⟨m, hm⟩
        apply hn
        exact ⟨m - 2 * k * (d : ℤ), by linarith⟩
      unfold beta1Seq
      rw [if_neg hn', if_neg hn]
      ring
  exact ⟨hmod, hgcd, hflip⟩

/-- Exact period cancellation of `β₁` on every progression modulo an odd modulus `k`:
`∑_{j=0}^{7} β₁(r + j k) = 0` identically. -/
theorem remark15_beta1_odd_block_sum_zero {k r : ℤ} (hk : k % 2 = 1) :
    (∑ j ∈ Finset.range 8, beta1Seq (r + (j : ℤ) * k)) = 0 := by
  have hflip : ∀ j : ℤ, beta1Seq (r + (j + 4) * k) = -beta1Seq (r + j * k) := by
    intro j
    have hstep := (remark15_beta1_odd_period_involution (k := k) (n := r + j * k) (d := 1)
      hk (by norm_num)).2.2
    have heq : r + (j + 4) * k = (r + j * k) + 4 * k * (1 : ℕ) := by push_cast; ring
    rw [heq, hstep]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have h4 : beta1Seq (r + (4 : ℕ) * k) = -beta1Seq (r + (0 : ℕ) * k) := by
    simpa using hflip 0
  have h5 : beta1Seq (r + (5 : ℕ) * k) = -beta1Seq (r + (1 : ℕ) * k) := by
    simpa using hflip 1
  have h6 : beta1Seq (r + (6 : ℕ) * k) = -beta1Seq (r + (2 : ℕ) * k) := by
    simpa using hflip 2
  have h7 : beta1Seq (r + (7 : ℕ) * k) = -beta1Seq (r + (3 : ℕ) * k) := by
    simpa using hflip 3
  linarith

/-- Why Remark 1.5's restriction `(b₁, N) = 1` restores validity:
it forces `g₂ = 1` identically in the canonical splitting `g = (a₂, N) = g₁ g₂`. -/
theorem remark15_coprime_forces_g2_eq_one {N g g₁ g₂ b₁ : ℕ}
    (hgN : g ∣ N) (hg : g = g₁ * g₂) (hg2b : g₂ ∣ b₁) (hcop : Nat.Coprime b₁ N) :
    g₂ = 1 := by
  have hg2N : g₂ ∣ N := dvd_trans ⟨g₁, by rw [hg, mul_comm]⟩ hgN
  exact Nat.eq_one_of_dvd_coprimes hcop hg2b hg2N

/-- For any even `N`, imposing `(b₁, N) = 1` forces `b₁` odd and kills `β₁(b₁)` identically. -/
theorem remark15_coprime_eliminates_counterexample {N b₁ : ℕ}
    (hNeven : 2 ∣ N) (hcop : Nat.Coprime b₁ N) :
    beta1Seq (b₁ : ℤ) = 0 := by
  have hnot2 : ¬ (2 ∣ (b₁ : ℤ)) := by
    intro h2
    have h2nat : 2 ∣ b₁ := Int.ofNat_dvd.mp h2
    have h1 : (2 : ℕ) = 1 := Nat.eq_one_of_dvd_coprimes hcop h2nat hNeven
    omega
  unfold beta1Seq
  exact if_neg hnot2

end SmoothShiftedBilinear.ParityCounterexample
