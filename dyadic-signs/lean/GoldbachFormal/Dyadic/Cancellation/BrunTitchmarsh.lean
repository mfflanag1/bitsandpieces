import GoldbachFormal.Dyadic.Cancellation.Sieve

/-!
# A Brun–Titchmarsh bound for von Mangoldt mass in a residue class

Selberg's `G` for the modulus `q` and level `z` is at least
`log(⌊z/q⌋ + 1) / (2 (2 log q + 1))`. Together with the sieve this bounds the
von Mangoldt mass of a residue class modulo `q` inside an interval of length `H`
by a constant multiple of `H/q` once the sieve level is a small power of `H`. The
loss in `q` is only logarithmic.
-/

open Finset Chebyshev
open ArithmeticFunction hiding log
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace DyadicSign.PrimeRotation

theorem sum_inv_le_sieveG (q z : ℕ) :
    ∑ d ∈ sieveSet q z, (1 / (d:ℝ)) ≤ sieveG q z := by
  refine sum_le_sum fun d hd => ?_
  have hφ : (0:ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr (sieveSet_pos hd)
  exact one_div_le_one_div_of_le hφ (by exact_mod_cast Nat.totient_le d)

theorem sum_inv_sq_le (n : ℕ) : ∑ f ∈ Ioc 0 n, (1 / (f:ℝ) ^ 2) ≤ 2 := by
  have key : ∀ n : ℕ, 1 ≤ n → ∑ f ∈ Ioc 0 n, (1 / (f:ℝ) ^ 2) ≤ 2 - 1 / (n:ℝ) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      rw [sum_Ioc_succ_top (Nat.zero_le k)]
      have hk0 : (0:ℝ) < k := by exact_mod_cast hk
      have hstep : 1 / (((k + 1 : ℕ) : ℝ)) ^ 2 ≤ 1 / (k:ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
        push_cast
        rw [div_sub_div _ _ hk0.ne' (by positivity), div_le_div_iff₀ (by positivity)
          (by positivity)]
        nlinarith
      linarith
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have := key n hn
    have h0 : 0 ≤ 1 / (n:ℝ) := by positivity
    linarith

/-- Every integer is a square times a squarefree integer. -/
theorem sum_inv_coprime_le (q z : ℕ) :
    ∑ k ∈ Ioc 0 z with k.Coprime q, (1 / (k:ℝ)) ≤ 2 * ∑ d ∈ sieveSet q z, (1 / (d:ℝ)) := by
  have hex : ∀ k : ℕ, ∃ p : ℕ × ℕ, p.2 ^ 2 * p.1 = k ∧ Squarefree p.1 := by
    intro k
    obtain ⟨a, b, h1, h2⟩ := Nat.sq_mul_squarefree k
    exact ⟨(a, b), h1, h2⟩
  choose g hg using hex
  let h : ℕ × ℕ → ℝ := fun p => 1 / (p.1 : ℝ) * (1 / (p.2 : ℝ) ^ 2)
  have hinj : Set.InjOn g ({k ∈ Ioc 0 z | k.Coprime q} : Finset ℕ) := by
    intro k _ k' _ hkk
    rw [← (hg k).1, ← (hg k').1, hkk]
  have hval : ∀ k ∈ {k ∈ Ioc 0 z | k.Coprime q}, (1 / (k:ℝ)) = h (g k) := by
    intro k hk
    have hk0 : 0 < k := (mem_Ioc.mp (mem_filter.mp hk).1).1
    have e := (hg k).1
    have e' : ((g k).2 : ℝ) ^ 2 * ((g k).1 : ℝ) = k := by exact_mod_cast e
    have h1 : ((g k).1 : ℝ) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at e'
      exact (Nat.cast_ne_zero.mpr hk0.ne') e'.symm
    have h2 : ((g k).2 : ℝ) ≠ 0 := by
      intro h0
      rw [h0] at e'
      simp at e'
      exact (Nat.cast_ne_zero.mpr hk0.ne') e'.symm
    simp only [h]
    rw [← e']
    field_simp
  have hmaps : ({k ∈ Ioc 0 z | k.Coprime q}).image g ⊆ sieveSet q z ×ˢ Ioc 0 z := by
    intro p hp
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hp
    obtain ⟨hk1, hk2⟩ := mem_filter.mp hk
    obtain ⟨hk0, hkz⟩ := mem_Ioc.mp hk1
    have e := (hg k).1
    have ha0 : 0 < (g k).1 := by
      rcases Nat.eq_zero_or_pos (g k).1 with h0 | h0
      · rw [h0, mul_zero] at e
        omega
      · exact h0
    have hb0 : 0 < (g k).2 := by
      rcases Nat.eq_zero_or_pos (g k).2 with h0 | h0
      · rw [h0] at e
        simp at e
        omega
      · exact h0
    have hadvd : (g k).1 ∣ k := Dvd.intro_left _ e
    have hbdvd : (g k).2 ∣ k :=
      Dvd.intro ((g k).2 * (g k).1) (by rw [← mul_assoc, ← sq]; exact e)
    refine mem_product.mpr ⟨mem_sieveSet.mpr ⟨⟨ha0, (Nat.le_of_dvd hk0 hadvd).trans hkz⟩,
      (hg k).2, Nat.Coprime.coprime_dvd_left hadvd hk2⟩, mem_Ioc.mpr ⟨hb0, ?_⟩⟩
    exact (Nat.le_of_dvd hk0 hbdvd).trans hkz
  calc ∑ k ∈ Ioc 0 z with k.Coprime q, (1 / (k:ℝ))
      = ∑ k ∈ Ioc 0 z with k.Coprime q, h (g k) := sum_congr rfl hval
    _ = ∑ p ∈ ({k ∈ Ioc 0 z | k.Coprime q}).image g, h p := (sum_image hinj).symm
    _ ≤ ∑ p ∈ sieveSet q z ×ˢ Ioc 0 z, h p :=
        sum_le_sum_of_subset_of_nonneg hmaps fun p _ _ => by simp only [h]; positivity
    _ = (∑ d ∈ sieveSet q z, (1 / (d:ℝ))) * ∑ f ∈ Ioc 0 z, (1 / (f:ℝ) ^ 2) := by
        rw [sum_product, sum_mul_sum]
    _ ≤ (∑ d ∈ sieveSet q z, (1 / (d:ℝ))) * 2 :=
        mul_le_mul_of_nonneg_left (sum_inv_sq_le z) (sum_nonneg fun d _ => by positivity)
    _ = 2 * ∑ d ∈ sieveSet q z, (1 / (d:ℝ)) := mul_comm _ _

/-- The reduced residues repeat in every block of `q` consecutive integers. -/
theorem sum_inv_coprime_ge {q : ℕ} (hq : 0 < q) (z : ℕ) :
    (q.totient : ℝ) / q * ∑ i ∈ range (z / q), (1 / ((i:ℝ) + 1)) ≤
      ∑ k ∈ Ioc 0 z with k.Coprime q, (1 / (k:ℝ)) := by
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  set C := {c ∈ Ioc 0 q | c.Coprime q} with hC
  have hCcard : C.card = q.totient := by
    rw [← Nat.filter_coprime_Ico_eq_totient q 1]
    congr 1
    ext c
    simp only [hC, mem_filter, mem_Ioc, mem_Ico, Nat.coprime_comm]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨h1, by omega⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨h1, by omega⟩, h3⟩
  let emb : ℕ × ℕ → ℕ := fun p => p.1 + p.2 * q
  have hinj : Set.InjOn emb (C ×ˢ range (z / q) : Finset (ℕ × ℕ)) := by
    rintro ⟨c, i⟩ hci ⟨c', i'⟩ hci' heq
    simp only [coe_product, Set.mem_prod, mem_coe] at hci hci'
    obtain ⟨hc1, hc2⟩ := mem_Ioc.mp (mem_filter.mp hci.1).1
    obtain ⟨hc1', hc2'⟩ := mem_Ioc.mp (mem_filter.mp hci'.1).1
    simp only [emb] at heq
    have e1 : (c - 1 + i * q) / q = i := by
      rw [Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt (by omega), zero_add]
    have e2 : (c' - 1 + i' * q) / q = i' := by
      rw [Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt (by omega), zero_add]
    have e3 : c - 1 + i * q = c' - 1 + i' * q := by omega
    have hi : i = i' := by rw [← e1, ← e2, e3]
    subst hi
    have hc : c = c' := by omega
    rw [hc]
  have hmaps : (C ×ˢ range (z / q)).image emb ⊆ {k ∈ Ioc 0 z | k.Coprime q} := by
    intro k hk
    obtain ⟨⟨c, i⟩, hci, rfl⟩ := mem_image.mp hk
    obtain ⟨hc, hi⟩ := mem_product.mp hci
    obtain ⟨hc1, hc3⟩ := mem_filter.mp hc
    obtain ⟨hc0, hcq⟩ := mem_Ioc.mp hc1
    have hi' : i < z / q := mem_range.mp hi
    simp only [emb]
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, ?_⟩, ?_⟩
    · have h1 : (i + 1) * q ≤ z / q * q := Nat.mul_le_mul_right q hi'
      have h2 : z / q * q ≤ z := Nat.div_mul_le_self z q
      have h3 : c + i * q ≤ (i + 1) * q := by rw [add_mul, one_mul]; omega
      omega
    · exact (Nat.coprime_add_mul_right_left c q i).mpr hc3
  have hterm : ∀ p ∈ C ×ˢ range (z / q), (1 / (q:ℝ)) * (1 / ((p.2 : ℝ) + 1)) ≤
      1 / ((emb p : ℕ) : ℝ) := by
    rintro ⟨c, i⟩ hci
    obtain ⟨hc, -⟩ := mem_product.mp hci
    obtain ⟨hc0, hcq⟩ := mem_Ioc.mp (mem_filter.mp hc).1
    simp only [emb]
    have hcR : (c:ℝ) ≤ q := by exact_mod_cast hcq
    have hc0R : (0:ℝ) < c := by exact_mod_cast hc0
    have hiR : (0:ℝ) ≤ i := Nat.cast_nonneg i
    rw [one_div_mul_one_div]
    apply one_div_le_one_div_of_le
    · push_cast
      positivity
    · push_cast
      nlinarith
  calc (q.totient : ℝ) / q * ∑ i ∈ range (z / q), (1 / ((i:ℝ) + 1))
      = ∑ p ∈ C ×ˢ range (z / q), (1 / (q:ℝ)) * (1 / ((p.2 : ℝ) + 1)) := by
        rw [sum_product]
        simp only [sum_const, nsmul_eq_mul, hCcard, ← mul_sum]
        ring
    _ ≤ ∑ p ∈ C ×ˢ range (z / q), 1 / ((emb p : ℕ) : ℝ) := sum_le_sum hterm
    _ = ∑ k ∈ (C ×ˢ range (z / q)).image emb, (1 / (k:ℝ)) :=
        (sum_image (f := fun k : ℕ => (1 / (k:ℝ))) hinj).symm
    _ ≤ ∑ k ∈ Ioc 0 z with k.Coprime q, (1 / (k:ℝ)) :=
        sum_le_sum_of_subset_of_nonneg hmaps fun k _ _ => by positivity

theorem natCast_le_totient_mul {q : ℕ} (hq : 0 < q) :
    (q:ℝ) ≤ q.totient * (2 * Real.log q + 1) := by
  have h := Nat.totient_eq_mul_prod_factors q
  have hR : (q.totient : ℝ) = q * ∏ p ∈ q.primeFactors, (1 - (p:ℝ)⁻¹) := by
    have := congrArg (fun x : ℚ => (x : ℝ)) h
    simpa using this
  have hpos : ∀ p ∈ q.primeFactors, 0 < 1 - (p:ℝ)⁻¹ := by
    intro p hp
    have h2 : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have : (p:ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    linarith
  have hP : 0 < ∏ p ∈ q.primeFactors, (1 - (p:ℝ)⁻¹) := prod_pos hpos
  have hinv : (∏ p ∈ q.primeFactors, (1 - (p:ℝ)⁻¹))⁻¹ ≤ 2 * Real.log q + 1 := by
    rw [← prod_inv_distrib]
    exact (prod_inv_one_sub_inv_le _ fun _ hp => (Nat.prime_of_mem_primeFactors hp).two_le).trans
      (by linarith [card_primeFactors_le q hq])
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  calc (q:ℝ) = q.totient * (∏ p ∈ q.primeFactors, (1 - (p:ℝ)⁻¹))⁻¹ := by
        rw [hR, mul_assoc, mul_inv_cancel₀ hP.ne', mul_one]
    _ ≤ q.totient * (2 * Real.log q + 1) :=
        mul_le_mul_of_nonneg_left hinv (Nat.cast_nonneg _)

/-- Lower bound for Selberg's `G`. -/
theorem log_le_sieveG {q : ℕ} (hq : 0 < q) (z : ℕ) :
    Real.log ((z / q : ℕ) + 1 : ℝ) ≤ 2 * (2 * Real.log q + 1) * sieveG q z := by
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  have hφ : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hlq : 0 ≤ 2 * Real.log (q:ℝ) + 1 := by
    have := Real.log_natCast_nonneg q
    linarith
  have h1 : Real.log ((z / q : ℕ) + 1 : ℝ) ≤ ∑ i ∈ range (z / q), (1 / ((i:ℝ) + 1)) := by
    have h := log_add_one_le_harmonic (z / q)
    have hh : ((harmonic (z / q) : ℚ) : ℝ) = ∑ i ∈ range (z / q), (1 / ((i:ℝ) + 1)) := by
      simp [harmonic]
    rw [hh] at h
    exact_mod_cast h
  have h2 := sum_inv_coprime_ge hq z
  have h3 := sum_inv_coprime_le q z
  have h4 := sum_inv_le_sieveG q z
  have h5 := natCast_le_totient_mul hq
  have hS : 0 ≤ ∑ i ∈ range (z / q), (1 / ((i:ℝ) + 1)) := sum_nonneg fun i _ => by positivity
  have h6 : (q.totient : ℝ) / q * ∑ i ∈ range (z / q), (1 / ((i:ℝ) + 1)) ≤ 2 * sieveG q z := by
    linarith
  have h7 : ∑ i ∈ range (z / q), (1 / ((i:ℝ) + 1)) ≤ (q:ℝ) / q.totient * (2 * sieveG q z) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hφ]
    have := mul_le_mul_of_nonneg_left h6 hqR.le
    calc (∑ i ∈ range (z / q), (1 / ((i:ℝ) + 1))) * q.totient
        = q * ((q.totient : ℝ) / q * ∑ i ∈ range (z / q), (1 / ((i:ℝ) + 1))) := by
          field_simp
      _ ≤ q * (2 * sieveG q z) := this
  have hG0 : 0 ≤ sieveG q z := sum_nonneg fun d _ => by positivity
  have h8 : (q:ℝ) / q.totient ≤ 2 * Real.log q + 1 := by
    rw [div_le_iff₀ hφ]
    linarith
  calc Real.log ((z / q : ℕ) + 1 : ℝ) ≤ (q:ℝ) / q.totient * (2 * sieveG q z) := h1.trans h7
    _ ≤ (2 * Real.log q + 1) * (2 * sieveG q z) :=
        mul_le_mul_of_nonneg_right h8 (by positivity)
    _ = 2 * (2 * Real.log q + 1) * sieveG q z := by ring

/-- Brun–Titchmarsh for the von Mangoldt mass of a residue class in an interval,
with an arbitrary sieve level `z`. -/
theorem sum_vonMangoldt_modEq_le {q : ℕ} (hq : 0 < q) (u x H : ℕ) {z : ℕ} (hz : 1 ≤ z) :
    ∑ n ∈ Ioc x (x + H) with n ≡ u [MOD q], Λ n ≤
      Real.log ((x + H : ℕ) : ℝ) * (((H:ℝ) / q) / sieveG q z + (z:ℝ) ^ 4 + z) +
        2 * √((x + H : ℕ) : ℝ) * Real.log ((x + H : ℕ) : ℝ) := by
  have hlog0 : 0 ≤ Real.log ((x + H : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have hsplit : ∑ n ∈ Ioc x (x + H) with n ≡ u [MOD q], Λ n =
      (∑ n ∈ {n ∈ Ioc x (x + H) | n ≡ u [MOD q]} with n.Prime, Λ n) +
        ∑ n ∈ {n ∈ Ioc x (x + H) | n ≡ u [MOD q]} with ¬ n.Prime, Λ n :=
    (sum_filter_add_sum_filter_not _ _ _).symm
  have hprime : ∑ n ∈ {n ∈ Ioc x (x + H) | n ≡ u [MOD q]} with n.Prime, Λ n ≤
      Real.log ((x + H : ℕ) : ℝ) * (((H:ℝ) / q) / sieveG q z + (z:ℝ) ^ 4 + z) := by
    calc ∑ n ∈ {n ∈ Ioc x (x + H) | n ≡ u [MOD q]} with n.Prime, Λ n
        ≤ ∑ n ∈ {n ∈ Ioc x (x + H) | n ≡ u [MOD q]} with n.Prime,
            Real.log ((x + H : ℕ) : ℝ) := by
          refine sum_le_sum fun n hn => ?_
          obtain ⟨hn1, hn2⟩ := mem_filter.mp hn
          have hn3 := mem_Ioc.mp (mem_filter.mp hn1).1
          rw [vonMangoldt_apply_prime hn2]
          exact Real.log_le_log (by exact_mod_cast hn2.pos) (by exact_mod_cast hn3.2)
      _ = (#{p ∈ Ioc x (x + H) | p.Prime ∧ p ≡ u [MOD q]} : ℝ) *
            Real.log ((x + H : ℕ) : ℝ) := by
          rw [sum_const, nsmul_eq_mul, filter_filter]
          congr 3
          ext n
          simp only [mem_filter, and_comm]
      _ ≤ (((H:ℝ) / q) / sieveG q z + (z:ℝ) ^ 4 + z) * Real.log ((x + H : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right (card_primes_modEq_le hq u x H hz) hlog0
      _ = _ := mul_comm _ _
  have hpow : ∑ n ∈ {n ∈ Ioc x (x + H) | n ≡ u [MOD q]} with ¬ n.Prime, Λ n ≤
      2 * √((x + H : ℕ) : ℝ) * Real.log ((x + H : ℕ) : ℝ) := by
    rcases Nat.eq_zero_or_pos (x + H) with h0 | h0
    · have hH : H = 0 := by omega
      have hx : x = 0 := by omega
      simp [hH, hx]
    · have h1 : (1:ℝ) ≤ ((x + H : ℕ) : ℝ) := by exact_mod_cast h0
      have hb := psi_sub_theta_le h1
      rw [psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast] at hb
      refine le_trans ?_ hb
      refine sum_le_sum_of_subset_of_nonneg ?_ fun n _ _ => vonMangoldt_nonneg
      intro n hn
      obtain ⟨hn1, hn2⟩ := mem_filter.mp hn
      have hn3 := mem_Ioc.mp (mem_filter.mp hn1).1
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, hn3.2⟩, hn2⟩
  rw [hsplit]
  exact add_le_add hprime hpow

/-- An integer eighth root. -/
theorem exists_eighth_root (H : ℕ) : ∃ z : ℕ, z ^ 8 ≤ H ∧ H < (z + 1) ^ 8 := by
  refine ⟨Nat.sqrt (Nat.sqrt (Nat.sqrt H)), ?_, ?_⟩
  · have h1 := Nat.sqrt_le' H
    have h2 := Nat.sqrt_le' (Nat.sqrt H)
    have h3 := Nat.sqrt_le' (Nat.sqrt (Nat.sqrt H))
    calc Nat.sqrt (Nat.sqrt (Nat.sqrt H)) ^ 8
        = ((Nat.sqrt (Nat.sqrt (Nat.sqrt H)) ^ 2) ^ 2) ^ 2 := by ring
      _ ≤ (Nat.sqrt (Nat.sqrt H) ^ 2) ^ 2 := Nat.pow_le_pow_left (Nat.pow_le_pow_left h3 2) 2
      _ ≤ Nat.sqrt H ^ 2 := Nat.pow_le_pow_left h2 2
      _ ≤ H := h1
  · have h1 := Nat.lt_succ_sqrt' H
    have h2 := Nat.lt_succ_sqrt' (Nat.sqrt H)
    have h3 := Nat.lt_succ_sqrt' (Nat.sqrt (Nat.sqrt H))
    have a3 : Nat.sqrt (Nat.sqrt H) + 1 ≤ (Nat.sqrt (Nat.sqrt (Nat.sqrt H)) + 1) ^ 2 := h3
    have a2 : Nat.sqrt H + 1 ≤ (Nat.sqrt (Nat.sqrt H) + 1) ^ 2 := h2
    calc H < (Nat.sqrt H + 1) ^ 2 := h1
      _ ≤ ((Nat.sqrt (Nat.sqrt H) + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left a2 2
      _ ≤ (((Nat.sqrt (Nat.sqrt (Nat.sqrt H)) + 1) ^ 2) ^ 2) ^ 2 :=
          Nat.pow_le_pow_left (Nat.pow_le_pow_left a3 2) 2
      _ = (Nat.sqrt (Nat.sqrt (Nat.sqrt H)) + 1) ^ 8 := by ring

private theorem bt_regime_real {z q H E G : ℝ} (hz : 128 ≤ z) (hq1 : 1 ≤ q) (hq2 : q ^ 2 ≤ z)
    (hH8 : z ^ 8 ≤ H) (hH28 : H ≤ (2 * z) ^ 8) (hHE : H ≤ E) (hEH : 16 * E ≤ z * H)
    (hG0 : 0 < G) (hG : Real.log z / 2 ≤ 2 * (2 * Real.log q + 1) * G) :
    Real.log E * ((H / q) / G + z ^ 4 + z) + 2 * √E * Real.log E ≤
      41 * (2 * Real.log q + 1) * (H / q) := by
  have hz0 : 0 < z := by linarith only [hz]
  have hH0 : 0 < H := lt_of_lt_of_le (by positivity) hH8
  have hE0 : 0 < E := lt_of_lt_of_le hH0 hHE
  have hqz : q ≤ z := by
    have : q ≤ q ^ 2 := by nlinarith only [hq1]
    linarith only [this, hq2]
  have hq0 : 0 < q := by linarith only [hq1]
  have hE9 : E ≤ 16 * z ^ 9 := by
    have h1 : z * H ≤ z * (2 * z) ^ 8 := mul_le_mul_of_nonneg_left hH28 hz0.le
    have h2 : z * (2 * z) ^ 8 = 256 * z ^ 9 := by ring
    linarith only [hEH, h1, h2]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hℓ7 : 7 * Real.log 2 ≤ Real.log z := by
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 128) hz
    rw [show (128:ℝ) = 2 ^ 7 by norm_num, Real.log_pow] at h
    simpa using h
  have hℓz : Real.log z ≤ z := Real.log_le_self hz0.le
  have hE1 : 1 ≤ E := by
    have : (1:ℝ) ≤ z ^ 8 := one_le_pow₀ (by linarith only [hz])
    linarith only [this, hH8, hHE]
  have hLx0 : 0 ≤ Real.log E := Real.log_nonneg hE1
  have hLx10 : Real.log E ≤ 10 * Real.log z := by
    have h := Real.log_le_log hE0 hE9
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
      show (16:ℝ) = 2 ^ 4 by norm_num, Real.log_pow] at h
    simp only [Nat.cast_ofNat] at h
    linarith only [h, hℓ7, hlog2]
  have hcq1 : 1 ≤ 2 * Real.log q + 1 := by
    have := Real.log_nonneg hq1
    linarith only [this]
  generalize Real.log E = Lx at hLx0 hLx10 ⊢
  generalize Real.log z = ℓ at hℓ7 hℓz hLx10 hG
  generalize 2 * Real.log q + 1 = cq at hcq1 hG ⊢
  have ht0 : 0 ≤ H / q := by positivity
  have ht7 : z ^ 7 ≤ H / q := by
    rw [le_div_iff₀ hq0]
    calc z ^ 7 * q ≤ z ^ 7 * z := mul_le_mul_of_nonneg_left hqz (by positivity)
      _ = z ^ 8 := by ring
      _ ≤ H := hH8
  have hmain : Lx * ((H / q) / G) ≤ 40 * cq * (H / q) := by
    rw [← mul_div_assoc, div_le_iff₀ hG0]
    have h1 : Lx ≤ 40 * cq * G := by linarith only [hLx10, hG]
    calc Lx * (H / q) ≤ 40 * cq * G * (H / q) := mul_le_mul_of_nonneg_right h1 ht0
      _ = 40 * cq * (H / q) * G := by ring
  have hLxz : Lx ≤ 10 * z := by linarith only [hLx10, hℓz]
  have hz4 : z ^ 4 + z ≤ 2 * z ^ 4 := by
    have : z ≤ z ^ 4 := by
      calc z = z ^ 1 := (pow_one _).symm
        _ ≤ z ^ 4 := pow_le_pow_right₀ (by linarith only [hz]) (by norm_num)
    linarith only [this]
  have hz40 : (20:ℝ) ≤ z ^ 2 / 2 := by nlinarith only [hz]
  have hrem : Lx * (z ^ 4 + z) ≤ z ^ 7 / 2 := by
    calc Lx * (z ^ 4 + z) ≤ (10 * z) * (2 * z ^ 4) :=
          mul_le_mul hLxz hz4 (by positivity) (by positivity)
      _ = 20 * z ^ 5 := by ring
      _ ≤ (z ^ 2 / 2) * z ^ 5 := mul_le_mul_of_nonneg_right hz40 (by positivity)
      _ = z ^ 7 / 2 := by ring
  have hsqrt : √E ≤ z ^ 5 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, hE9.trans ?_⟩
    have e : (z ^ 5) ^ 2 = z * z ^ 9 := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (by linarith only [hz]) (by positivity)
  have hpow : 2 * √E * Lx ≤ z ^ 7 / 2 := by
    calc 2 * √E * Lx ≤ 2 * z ^ 5 * (10 * z) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsqrt (by norm_num)) hLxz hLx0 (by positivity)
      _ = 20 * z ^ 6 := by ring
      _ ≤ (z / 2) * z ^ 6 := mul_le_mul_of_nonneg_right (by linarith only [hz]) (by positivity)
      _ = z ^ 7 / 2 := by ring
  have hcqt : H / q ≤ cq * (H / q) := le_mul_of_one_le_left ht0 hcq1
  calc Lx * ((H / q) / G + z ^ 4 + z) + 2 * √E * Lx
      = Lx * ((H / q) / G) + Lx * (z ^ 4 + z) + 2 * √E * Lx := by ring
    _ ≤ 40 * cq * (H / q) + z ^ 7 / 2 + z ^ 7 / 2 := by linarith only [hmain, hrem, hpow]
    _ ≤ 41 * cq * (H / q) := by linarith only [ht7, hcqt]

/-- Brun–Titchmarsh in the regime where the interval is long compared with the
modulus and not too short compared with its endpoint. -/
theorem bt_regime {q : ℕ} (hq : 0 < q) (u x H Z : ℕ) (hZq : q ^ 2 ≤ Z) (hZ128 : 128 ≤ Z)
    (hZH : Z ^ 8 ≤ H) (hxH : 16 * (x + H) ≤ Z * H) :
    ∑ n ∈ Ioc x (x + H) with n ≡ u [MOD q], Λ n ≤
      41 * (2 * Real.log q + 1) * ((H:ℝ) / q) := by
  obtain ⟨z, hz8, hz9⟩ := exists_eighth_root H
  have hZz : Z ≤ z := by
    by_contra hcon
    have h1 : z + 1 ≤ Z := by omega
    have h2 : (z + 1) ^ 8 ≤ Z ^ 8 := Nat.pow_le_pow_left h1 8
    omega
  have hz128 : 128 ≤ z := hZ128.trans hZz
  have hz1 : 1 ≤ z := by omega
  have hH2 : H ≤ (2 * z) ^ 8 := by
    have : (z + 1) ^ 8 ≤ (2 * z) ^ 8 := Nat.pow_le_pow_left (by omega) 8
    omega
  have hbase := sum_vonMangoldt_modEq_le hq u x H hz1
  have hqR : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hzR : (128:ℝ) ≤ z := by exact_mod_cast hz128
  have hz0 : (0:ℝ) < z := by linarith only [hzR]
  have hH8 : (z:ℝ) ^ 8 ≤ H := by exact_mod_cast hz8
  have hH28 : (H:ℝ) ≤ (2 * (z:ℝ)) ^ 8 := by exact_mod_cast hH2
  have hH0 : (0:ℝ) ≤ H := Nat.cast_nonneg H
  have hq2 : (q:ℝ) ^ 2 ≤ z := by exact_mod_cast hZq.trans hZz
  have hHE : (H:ℝ) ≤ ((x + H : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left H x
  have hxHR : 16 * (((x + H : ℕ)) : ℝ) ≤ z * H := by
    have h1 : 16 * (((x + H : ℕ)) : ℝ) ≤ (Z:ℝ) * H := by exact_mod_cast hxH
    have h2 : (Z:ℝ) * H ≤ z * H := mul_le_mul_of_nonneg_right (by exact_mod_cast hZz) hH0
    linarith only [h1, h2]
  have hG0 : 0 < sieveG q z := lt_of_lt_of_le one_pos (one_le_sieveG hz1)
  have hGlow : Real.log (z:ℝ) / 2 ≤ 2 * (2 * Real.log (q:ℝ) + 1) * sieveG q z := by
    have h1 : √(z:ℝ) ≤ ((z / q : ℕ) : ℝ) + 1 := by
      have h2 : (z:ℝ) / q < ((z / q : ℕ) : ℝ) + 1 := by
        have := Nat.lt_floor_add_one ((z:ℝ) / q)
        rwa [Nat.floor_div_eq_div] at this
      have h3 : √(z:ℝ) ≤ (z:ℝ) / q := by
        rw [le_div_iff₀ (by linarith only [hqR])]
        have h4 : (q:ℝ) ≤ √(z:ℝ) := Real.le_sqrt_of_sq_le hq2
        calc √(z:ℝ) * q ≤ √(z:ℝ) * √(z:ℝ) :=
              mul_le_mul_of_nonneg_left h4 (Real.sqrt_nonneg _)
          _ = z := Real.mul_self_sqrt hz0.le
      linarith only [h2, h3]
    have h6 := Real.log_le_log (Real.sqrt_pos.mpr hz0) h1
    rw [Real.log_sqrt hz0.le] at h6
    exact h6.trans (log_le_sieveG hq z)
  exact hbase.trans (bt_regime_real hzR hqR hq2 hH8 hH28 hHE hxHR hG0 hGlow)

/-- The trivial bound for the von Mangoldt mass of a residue class. -/
theorem sum_vonMangoldt_modEq_le_trivial {q : ℕ} (hq : 0 < q) (u x H : ℕ) :
    ∑ n ∈ Ioc x (x + H) with n ≡ u [MOD q], Λ n ≤
      ((H:ℝ) / q + 1) * Real.log (((x + H : ℕ)) : ℝ) := by
  have hcard : (#{n ∈ Ioc x (x + H) | n ≡ u [MOD q]} : ℝ) ≤ (H:ℝ) / q + 1 := by
    have h := abs_card_modEq_sub_le x H hq u
    have := (abs_le.mp h).2
    linarith
  calc ∑ n ∈ Ioc x (x + H) with n ≡ u [MOD q], Λ n
      ≤ ∑ n ∈ Ioc x (x + H) with n ≡ u [MOD q], Real.log (((x + H : ℕ)) : ℝ) := by
        refine sum_le_sum fun n hn => ?_
        obtain ⟨hn1, hn2⟩ := mem_Ioc.mp (mem_filter.mp hn).1
        exact vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast (by omega : 0 < n))
          (by exact_mod_cast hn2))
    _ = (#{n ∈ Ioc x (x + H) | n ≡ u [MOD q]} : ℝ) * Real.log (((x + H : ℕ)) : ℝ) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ((H:ℝ) / q + 1) * Real.log (((x + H : ℕ)) : ℝ) :=
        mul_le_mul_of_nonneg_right hcard (Real.log_natCast_nonneg _)

end DyadicSign.PrimeRotation
