import GoldbachFormal.Dyadic.Cancellation.Selberg

/-!
# Elementary arithmetic estimates

Chebyshev and Mertens type upper bounds for `Λ` and for Selberg's `Λ₂`, the value
of `∑_{d ∣ k, (d,q)=1} μ(d)`, and the bound `∑ 1/e ≤ 1 + 2 log q` over the integers
`e` all of whose prime factors divide `q`.
-/

open Finset Chebyshev
open ArithmeticFunction hiding log
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace DyadicSign.PrimeRotation

/-- Chebyshev's upper bound along the naturals. -/
theorem sum_vonMangoldt_le (K : ℕ) : ∑ m ∈ Ioc 0 K, Λ m ≤ (Real.log 4 + 4) * K := by
  have h := psi_le_const_mul_self (Nat.cast_nonneg K : (0:ℝ) ≤ K)
  simpa [Chebyshev.psi] using h

private theorem const_nonneg : 0 ≤ Real.log 4 + 4 := by
  have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  linarith

/-- Mertens' first theorem, upper bound. -/
theorem sum_vonMangoldt_div_le (K : ℕ) :
    ∑ a ∈ Ioc 0 K, Λ a / a ≤ Real.log K + (Real.log 4 + 4) := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simpa using const_nonneg
  have hK0 : (0:ℝ) < K := by exact_mod_cast hK
  have h1 : ∑ n ∈ Ioc 0 K, Real.log n = ∑ a ∈ Ioc 0 K, Λ a * ((K / a : ℕ) : ℝ) := by
    rw [← sum_Ioc_mul_zeta_eq_sum, vonMangoldt_mul_zeta]
    simp [ArithmeticFunction.log_apply]
  have h2 : ∑ n ∈ Ioc 0 K, Real.log n ≤ K * Real.log K := by
    calc _ ≤ ∑ n ∈ Ioc 0 K, Real.log K := sum_le_sum fun n hn =>
          Real.log_le_log (by exact_mod_cast (mem_Ioc.mp hn).1)
            (by exact_mod_cast (mem_Ioc.mp hn).2)
      _ = K * Real.log K := by simp
  have h3 : ∑ a ∈ Ioc 0 K, Λ a * ((K:ℝ) / a - 1) ≤
      ∑ a ∈ Ioc 0 K, Λ a * ((K / a : ℕ) : ℝ) := by
    refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ vonMangoldt_nonneg
    have := Nat.lt_floor_add_one ((K:ℝ) / a)
    rw [Nat.floor_div_eq_div] at this
    linarith
  have h4 : ∑ a ∈ Ioc 0 K, Λ a * ((K:ℝ) / a - 1) =
      K * ∑ a ∈ Ioc 0 K, Λ a / a - ∑ a ∈ Ioc 0 K, Λ a := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun a _ => by ring
  have h5 := sum_vonMangoldt_le K
  have h6 : K * ∑ a ∈ Ioc 0 K, Λ a / a ≤ K * (Real.log K + (Real.log 4 + 4)) := by
    linarith
  exact le_of_mul_le_mul_left h6 hK0

theorem lambdaTwo_nonneg (n : ℕ) : 0 ≤ lambdaTwo n := by
  rw [← selberg_identity_apply]
  refine add_nonneg (mul_nonneg vonMangoldt_nonneg (Real.log_natCast_nonneg n)) ?_
  rw [mul_apply]
  exact sum_nonneg fun x _ => mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg

/-- The summatory function of Selberg's `Λ₂` is `O(K log K)`. -/
theorem sum_lambdaTwo_le (K : ℕ) :
    ∑ k ∈ Ioc 0 K, lambdaTwo k ≤
      (Real.log 4 + 4) * K * (2 * Real.log K + (Real.log 4 + 4)) := by
  have hc := const_nonneg
  have hlogK : 0 ≤ Real.log (K : ℝ) := Real.log_natCast_nonneg K
  simp_rw [← selberg_identity_apply]
  rw [sum_add_distrib]
  have h1 : ∑ k ∈ Ioc 0 K, Λ k * Real.log k ≤ (Real.log 4 + 4) * K * Real.log K := by
    calc _ ≤ ∑ k ∈ Ioc 0 K, Λ k * Real.log K := sum_le_sum fun k hk =>
          mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast (mem_Ioc.mp hk).1)
            (by exact_mod_cast (mem_Ioc.mp hk).2)) vonMangoldt_nonneg
      _ = (∑ k ∈ Ioc 0 K, Λ k) * Real.log K := by rw [sum_mul]
      _ ≤ (Real.log 4 + 4) * K * Real.log K :=
          mul_le_mul_of_nonneg_right (sum_vonMangoldt_le K) hlogK
  have h2 : ∑ k ∈ Ioc 0 K, (Λ * Λ) k ≤
      (Real.log 4 + 4) * K * (Real.log K + (Real.log 4 + 4)) := by
    rw [sum_Ioc_mul_eq_sum_sum]
    calc _ ≤ ∑ a ∈ Ioc 0 K, Λ a * ((Real.log 4 + 4) * ((K:ℝ) / a)) :=
          sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ((sum_vonMangoldt_le _).trans
            (mul_le_mul_of_nonneg_left Nat.cast_div_le hc)) vonMangoldt_nonneg
      _ = (Real.log 4 + 4) * K * ∑ a ∈ Ioc 0 K, Λ a / a := by
          rw [mul_sum]
          exact sum_congr rfl fun a _ => by ring
      _ ≤ (Real.log 4 + 4) * K * (Real.log K + (Real.log 4 + 4)) :=
          mul_le_mul_of_nonneg_left (sum_vonMangoldt_div_le K) (by positivity)
  nlinarith

/-- The Möbius function restricted to the integers coprime to `q`. -/
noncomputable def moebiusCoprime (q : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun d => if d.Coprime q then ((μ d : ℤ) : ℝ) else 0, by simp⟩

theorem moebiusCoprime_apply (q d : ℕ) :
    moebiusCoprime q d = if d.Coprime q then ((μ d : ℤ) : ℝ) else 0 := rfl

theorem isMultiplicative_moebiusCoprime (q : ℕ) : (moebiusCoprime q).IsMultiplicative := by
  refine ⟨by simp [moebiusCoprime_apply], fun {m n} hmn => ?_⟩
  rw [moebiusCoprime_apply, moebiusCoprime_apply, moebiusCoprime_apply]
  by_cases hm : m.Coprime q
  · by_cases hn : n.Coprime q
    · rw [if_pos (Nat.coprime_mul_iff_left.mpr ⟨hm, hn⟩), if_pos hm, if_pos hn,
        isMultiplicative_moebius.map_mul_of_coprime hmn, Int.cast_mul]
    · rw [if_neg (fun h => hn (Nat.coprime_mul_iff_left.mp h).2), if_neg hn, mul_zero]
  · rw [if_neg (fun h => hm (Nat.coprime_mul_iff_left.mp h).1), if_neg hm, zero_mul]

private theorem moebiusCoprime_mul_zeta_prime_pow (q : ℕ) {p j : ℕ} (hp : p.Prime) (hj : j ≠ 0) :
    (moebiusCoprime q * (ζ : ArithmeticFunction ℝ)) (p ^ j) = if p ∣ q then 1 else 0 := by
  rw [coe_mul_zeta_apply, Nat.divisors_prime_pow hp, sum_map]
  simp only [Function.Embedding.coeFn_mk]
  have hsub : ({0, 1} : Finset ℕ) ⊆ range (j + 1) := by
    intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rw [mem_range]
    omega
  rw [← sum_subset hsub]
  · rw [sum_pair (by norm_num), pow_zero, pow_one, moebiusCoprime_apply, moebiusCoprime_apply]
    simp only [Nat.coprime_one_left_eq_true, if_true, moebius_apply_one, Int.cast_one,
      moebius_apply_prime hp, Int.reduceNeg, Int.cast_neg, hp.coprime_iff_not_dvd]
    by_cases hpq : p ∣ q <;> simp [hpq]
  · intro i _ hi
    simp only [mem_insert, mem_singleton, not_or] at hi
    rw [moebiusCoprime_apply, moebius_apply_prime_pow hp hi.1, if_neg hi.2]
    simp

/-- `∑_{d ∣ k, (d,q)=1} μ(d)` detects the integers supported on the primes of `q`. -/
theorem moebiusCoprime_mul_zeta_apply (q : ℕ) {k : ℕ} (hk : k ≠ 0) :
    (moebiusCoprime q * (ζ : ArithmeticFunction ℝ)) k =
      if ∀ p ∈ k.primeFactors, p ∣ q then 1 else 0 := by
  have hmult : (moebiusCoprime q * (ζ : ArithmeticFunction ℝ)).IsMultiplicative :=
    (isMultiplicative_moebiusCoprime q).mul isMultiplicative_zeta.natCast
  rw [hmult.multiplicative_factorization _ hk, Finsupp.prod, Nat.support_factorization]
  have hcongr : ∀ p ∈ k.primeFactors,
      (moebiusCoprime q * (ζ : ArithmeticFunction ℝ)) (p ^ k.factorization p) =
        if p ∣ q then 1 else 0 := by
    intro p hp
    refine moebiusCoprime_mul_zeta_prime_pow q (Nat.prime_of_mem_primeFactors hp) ?_
    rw [← Finsupp.mem_support_iff, Nat.support_factorization]
    exact hp
  rw [prod_congr rfl hcongr, prod_boole]

theorem moebiusCoprime_mul_zeta_nonneg (q k : ℕ) :
    0 ≤ (moebiusCoprime q * (ζ : ArithmeticFunction ℝ)) k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [moebiusCoprime_mul_zeta_apply q hk.ne']
    split_ifs <;> norm_num

/-- The Euler product bounds the reciprocal sum of the integers supported on a
finite set of primes. -/
theorem sum_inv_of_primeFactors_subset (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (K : ℕ) :
    ∑ e ∈ Ioc 0 K with e.primeFactors ⊆ S, (e:ℝ)⁻¹ ≤ ∏ p ∈ S, (1 - (p:ℝ)⁻¹)⁻¹ := by
  classical
  let f : ℕ →* ℝ :=
    { toFun := fun n => (n:ℝ)⁻¹
      map_one' := by simp
      map_mul' := fun a b => by push_cast; rw [mul_inv] }
  have hf : ∀ {p : ℕ}, p.Prime → ‖f p‖ < 1 := by
    intro p hp
    have h2 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
    show ‖(p:ℝ)⁻¹‖ < 1
    rw [norm_inv, Real.norm_natCast]
    exact inv_lt_one_of_one_lt₀ h2
  obtain ⟨-, hsum⟩ := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    hf S
  rw [filter_true_of_mem hS] at hsum
  have hle := sum_le_hasSum
    (({e ∈ Ioc 0 K | e.primeFactors ⊆ S}).subtype (· ∈ Nat.factoredNumbers S))
    (fun i _ => by show 0 ≤ ((i : ℕ) : ℝ)⁻¹; positivity) hsum
  refine le_trans (le_of_eq ?_) hle
  rw [sum_subtype_of_mem (f := fun e : ℕ => f e)]
  · rfl
  · intro e he
    obtain ⟨-, he2⟩ := mem_filter.mp he
    rw [Nat.mem_factoredNumbers']
    intro p hp hpe
    by_cases he0 : e = 0
    · have : e.primeFactors = ∅ := by simp [he0]
      have he1 := (mem_Ioc.mp (mem_filter.mp he).1).1
      omega
    · exact he2 (Nat.mem_primeFactors.mpr ⟨hp, hpe, he0⟩)

/-- A product over distinct integers at least two is controlled by their number. -/
theorem prod_inv_one_sub_inv_le (S : Finset ℕ) (hS : ∀ p ∈ S, 2 ≤ p) :
    ∏ p ∈ S, (1 - (p:ℝ)⁻¹)⁻¹ ≤ S.card + 1 := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a s hmax ih =>
    have ha : a ∉ s := fun h => lt_irrefl a (hmax a h)
    have hs2 : ∀ p ∈ s, 2 ≤ p := fun p hp => hS p (mem_insert_of_mem hp)
    have ha2 : 2 ≤ a := hS a (mem_insert_self a s)
    have hcard : s.card + 2 ≤ a := by
      have hsub : s ⊆ Ico 2 a := fun p hp => mem_Ico.mpr ⟨hs2 p hp, hmax p hp⟩
      have := card_le_card hsub
      rw [Nat.card_Ico] at this
      omega
    have hcardR : (s.card : ℝ) + 2 ≤ a := by exact_mod_cast hcard
    have hc0 : (0:ℝ) ≤ s.card := Nat.cast_nonneg _
    have hapos : (0:ℝ) < a := by linarith
    have hgap : 0 < 1 - (a:ℝ)⁻¹ := by
      have : (a:ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      linarith
    rw [prod_insert ha, card_insert_of_notMem ha]
    have hprod_nonneg : 0 ≤ ∏ p ∈ s, (1 - (p:ℝ)⁻¹)⁻¹ := by
      refine prod_nonneg fun p hp => inv_nonneg.mpr ?_
      have h2 : (2:ℝ) ≤ p := by exact_mod_cast hs2 p hp
      have : (p:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      linarith
    calc (1 - (a:ℝ)⁻¹)⁻¹ * ∏ p ∈ s, (1 - (p:ℝ)⁻¹)⁻¹
        ≤ (1 - (a:ℝ)⁻¹)⁻¹ * (s.card + 1) :=
          mul_le_mul_of_nonneg_left (ih hs2) (inv_nonneg.mpr hgap.le)
      _ ≤ ((s.card + 1 : ℕ) : ℝ) + 1 := by
          rw [inv_mul_le_iff₀ hgap]
          push_cast
          have h1 : (a:ℝ)⁻¹ * ((s.card : ℝ) + 2) ≤ 1 := by
            rw [inv_mul_le_iff₀ hapos]
            linarith
          nlinarith

theorem card_primeFactors_le (q : ℕ) (hq : 0 < q) :
    (q.primeFactors.card : ℝ) ≤ 2 * Real.log q := by
  have h1 : 2 ^ q.primeFactors.card ≤ q := by
    calc 2 ^ q.primeFactors.card ≤ ∏ p ∈ q.primeFactors, p :=
          pow_card_le_prod _ _ _ fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ q := Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)
  have h2 : ((2:ℝ) ^ q.primeFactors.card) ≤ q := by exact_mod_cast h1
  have h3 := Real.log_le_log (by positivity) h2
  rw [Real.log_pow] at h3
  have h4 : (1:ℝ) / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hc : (0:ℝ) ≤ q.primeFactors.card := Nat.cast_nonneg _
  nlinarith

/-- The reciprocal sum of the integers supported on the primes of `q`. -/
theorem sum_inv_primeFactors_subset_le (q K : ℕ) (hq : 0 < q) :
    ∑ e ∈ Ioc 0 K with e.primeFactors ⊆ q.primeFactors, (e:ℝ)⁻¹ ≤ 2 * Real.log q + 1 :=
  (sum_inv_of_primeFactors_subset _ (fun _ hp => Nat.prime_of_mem_primeFactors hp) K).trans
    ((prod_inv_one_sub_inv_le _ fun _ hp => (Nat.prime_of_mem_primeFactors hp).two_le).trans
      (by linarith [card_primeFactors_le q hq]))

end DyadicSign.PrimeRotation
