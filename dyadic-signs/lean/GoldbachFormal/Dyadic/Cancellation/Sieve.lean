import GoldbachFormal.Dyadic.Cancellation.Arithmetic

/-!
# Selberg's upper bound sieve

For a modulus `q` and a level `z`, the sieving moduli are the squarefree `d ≤ z`
coprime to `q`. With `G = ∑ 1/φ(d)` over these moduli, Selberg's weights `λ_d`
satisfy `λ_1 = 1`, `|λ_d| ≤ d` and `∑ λ_{d₁} λ_{d₂} / lcm(d₁, d₂) = 1/G`. For a
finite set whose multiples of `D` number `X/D` up to an error of at most one, the
elements with no prime factor `p ≤ z`, `p ∤ q`, number at most `X/G + z⁴`.
-/

open Finset
open ArithmeticFunction hiding log
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace DyadicSign.PrimeRotation

/-- The squarefree moduli up to `z` coprime to `q`. -/
def sieveSet (q z : ℕ) : Finset ℕ := {d ∈ Ioc 0 z | Squarefree d ∧ d.Coprime q}

theorem mem_sieveSet {q z d : ℕ} :
    d ∈ sieveSet q z ↔ (0 < d ∧ d ≤ z) ∧ Squarefree d ∧ d.Coprime q := by
  simp [sieveSet]

theorem one_mem_sieveSet {q z : ℕ} (hz : 1 ≤ z) : 1 ∈ sieveSet q z := by
  simp [mem_sieveSet, hz]

theorem sieveSet_pos {q z d : ℕ} (hd : d ∈ sieveSet q z) : 0 < d := (mem_sieveSet.mp hd).1.1

theorem sieveSet_le {q z d : ℕ} (hd : d ∈ sieveSet q z) : d ≤ z := (mem_sieveSet.mp hd).1.2

theorem sieveSet_dvd_closed {q z d e : ℕ} (he : e ∈ sieveSet q z) (hd : d ∣ e) :
    d ∈ sieveSet q z := by
  obtain ⟨⟨he0, hez⟩, hsq, hcop⟩ := mem_sieveSet.mp he
  exact mem_sieveSet.mpr ⟨⟨Nat.pos_of_dvd_of_pos hd he0, (Nat.le_of_dvd he0 hd).trans hez⟩,
    hsq.squarefree_of_dvd hd, Nat.Coprime.coprime_dvd_left hd hcop⟩

/-- Selberg's `G`. -/
noncomputable def sieveG (q z : ℕ) : ℝ := ∑ d ∈ sieveSet q z, (1 / (d.totient : ℝ))

theorem one_le_sieveG {q z : ℕ} (hz : 1 ≤ z) : 1 ≤ sieveG q z := by
  have h := single_le_sum (f := fun d : ℕ => (1 / (d.totient : ℝ)))
    (fun d _ => by positivity) (one_mem_sieveSet (q := q) hz)
  simpa [sieveG] using h

theorem sieveG_pos {q z : ℕ} (hz : 1 ≤ z) : 0 < sieveG q z :=
  lt_of_lt_of_le one_pos (one_le_sieveG hz)

/-- The diagonal variables of Selberg's quadratic form. -/
noncomputable def sieveY (q z e : ℕ) : ℝ := ((μ e : ℤ) : ℝ) / ((e.totient : ℝ) * sieveG q z)

/-- Selberg's weights. -/
noncomputable def sieveLam (q z d : ℕ) : ℝ :=
  d * ∑ e ∈ sieveSet q z with d ∣ e, ((μ (e / d) : ℤ) : ℝ) * sieveY q z e

private theorem sum_divisors_moebius (n : ℕ) :
    ∑ t ∈ n.divisors, ((μ t : ℤ) : ℝ) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun F : ArithmeticFunction ℝ => F n) (coe_moebius_mul_coe_zeta (R := ℝ))
  simp only [coe_mul_zeta_apply, one_apply, intCoe_apply] at h
  exact h

/-- Möbius inversion on the interval `[e, f]` of the divisor lattice. -/
theorem sum_divisors_filter_dvd_moebius {f : ℕ} (hf : f ≠ 0) (e : ℕ) :
    ∑ d ∈ f.divisors with e ∣ d, ((μ (f / d) : ℤ) : ℝ) = if f = e then 1 else 0 := by
  by_cases he : e ∣ f
  · obtain ⟨n, rfl⟩ := he
    have he0 : 0 < e := Nat.pos_of_ne_zero (left_ne_zero_of_mul hf)
    have hn0 : n ≠ 0 := right_ne_zero_of_mul hf
    have h1 : ∑ d ∈ (e * n).divisors with e ∣ d, ((μ (e * n / d) : ℤ) : ℝ) =
        ∑ t ∈ n.divisors, ((μ (n / t) : ℤ) : ℝ) := by
      refine sum_nbij' (fun d => d / e) (fun t => e * t) ?_ ?_ ?_ ?_ ?_
      · intro d hd
        obtain ⟨hd1, c, rfl⟩ := mem_filter.mp hd
        rw [Nat.mul_div_cancel_left c he0]
        exact Nat.mem_divisors.mpr
          ⟨Nat.dvd_of_mul_dvd_mul_left he0 (Nat.mem_divisors.mp hd1).1, hn0⟩
      · intro t ht
        exact mem_filter.mpr ⟨Nat.mem_divisors.mpr
          ⟨Nat.mul_dvd_mul_left e (Nat.mem_divisors.mp ht).1, hf⟩, dvd_mul_right e t⟩
      · intro d hd
        exact Nat.mul_div_cancel' (mem_filter.mp hd).2
      · intro t _
        exact Nat.mul_div_cancel_left t he0
      · intro d hd
        obtain ⟨-, c, rfl⟩ := mem_filter.mp hd
        rw [Nat.mul_div_cancel_left c he0, Nat.mul_div_mul_left n c he0]
    rw [h1, Nat.sum_div_divisors n (fun t => ((μ t : ℤ) : ℝ)), sum_divisors_moebius]
    refine if_congr ?_ rfl rfl
    constructor
    · rintro rfl
      rw [mul_one]
    · intro h
      exact Nat.eq_of_mul_eq_mul_left he0 (by rw [h, mul_one])
  · have hempty : {d ∈ f.divisors | e ∣ d} = ∅ := by
      rw [filter_eq_empty_iff]
      intro d hd hed
      exact he (hed.trans (Nat.mem_divisors.mp hd).1)
    rw [hempty, sum_empty, if_neg]
    rintro rfl
    exact he dvd_rfl

theorem sieveLam_div {q z d : ℕ} (hd : 0 < d) :
    sieveLam q z d / d = ∑ f ∈ sieveSet q z with d ∣ f, ((μ (f / d) : ℤ) : ℝ) * sieveY q z f := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [sieveLam, mul_comm, mul_div_assoc, div_self hd0, mul_one]

/-- The change of variables `y_e = ∑_{e ∣ d} λ_d / d`. -/
theorem sum_sieveLam_div {q z e : ℕ} (he : e ∈ sieveSet q z) :
    ∑ d ∈ sieveSet q z with e ∣ d, sieveLam q z d / d = sieveY q z e := by
  have h1 : ∑ d ∈ sieveSet q z with e ∣ d, sieveLam q z d / d =
      ∑ d ∈ sieveSet q z, ∑ f ∈ sieveSet q z,
        if e ∣ d ∧ d ∣ f then ((μ (f / d) : ℤ) : ℝ) * sieveY q z f else 0 := by
    rw [sum_filter]
    refine sum_congr rfl fun d hd => ?_
    by_cases hed : e ∣ d
    · rw [if_pos hed, sieveLam_div (sieveSet_pos hd), sum_filter]
      exact sum_congr rfl fun f _ => by simp [hed]
    · rw [if_neg hed]
      exact (sum_eq_zero fun f _ => by simp [hed]).symm
  rw [h1, sum_comm]
  have h2 : ∀ f ∈ sieveSet q z,
      (∑ d ∈ sieveSet q z, if e ∣ d ∧ d ∣ f then ((μ (f / d) : ℤ) : ℝ) * sieveY q z f else 0) =
        if f = e then sieveY q z f else 0 := by
    intro f hf
    have hf0 : f ≠ 0 := (sieveSet_pos hf).ne'
    have hset : {d ∈ sieveSet q z | e ∣ d ∧ d ∣ f} = {d ∈ f.divisors | e ∣ d} := by
      ext d
      simp only [mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨-, h1, h2⟩
        exact ⟨⟨h2, hf0⟩, h1⟩
      · rintro ⟨⟨h2, -⟩, h1⟩
        exact ⟨sieveSet_dvd_closed hf h2, h1, h2⟩
    rw [← sum_filter, hset, ← sum_mul, sum_divisors_filter_dvd_moebius hf0]
    split_ifs <;> simp
  rw [sum_congr rfl h2, sum_ite_eq' _ e, if_pos he]

private theorem moebius_sq_real {e : ℕ} (he : Squarefree e) :
    ((μ e : ℤ) : ℝ) * ((μ e : ℤ) : ℝ) = 1 := by
  have h := moebius_sq_eq_one_of_squarefree he
  have h' : ((μ e : ℤ) : ℝ) ^ 2 = 1 := by exact_mod_cast h
  rw [← sq]
  exact h'

private theorem abs_moebius_real_le (e : ℕ) : |((μ e : ℤ) : ℝ)| ≤ 1 := by
  have h := abs_moebius_le_one (n := e)
  exact_mod_cast h

private theorem totient_pos_real {q z e : ℕ} (he : e ∈ sieveSet q z) : (0:ℝ) < e.totient := by
  exact_mod_cast Nat.totient_pos.mpr (sieveSet_pos he)

theorem sieveLam_one {q z : ℕ} (hz : 1 ≤ z) : sieveLam q z 1 = 1 := by
  have hG := sieveG_pos (q := q) hz
  rw [sieveLam, Nat.cast_one, one_mul]
  have h1 : ∑ e ∈ sieveSet q z with 1 ∣ e, ((μ (e / 1) : ℤ) : ℝ) * sieveY q z e =
      ∑ e ∈ sieveSet q z, (1 / (e.totient : ℝ)) / sieveG q z := by
    rw [filter_true_of_mem fun e _ => one_dvd e]
    refine sum_congr rfl fun e he => ?_
    have hφ := totient_pos_real he
    rw [Nat.div_one, sieveY, ← mul_div_assoc, moebius_sq_real (mem_sieveSet.mp he).2.1]
    field_simp
  rw [h1, ← sum_div, ← sieveG, div_self hG.ne']

theorem abs_sieveLam_le {q z : ℕ} (hz : 1 ≤ z) (d : ℕ) : |sieveLam q z d| ≤ d := by
  have hG := sieveG_pos (q := q) hz
  rw [sieveLam, abs_mul, Nat.abs_cast]
  refine mul_le_of_le_one_right (Nat.cast_nonneg d) ?_
  calc |∑ e ∈ sieveSet q z with d ∣ e, ((μ (e / d) : ℤ) : ℝ) * sieveY q z e|
      ≤ ∑ e ∈ sieveSet q z with d ∣ e, |((μ (e / d) : ℤ) : ℝ) * sieveY q z e| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ e ∈ sieveSet q z with d ∣ e, (1 / (e.totient : ℝ)) / sieveG q z := by
        refine sum_le_sum fun e he => ?_
        have hφ := totient_pos_real (mem_filter.mp he).1
        rw [abs_mul, sieveY, abs_div, abs_of_pos (mul_pos hφ hG), div_div]
        calc |((μ (e / d) : ℤ) : ℝ)| * (|((μ e : ℤ) : ℝ)| / ((e.totient : ℝ) * sieveG q z))
            ≤ 1 * (1 / ((e.totient : ℝ) * sieveG q z)) :=
              mul_le_mul (abs_moebius_real_le _) (div_le_div_of_nonneg_right
                (abs_moebius_real_le _) (mul_pos hφ hG).le) (by positivity) zero_le_one
          _ = 1 / ((e.totient : ℝ) * sieveG q z) := one_mul _
    _ ≤ ∑ e ∈ sieveSet q z, (1 / (e.totient : ℝ)) / sieveG q z :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun e _ _ => by positivity
    _ = 1 := by rw [← sum_div, ← sieveG, div_self hG.ne']

/-- Selberg's diagonalisation: the quadratic form takes the value `1/G`. -/
theorem sum_sieveLam_mul_div_lcm {q z : ℕ} (hz : 1 ≤ z) :
    ∑ d₁ ∈ sieveSet q z, ∑ d₂ ∈ sieveSet q z,
      sieveLam q z d₁ * sieveLam q z d₂ / (Nat.lcm d₁ d₂ : ℝ) = 1 / sieveG q z := by
  have hG := sieveG_pos (q := q) hz
  have hterm : ∀ d₁ ∈ sieveSet q z, ∀ d₂ ∈ sieveSet q z,
      sieveLam q z d₁ * sieveLam q z d₂ / (Nat.lcm d₁ d₂ : ℝ) =
        ∑ e ∈ sieveSet q z, (e.totient : ℝ) *
          ((if e ∣ d₁ then sieveLam q z d₁ / d₁ else 0) *
            (if e ∣ d₂ then sieveLam q z d₂ / d₂ else 0)) := by
    intro d₁ h₁ d₂ h₂
    have p₁ : (0:ℝ) < d₁ := by exact_mod_cast sieveSet_pos h₁
    have p₂ : (0:ℝ) < d₂ := by exact_mod_cast sieveSet_pos h₂
    have hg0 : 0 < Nat.gcd d₁ d₂ := Nat.gcd_pos_of_pos_left _ (sieveSet_pos h₁)
    have hlcm : (Nat.lcm d₁ d₂ : ℝ) = (d₁ : ℝ) * d₂ / (Nat.gcd d₁ d₂ : ℝ) := by
      have h := Nat.gcd_mul_lcm d₁ d₂
      have h' : (Nat.gcd d₁ d₂ : ℝ) * (Nat.lcm d₁ d₂ : ℝ) = (d₁ : ℝ) * d₂ := by exact_mod_cast h
      have hgR : (0:ℝ) < Nat.gcd d₁ d₂ := by exact_mod_cast hg0
      field_simp
      linarith
    have hgcd : (Nat.gcd d₁ d₂ : ℝ) =
        ∑ e ∈ sieveSet q z, if e ∣ d₁ ∧ e ∣ d₂ then (e.totient : ℝ) else 0 := by
      have hset : {e ∈ sieveSet q z | e ∣ d₁ ∧ e ∣ d₂} = (Nat.gcd d₁ d₂).divisors := by
        ext e
        simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
        constructor
        · rintro ⟨-, h⟩
          exact ⟨h, hg0.ne'⟩
        · rintro ⟨h, -⟩
          exact ⟨sieveSet_dvd_closed h₁ h.1, h⟩
      rw [← sum_filter, hset]
      exact_mod_cast (Nat.sum_totient (Nat.gcd d₁ d₂)).symm
    have hrew : sieveLam q z d₁ * sieveLam q z d₂ / (Nat.lcm d₁ d₂ : ℝ) =
        (sieveLam q z d₁ / d₁) * (sieveLam q z d₂ / d₂) * (Nat.gcd d₁ d₂ : ℝ) := by
      rw [hlcm]
      have hgR : (0:ℝ) < Nat.gcd d₁ d₂ := by exact_mod_cast hg0
      field_simp
    rw [hrew, hgcd, mul_sum]
    refine sum_congr rfl fun e _ => ?_
    by_cases c₁ : e ∣ d₁ <;> by_cases c₂ : e ∣ d₂ <;> simp [c₁, c₂]
    ring
  rw [sum_congr rfl fun d₁ h₁ => sum_congr rfl fun d₂ h₂ => hterm d₁ h₁ d₂ h₂]
  have hswap : ∑ d₁ ∈ sieveSet q z, ∑ d₂ ∈ sieveSet q z, ∑ e ∈ sieveSet q z,
      (e.totient : ℝ) * ((if e ∣ d₁ then sieveLam q z d₁ / d₁ else 0) *
        (if e ∣ d₂ then sieveLam q z d₂ / d₂ else 0)) =
      ∑ e ∈ sieveSet q z, (e.totient : ℝ) * (sieveY q z e * sieveY q z e) := by
    rw [sum_congr rfl fun d₁ _ => sum_comm (s := sieveSet q z) (t := sieveSet q z), sum_comm]
    refine sum_congr rfl fun e he => ?_
    rw [← sum_sieveLam_div he, sum_filter, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun d₁ _ => ?_
    rw [mul_sum]
  rw [hswap]
  have hval : ∀ e ∈ sieveSet q z, (e.totient : ℝ) * (sieveY q z e * sieveY q z e) =
      (1 / (e.totient : ℝ)) / (sieveG q z * sieveG q z) := by
    intro e he
    have hφ := totient_pos_real he
    have hsq := moebius_sq_real (mem_sieveSet.mp he).2.1
    rw [sieveY, div_mul_div_comm, hsq]
    field_simp
  rw [sum_congr rfl hval, ← sum_div, ← sieveG]
  field_simp

theorem sum_abs_sieveLam_le {q z : ℕ} (hz : 1 ≤ z) :
    ∑ d ∈ sieveSet q z, |sieveLam q z d| ≤ (z:ℝ) ^ 2 := by
  calc ∑ d ∈ sieveSet q z, |sieveLam q z d| ≤ ∑ d ∈ sieveSet q z, (z:ℝ) :=
        sum_le_sum fun d hd => (abs_sieveLam_le hz d).trans (by exact_mod_cast sieveSet_le hd)
    _ = (sieveSet q z).card * (z:ℝ) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (z:ℝ) * z := by
        refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg z)
        have h : (sieveSet q z).card ≤ (Ioc 0 z).card := card_le_card (filter_subset _ _)
        rw [Nat.card_Ioc, Nat.sub_zero] at h
        exact_mod_cast h
    _ = (z:ℝ) ^ 2 := by ring

/-- Selberg's upper bound sieve for a finite set of integers. -/
theorem selberg_sieve {q z : ℕ} (hz : 1 ≤ z) (A : Finset ℕ) (X : ℝ)
    (hA : ∀ d₁ ∈ sieveSet q z, ∀ d₂ ∈ sieveSet q z,
      |(#{n ∈ A | Nat.lcm d₁ d₂ ∣ n} : ℝ) - X / (Nat.lcm d₁ d₂ : ℝ)| ≤ 1) :
    (#{n ∈ A | ∀ d ∈ sieveSet q z, d ∣ n → d = 1} : ℝ) ≤ X / sieveG q z + (z:ℝ) ^ 4 := by
  let w : ℕ → ℝ := fun n => ∑ d ∈ sieveSet q z, if d ∣ n then sieveLam q z d else 0
  have hw1 : ∀ n ∈ {n ∈ A | ∀ d ∈ sieveSet q z, d ∣ n → d = 1}, w n ^ 2 = 1 := by
    intro n hn
    have hsift := (mem_filter.mp hn).2
    have : w n = sieveLam q z 1 := by
      simp only [w]
      rw [sum_eq_single_of_mem 1 (one_mem_sieveSet hz)]
      · simp
      · intro d hd hd1
        rw [if_neg]
        exact fun hdn => hd1 (hsift d hd hdn)
    rw [this, sieveLam_one hz, one_pow]
  have hstep1 : (#{n ∈ A | ∀ d ∈ sieveSet q z, d ∣ n → d = 1} : ℝ) ≤ ∑ n ∈ A, w n ^ 2 := by
    calc (#{n ∈ A | ∀ d ∈ sieveSet q z, d ∣ n → d = 1} : ℝ)
        = ∑ n ∈ {n ∈ A | ∀ d ∈ sieveSet q z, d ∣ n → d = 1}, w n ^ 2 := by
          rw [sum_congr rfl hw1, sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ∑ n ∈ A, w n ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
  have hstep2 : ∑ n ∈ A, w n ^ 2 = ∑ d₁ ∈ sieveSet q z, ∑ d₂ ∈ sieveSet q z,
      sieveLam q z d₁ * sieveLam q z d₂ * (#{n ∈ A | Nat.lcm d₁ d₂ ∣ n} : ℝ) := by
    have hexp : ∀ n ∈ A, w n ^ 2 = ∑ d₁ ∈ sieveSet q z, ∑ d₂ ∈ sieveSet q z,
        if Nat.lcm d₁ d₂ ∣ n then sieveLam q z d₁ * sieveLam q z d₂ else 0 := by
      intro n _
      simp only [w]
      rw [sq, sum_mul_sum]
      refine sum_congr rfl fun d₁ _ => sum_congr rfl fun d₂ _ => ?_
      by_cases c₁ : d₁ ∣ n <;> by_cases c₂ : d₂ ∣ n <;> simp [Nat.lcm_dvd_iff, c₁, c₂]
    rw [sum_congr rfl hexp, sum_comm]
    refine sum_congr rfl fun d₁ _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun d₂ _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  have hstep3 : ∀ d₁ ∈ sieveSet q z, ∀ d₂ ∈ sieveSet q z,
      sieveLam q z d₁ * sieveLam q z d₂ * (#{n ∈ A | Nat.lcm d₁ d₂ ∣ n} : ℝ) ≤
        X * (sieveLam q z d₁ * sieveLam q z d₂ / (Nat.lcm d₁ d₂ : ℝ)) +
          |sieveLam q z d₁| * |sieveLam q z d₂| := by
    intro d₁ h₁ d₂ h₂
    have h := hA d₁ h₁ d₂ h₂
    set c := (#{n ∈ A | Nat.lcm d₁ d₂ ∣ n} : ℝ)
    set L := (Nat.lcm d₁ d₂ : ℝ)
    have e : sieveLam q z d₁ * sieveLam q z d₂ * c =
        X * (sieveLam q z d₁ * sieveLam q z d₂ / L) +
          sieveLam q z d₁ * sieveLam q z d₂ * (c - X / L) := by ring
    rw [e]
    have hb : sieveLam q z d₁ * sieveLam q z d₂ * (c - X / L) ≤
        |sieveLam q z d₁| * |sieveLam q z d₂| := by
      calc sieveLam q z d₁ * sieveLam q z d₂ * (c - X / L)
          ≤ |sieveLam q z d₁ * sieveLam q z d₂ * (c - X / L)| := le_abs_self _
        _ = |sieveLam q z d₁| * |sieveLam q z d₂| * |c - X / L| := by rw [abs_mul, abs_mul]
        _ ≤ |sieveLam q z d₁| * |sieveLam q z d₂| * 1 :=
            mul_le_mul_of_nonneg_left h (by positivity)
        _ = |sieveLam q z d₁| * |sieveLam q z d₂| := mul_one _
    linarith
  calc (#{n ∈ A | ∀ d ∈ sieveSet q z, d ∣ n → d = 1} : ℝ) ≤ ∑ n ∈ A, w n ^ 2 := hstep1
    _ = ∑ d₁ ∈ sieveSet q z, ∑ d₂ ∈ sieveSet q z,
          sieveLam q z d₁ * sieveLam q z d₂ * (#{n ∈ A | Nat.lcm d₁ d₂ ∣ n} : ℝ) := hstep2
    _ ≤ ∑ d₁ ∈ sieveSet q z, ∑ d₂ ∈ sieveSet q z,
          (X * (sieveLam q z d₁ * sieveLam q z d₂ / (Nat.lcm d₁ d₂ : ℝ)) +
            |sieveLam q z d₁| * |sieveLam q z d₂|) :=
        sum_le_sum fun d₁ h₁ => sum_le_sum fun d₂ h₂ => hstep3 d₁ h₁ d₂ h₂
    _ = X * (1 / sieveG q z) + (∑ d ∈ sieveSet q z, |sieveLam q z d|) ^ 2 := by
        have e1 : ∑ d₁ ∈ sieveSet q z, ∑ d₂ ∈ sieveSet q z,
            X * (sieveLam q z d₁ * sieveLam q z d₂ / (Nat.lcm d₁ d₂ : ℝ)) =
              X * (1 / sieveG q z) := by
          rw [← sum_sieveLam_mul_div_lcm hz, mul_sum]
          refine sum_congr rfl fun d₁ _ => ?_
          rw [mul_sum]
        have e2 : ∑ d₁ ∈ sieveSet q z, ∑ d₂ ∈ sieveSet q z,
            |sieveLam q z d₁| * |sieveLam q z d₂| =
              (∑ d ∈ sieveSet q z, |sieveLam q z d|) ^ 2 := by
          rw [sq, sum_mul_sum]
        rw [← e1, ← e2, ← sum_add_distrib]
        refine sum_congr rfl fun d₁ _ => ?_
        rw [← sum_add_distrib]
    _ ≤ X / sieveG q z + (z:ℝ) ^ 4 := by
        have h1 := sum_abs_sieveLam_le (q := q) hz
        have h0 : 0 ≤ ∑ d ∈ sieveSet q z, |sieveLam q z d| := sum_nonneg fun _ _ => abs_nonneg _
        have h2 : (∑ d ∈ sieveSet q z, |sieveLam q z d|) ^ 2 ≤ ((z:ℝ) ^ 2) ^ 2 :=
          pow_le_pow_left₀ h0 h1 2
        have h3 : ((z:ℝ) ^ 2) ^ 2 = (z:ℝ) ^ 4 := by ring
        rw [mul_one_div]
        linarith

/-- The number of elements of a residue class in an interval of length `H`. -/
theorem abs_card_modEq_sub_le (x H : ℕ) {r : ℕ} (hr : 0 < r) (v : ℕ) :
    |(#{n ∈ Ioc x (x + H) | n ≡ v [MOD r]} : ℝ) - (H:ℝ) / r| ≤ 1 := by
  have h := Nat.Ioc_filter_modEq_card x (x + H) hr v
  set s : ℚ := ((x:ℚ) - v) / r with hs
  set t : ℚ := (((x + H : ℕ) : ℚ) - v) / r with ht
  have hrQ : (0:ℚ) < r := by exact_mod_cast hr
  have hts : t = s + (H:ℚ) / r := by
    rw [hs, ht]
    push_cast
    field_simp
    ring
  have hH : (0:ℚ) ≤ (H:ℚ) / r := by positivity
  have hmono : ⌊s⌋ ≤ ⌊t⌋ := Int.floor_mono (by linarith)
  rw [max_eq_left (sub_nonneg.mpr hmono)] at h
  have hQ : ((#{n ∈ Ioc x (x + H) | n ≡ v [MOD r]} : ℕ) : ℚ) = (⌊t⌋ : ℚ) - (⌊s⌋ : ℚ) := by
    exact_mod_cast h
  have b1 := Int.floor_le s
  have b2 := Int.lt_floor_add_one s
  have b3 := Int.floor_le t
  have b4 := Int.lt_floor_add_one t
  have hQabs : |((#{n ∈ Ioc x (x + H) | n ≡ v [MOD r]} : ℕ) : ℚ) - (H:ℚ) / r| ≤ 1 := by
    rw [hQ, abs_le]
    constructor <;> linarith
  have hR := (Rat.cast_le (K := ℝ)).mpr hQabs
  simpa using hR

/-- Upper bound sieve for the primes of a residue class in an interval. -/
theorem card_primes_modEq_le {q : ℕ} (hq : 0 < q) (u x H : ℕ) {z : ℕ} (hz : 1 ≤ z) :
    (#{p ∈ Ioc x (x + H) | p.Prime ∧ p ≡ u [MOD q]} : ℝ) ≤
      ((H:ℝ) / q) / sieveG q z + (z:ℝ) ^ 4 + z := by
  set A := {n ∈ Ioc x (x + H) | n ≡ u [MOD q]} with hAdef
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  have hA : ∀ d₁ ∈ sieveSet q z, ∀ d₂ ∈ sieveSet q z,
      |(#{n ∈ A | Nat.lcm d₁ d₂ ∣ n} : ℝ) - ((H:ℝ) / q) / (Nat.lcm d₁ d₂ : ℝ)| ≤ 1 := by
    intro d₁ h₁ d₂ h₂
    set D := Nat.lcm d₁ d₂ with hD
    have hD0 : 0 < D := Nat.lcm_pos (sieveSet_pos h₁) (sieveSet_pos h₂)
    have hcop : q.Coprime D := by
      have h12 : (d₁ * d₂).Coprime q :=
        Nat.Coprime.mul_left (mem_sieveSet.mp h₁).2.2 (mem_sieveSet.mp h₂).2.2
      exact (Nat.Coprime.coprime_dvd_left (Nat.lcm_dvd_mul d₁ d₂) h12).symm
    obtain ⟨w, hw1, hw2⟩ := Nat.chineseRemainder hcop u 0
    have hset : {n ∈ A | D ∣ n} = {n ∈ Ioc x (x + H) | n ≡ w [MOD q * D]} := by
      ext n
      simp only [hAdef, mem_filter]
      rw [← Nat.modEq_and_modEq_iff_modEq_mul hcop]
      constructor
      · rintro ⟨⟨hn, hnu⟩, hDn⟩
        exact ⟨hn, hnu.trans hw1.symm, ((Nat.modEq_zero_iff_dvd).mpr hDn).trans hw2.symm⟩
      · rintro ⟨hn, hnq, hnD⟩
        exact ⟨⟨hn, hnq.trans hw1⟩, (Nat.modEq_zero_iff_dvd).mp (hnD.trans hw2)⟩
    rw [hset]
    have h := abs_card_modEq_sub_le x H (Nat.mul_pos hq hD0) w
    have e : (H:ℝ) / q / (D:ℝ) = (H:ℝ) / ((q * D : ℕ) : ℝ) := by
      rw [Nat.cast_mul, div_div]
    rw [e]
    exact h
  have hsieve := selberg_sieve hz A ((H:ℝ) / q) hA
  have hsub : {p ∈ Ioc x (x + H) | p.Prime ∧ p ≡ u [MOD q]} ⊆
      {n ∈ A | ∀ d ∈ sieveSet q z, d ∣ n → d = 1} ∪ Ioc 0 z := by
    intro p hp
    obtain ⟨hp1, hp2, hp3⟩ := mem_filter.mp hp
    rcases Nat.lt_or_ge z p with hzp | hzp
    · refine mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hp1, hp3⟩, ?_⟩)
      intro d hd hdp
      rcases (Nat.dvd_prime hp2).mp hdp with h | h
      · exact h
      · have := sieveSet_le hd
        omega
    · exact mem_union_right _ (mem_Ioc.mpr ⟨hp2.pos, hzp⟩)
  have hcard := (card_le_card hsub).trans (card_union_le _ _)
  rw [Nat.card_Ioc, Nat.sub_zero] at hcard
  have hcardR : (#{p ∈ Ioc x (x + H) | p.Prime ∧ p ≡ u [MOD q]} : ℝ) ≤
      (#{n ∈ A | ∀ d ∈ sieveSet q z, d ∣ n → d = 1} : ℝ) + z := by exact_mod_cast hcard
  linarith

end DyadicSign.PrimeRotation
