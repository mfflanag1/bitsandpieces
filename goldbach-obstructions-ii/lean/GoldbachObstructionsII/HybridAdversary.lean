import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Factors
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# Theorem C (Part 1, Tier-0 Algebraic & p-adic Core): Hybrid Odd-Prime-Exact Adversary `g_{P₀, χ}`

This module formalizes the elementary algebraic and `p`-adic core of Theorem C:
1. Definition and complete multiplicativity of the hybrid adversary `g_{P₀, χ}` on positive
   integers, agreeing with `-1` on all primes `p ≤ P₀` and with an even Dirichlet character
   `χ mod 2^r` (`3 ≤ r ≤ k`) on all primes `p > P₀`.
2. Zero odd-prime (and `p = 2`) multiplicativity defects for every prime `p ≤ P₀`.
3. The exact Ramaré identity on `𝒫`-squarefree integers (`𝒫 = [3, P₀] ∩ ℙ`).
4. Exact pointwise bilinear factorization on odd pairs `(u, v)` with `u v < 2^k`:
   `star (χ u) * g_{P₀, χ}(2^k - uv) * star (χ v) = ∏_{3 ≤ p ≤ P₀} (-star (χ p))^{v_p(2^k - uv)}`.
5. Exact `p`-adic local divisibility count on `(ZMod (p^s))²`:
   `#{(u, v) : p^r ∣ 2^k - uv} = p^{2s - r - 1} (p - 1)`.
6. Exact `p`-adic geometric series evaluation to the closed-form rational local factor
   `μ_p(z) = (1 - 1/p + (1 + z)/p²) / (1 + z/p)` for every unit-modulus `z ∈ ℂ` (`‖z‖ = 1`),
   and the universal lower bound `‖μ_p(z)‖ ≥ (1 - 1/p) / (1 + 1/p) > 0` for every prime `p ≥ 3`.
-/

open scoped BigOperators

namespace GoldbachObstructionsII.HybridAdversary

/-! ## Section 1: Definition, Complete Multiplicativity, Zero Defects, and Ramaré Identity -/

/-- The completely multiplicative hybrid adversary `g_{P₀, χ}` on `ℕ`:
`g_{P₀, χ}(0) = 0`, `g_{P₀, χ}(1) = 1`, `g_{P₀, χ}(p) = -1` for `p ≤ P₀`,
and `g_{P₀, χ}(p) = χ(p)` for `p > P₀`. -/
noncomputable def gHybrid (P₀ : ℕ) {r : ℕ} (χ : DirichletCharacter ℂ (2 ^ r)) (n : ℕ) : ℂ :=
  if n = 0 then 0
  else (n.primeFactorsList.map fun p => if p ≤ P₀ then (-1 : ℂ) else χ (p : ZMod (2 ^ r))).prod

lemma gHybrid_one (P₀ : ℕ) {r : ℕ} (χ : DirichletCharacter ℂ (2 ^ r)) :
    gHybrid P₀ χ 1 = 1 := by
  simp [gHybrid]

/-- `g_{P₀, χ}` is completely multiplicative on positive integers. -/
theorem gHybrid_mul (P₀ : ℕ) {r : ℕ} (χ : DirichletCharacter ℂ (2 ^ r))
    {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    gHybrid P₀ χ (a * b) = gHybrid P₀ χ a * gHybrid P₀ χ b := by
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  simp only [gHybrid, ha, hb, hab, ↓reduceIte]
  have hperm := (Nat.perm_primeFactorsList_mul ha hb).map
    (fun p => if p ≤ P₀ then (-1 : ℂ) else χ (p : ZMod (2 ^ r)))
  rw [hperm.prod_eq, List.map_append, List.prod_append]

lemma gHybrid_prime (P₀ : ℕ) {r : ℕ} (χ : DirichletCharacter ℂ (2 ^ r))
    {p : ℕ} (hp : p.Prime) :
    gHybrid P₀ χ p = if p ≤ P₀ then (-1 : ℂ) else χ (p : ZMod (2 ^ r)) := by
  simp [gHybrid, hp.ne_zero, Nat.primeFactorsList_prime hp]

/-- **Theorem C (Part 1.1 — Zero Prime Multiplicativity Defects for `p ≤ P₀`).**
For every prime `p ≤ P₀` (including `p = 2` and every odd prime `3 ≤ p ≤ P₀`) and every `a ≠ 0`,
`g_{P₀, χ}(p * a) = -g_{P₀, χ}(a)`. -/
theorem gHybrid_zero_defects (P₀ : ℕ) {r : ℕ} (χ : DirichletCharacter ℂ (2 ^ r))
    {p a : ℕ} (hp : p.Prime) (hle : p ≤ P₀) (ha : a ≠ 0) :
    gHybrid P₀ χ (p * a) = -gHybrid P₀ χ a := by
  rw [gHybrid_mul P₀ χ hp.ne_zero ha, gHybrid_prime P₀ χ hp, if_pos hle]
  ring

/-- The finite set of odd primes in `[3, P₀]` dividing `m`. -/
def oddPrimeFactorsBelow (P₀ m : ℕ) : Finset ℕ :=
  m.primeFactors.filter fun p => 3 ≤ p ∧ p ≤ P₀

/-- Number of distinct odd prime factors of `m` in `[3, P₀]`. -/
def omegaBelow (P₀ m : ℕ) : ℕ := (oddPrimeFactorsBelow P₀ m).card

/-- For a `[3, P₀]`-squarefree integer `m` and any `p ∈ oddPrimeFactorsBelow P₀ m`,
`ω_𝒫(m / p) + 1 = ω_𝒫(m)`. -/
lemma omegaBelow_div_add_one {P₀ m p : ℕ} (hm : m ≠ 0)
    (hp_mem : p ∈ oddPrimeFactorsBelow P₀ m)
    (hsq : ∀ q ∈ oddPrimeFactorsBelow P₀ m, ¬ q ^ 2 ∣ m) :
    omegaBelow P₀ (m / p) + 1 = omegaBelow P₀ m := by
  have hp_fac : p ∈ m.primeFactors := (Finset.mem_filter.mp hp_mem).1
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_fac
  have hp_dvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp_fac
  have hdiv_ne : m / p ≠ 0 := by
    intro h0
    have := Nat.mul_div_cancel' hp_dvd
    rw [h0, mul_zero] at this
    exact hm this.symm
  have hnot_dvd : ¬ p ∣ m / p := by
    intro hd
    apply hsq p hp_mem
    rcases hd with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    have hmul := Nat.mul_div_cancel' hp_dvd
    rw [hc] at hmul
    linarith [show p * (p * c) = p ^ 2 * c by ring]
  have herase : oddPrimeFactorsBelow P₀ (m / p) = (oddPrimeFactorsBelow P₀ m).erase p := by
    ext q
    simp only [oddPrimeFactorsBelow, Finset.mem_erase, Finset.mem_filter,
      Nat.mem_primeFactors, ne_eq, hm, hdiv_ne, not_false_eq_true, and_true]
    constructor
    · rintro ⟨⟨hq, hqdvd⟩, hq3, hqP⟩
      refine ⟨fun hqp => hnot_dvd (hqp ▸ hqdvd), ⟨hq, hqdvd.trans (Nat.div_dvd_of_dvd hp_dvd)⟩,
        hq3, hqP⟩
    · rintro ⟨hqp, ⟨hq, hqdvd⟩, hq3, hqP⟩
      refine ⟨⟨hq, ?_⟩, hq3, hqP⟩
      have hcop : Nat.Coprime q p := (Nat.coprime_primes hq hp_prime).mpr hqp
      have hmul := Nat.mul_div_cancel' hp_dvd
      rw [← hmul] at hqdvd
      exact (hcop.dvd_of_dvd_mul_left hqdvd)
  unfold omegaBelow
  rw [herase, Finset.card_erase_add_one hp_mem]

/-- **Theorem C (Part 1.1 — Exact Ramaré Identity on `𝒫`-Squarefree Integers).** -/
theorem gHybrid_ramare_identity (P₀ : ℕ) {r : ℕ} (χ : DirichletCharacter ℂ (2 ^ r))
    {m : ℕ} (hm : m ≠ 0)
    (hne : (oddPrimeFactorsBelow P₀ m).Nonempty)
    (hsq : ∀ q ∈ oddPrimeFactorsBelow P₀ m, ¬ q ^ 2 ∣ m) :
    gHybrid P₀ χ m =
      -∑ p ∈ oddPrimeFactorsBelow P₀ m,
        gHybrid P₀ χ (m / p) / ((omegaBelow P₀ (m / p) + 1 : ℕ) : ℂ) := by
  have hterm : ∀ p ∈ oddPrimeFactorsBelow P₀ m,
      gHybrid P₀ χ (m / p) / ((omegaBelow P₀ (m / p) + 1 : ℕ) : ℂ) =
        -gHybrid P₀ χ m / ((omegaBelow P₀ m : ℕ) : ℂ) := by
    intro p hp
    rw [omegaBelow_div_add_one hm hp hsq]
    have hp_fac := (Finset.mem_filter.mp hp).1
    have hp_prime := Nat.prime_of_mem_primeFactors hp_fac
    have hp_dvd := Nat.dvd_of_mem_primeFactors hp_fac
    have hp_le := (Finset.mem_filter.mp hp).2.2
    have hdiv_ne : m / p ≠ 0 := by
      intro h0
      have := Nat.mul_div_cancel' hp_dvd
      rw [h0, mul_zero] at this
      exact hm this.symm
    have hdef := gHybrid_zero_defects P₀ χ hp_prime hp_le hdiv_ne
    rw [Nat.mul_div_cancel' hp_dvd] at hdef
    have hneg : gHybrid P₀ χ (m / p) = -gHybrid P₀ χ m := by
      rw [hdef, neg_neg]
    rw [hneg]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hcard_ne : ((omegaBelow P₀ m : ℕ) : ℂ) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hne)
  unfold omegaBelow at hcard_ne ⊢
  field_simp [hcard_ne]

/-! ## Section 2: Exact Pointwise Bilinear Factorization (Eq. 5.2) -/

/-- Any unit in `ZMod n` (`n ≠ 0`) is mapped by `χ : DirichletCharacter ℂ n` to a complex number
of norm `1`, hence `star (χ u) * χ u = 1`. -/
lemma dirichlet_star_mul_self {n : ℕ} [NeZero n] (χ : DirichletCharacter ℂ n)
    {a : ZMod n} (ha : IsUnit a) :
    star (χ a) * χ a = 1 := by
  rcases ha with ⟨u, rfl⟩
  let d := Fintype.card (ZMod n)ˣ
  have hd : 0 < d := Fintype.card_pos
  have hpow : (χ u) ^ d = 1 := by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
  have hnorm_pow : ‖χ (u : ZMod n)‖ ^ d = 1 := by
    rw [← norm_pow, hpow, norm_one]
  have hnorm : ‖χ (u : ZMod n)‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg (χ (u : ZMod n))) (Nat.ne_of_gt hd)).mp hnorm_pow
  have hsq : star (χ (u : ZMod n)) * χ (u : ZMod n) = ((‖χ (u : ZMod n)‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hsq, hnorm]
  norm_num

lemma isUnit_odd_zmod_pow_two {r a : ℕ} (ha : Odd a) : IsUnit (a : ZMod (2 ^ r)) := by
  rw [ZMod.isUnit_iff_coprime]
  exact (Nat.odd_iff.mp ha |> fun h => Nat.coprime_two_right.mpr ha).pow_right r

lemma list_count_primeFactorsList {p m : ℕ} (hp : p.Prime) (hm : m ≠ 0) :
    m.primeFactorsList.count p = padicValNat p m := by
  haveI : Fact p.Prime := ⟨hp⟩
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hdvd : p ∣ m
    · rcases hdvd with ⟨k, rfl⟩
      have hk : k ≠ 0 := right_ne_zero_of_mul hm
      have hk_lt : k < p * k := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hk) hp.one_lt
      rw [(Nat.perm_primeFactorsList_mul hp.ne_zero hk).count_eq, List.count_append,
        Nat.primeFactorsList_prime hp, List.count_singleton_self, ih k hk_lt hk,
        padicValNat.mul hp.ne_zero hk, padicValNat.self hp.one_lt]
    · have h0 : padicValNat p m = 0 := padicValNat.eq_zero_of_not_dvd hdvd
      have hc0 : m.primeFactorsList.count p = 0 :=
        List.count_eq_zero.mpr fun hmem => hdvd (Nat.dvd_of_mem_primeFactorsList hmem)
      rw [h0, hc0]

/-- **Theorem C (Part 1.2 — Exact Pointwise Bilinear Factorization, Eq. (5.2)).**
For every even Dirichlet character `χ mod 2^r` (`3 ≤ r ≤ k`) and all odd `u, v` with `u v < 2^k`,
`star (χ u) * g_{P₀, χ}(2^k - uv) * star (χ v) = ∏_{3 ≤ p ≤ P₀ prime} (-star (χ p))^{v_p(2^k - uv)}`. -/
theorem gHybrid_bilinear_factorization
    {k r P₀ u v : ℕ} (hr : 3 ≤ r) (hrk : r ≤ k)
    (χ : DirichletCharacter ℂ (2 ^ r))
    (hEven : χ (-1) = 1) (hu : Odd u) (hv : Odd v) (huv : u * v < 2 ^ k) :
    star (χ u) * gHybrid P₀ χ (2 ^ k - u * v) * star (χ v) =
      ∏ p ∈ (Finset.Icc 3 P₀).filter Nat.Prime,
        (-star (χ p)) ^ (padicValNat p (2 ^ k - u * v)) := by
  haveI : NeZero (2 ^ r) := ⟨pow_ne_zero r (by norm_num)⟩
  set m := 2 ^ k - u * v with hm_def
  have hm_ne : m ≠ 0 := by omega
  have h2r_dvd : 2 ^ r ∣ 2 ^ k := Nat.pow_dvd_pow 2 hrk
  have hm_odd : Odd m := by
    have h2_dvd : 2 ∣ 2 ^ k := dvd_trans (by rw [show (2 : ℕ) = 2 ^ 1 by norm_num]; exact Nat.pow_dvd_pow 2 (by omega)) h2r_dvd
    rcases h2_dvd with ⟨q, hq⟩
    rcases hu.mul hv with ⟨t, ht⟩
    refine ⟨q - t - 1, ?_⟩
    omega
  -- Express `gHybrid P₀ χ m` as `χ m * ∏_{p ∈ primeFactorsList m} (if p ≤ P₀ then -star (χ p) else 1)`
  have hfactor : gHybrid P₀ χ m =
      χ (m : ZMod (2 ^ r)) *
        (m.primeFactorsList.map fun p => if p ≤ P₀ then -star (χ (p : ZMod (2 ^ r))) else 1).prod := by
    simp only [gHybrid, hm_ne, ↓reduceIte]
    have hchi_prod : ∀ l : List ℕ,
        χ (l.prod : ZMod (2 ^ r)) = (l.map fun p : ℕ => χ (p : ZMod (2 ^ r))).prod := by
      intro l
      induction l with
      | nil => simp
      | cons p ps ih =>
        simp only [List.prod_cons, List.map_cons, Nat.cast_mul, map_mul, ih]
    have hchi_m_list : χ (m : ZMod (2 ^ r)) =
        (m.primeFactorsList.map fun p : ℕ => χ (p : ZMod (2 ^ r))).prod := by
      conv_lhs => rw [← Nat.prod_primeFactorsList hm_ne]
      exact hchi_prod m.primeFactorsList
    rw [hchi_m_list]
    have hmul_list : ∀ l : List ℕ, (∀ p ∈ l, Odd p) →
        (l.map fun p : ℕ => if p ≤ P₀ then (-1 : ℂ) else χ (p : ZMod (2 ^ r))).prod =
          (l.map fun p : ℕ => χ (p : ZMod (2 ^ r))).prod *
            (l.map fun p : ℕ => if p ≤ P₀ then -star (χ (p : ZMod (2 ^ r))) else 1).prod := by
      intro l hl
      induction l with
      | nil => simp
      | cons p ps ih =>
        have hp_odd : Odd p := hl p (by simp)
        have hps_odd : ∀ q ∈ ps, Odd q := fun q hq => hl q (by simp [hq])
        simp only [List.map_cons, List.prod_cons, ih hps_odd]
        by_cases hle : p ≤ P₀
        · simp only [hle, ↓reduceIte]
          have hunit : χ (p : ZMod (2 ^ r)) * star (χ (p : ZMod (2 ^ r))) = 1 := by
            rw [mul_comm]
            exact dirichlet_star_mul_self χ (isUnit_odd_zmod_pow_two hp_odd)
          calc
            (-1 : ℂ) * ((ps.map fun p : ℕ => χ (p : ZMod (2 ^ r))).prod *
                (ps.map fun p : ℕ => if p ≤ P₀ then -star (χ (p : ZMod (2 ^ r))) else 1).prod)
              = -(χ (p : ZMod (2 ^ r)) * star (χ (p : ZMod (2 ^ r)))) *
                  ((ps.map fun p : ℕ => χ (p : ZMod (2 ^ r))).prod *
                    (ps.map fun p : ℕ => if p ≤ P₀ then -star (χ (p : ZMod (2 ^ r))) else 1).prod) := by
                  rw [hunit]
            _ = χ (p : ZMod (2 ^ r)) * (ps.map fun p : ℕ => χ (p : ZMod (2 ^ r))).prod *
                  (-star (χ (p : ZMod (2 ^ r))) *
                    (ps.map fun p : ℕ => if p ≤ P₀ then -star (χ (p : ZMod (2 ^ r))) else 1).prod) := by ring
        · simp only [hle, ↓reduceIte]
          ring
    refine hmul_list m.primeFactorsList fun p hp => ?_
    have hp_dvd : p ∣ m := Nat.dvd_of_mem_primeFactorsList hp
    exact hm_odd.of_dvd_nat hp_dvd
  -- Compute `χ m = χ u * χ v` via `m ≡ -u*v (mod 2^r)` and `χ (-1) = 1`
  have hchi_m : χ m = χ u * χ v := by
    have hcast : (m : ZMod (2 ^ r)) = (-1 : ZMod (2 ^ r)) * ((u : ZMod (2 ^ r)) * (v : ZMod (2 ^ r))) := by
      rw [hm_def, Nat.cast_sub huv.le]
      have h2k0 : ((2 ^ k : ℕ) : ZMod (2 ^ r)) = 0 :=
        (ZMod.natCast_eq_zero_iff (2 ^ k) (2 ^ r)).mpr h2r_dvd
      rw [h2k0, zero_sub, Nat.cast_mul, neg_one_mul]
    rw [hcast, map_mul, map_mul, hEven, one_mul]
  -- Cancel `star (χ u) * χ u = 1` and `star (χ v) * χ v = 1`
  have hcancel : star (χ u) * gHybrid P₀ χ m * star (χ v) =
      (m.primeFactorsList.map fun p => if p ≤ P₀ then -star (χ p) else 1).prod := by
    rw [hfactor, hchi_m]
    have hu1 : star (χ (u : ZMod (2 ^ r))) * χ (u : ZMod (2 ^ r)) = 1 :=
      dirichlet_star_mul_self χ (isUnit_odd_zmod_pow_two hu)
    have hv1 : star (χ (v : ZMod (2 ^ r))) * χ (v : ZMod (2 ^ r)) = 1 :=
      dirichlet_star_mul_self χ (isUnit_odd_zmod_pow_two hv)
    calc
      star (χ u) * (χ u * χ v * (m.primeFactorsList.map fun p => if p ≤ P₀ then -star (χ p) else 1).prod) *
          star (χ v)
        = (star (χ u) * χ u) * (star (χ v) * χ v) *
            (m.primeFactorsList.map fun p => if p ≤ P₀ then -star (χ p) else 1).prod := by ring
      _ = (m.primeFactorsList.map fun p => if p ≤ P₀ then -star (χ p) else 1).prod := by
            rw [hu1, hv1, one_mul, one_mul]
  rw [hcancel]
  -- Convert the list product over `m.primeFactorsList` to the `Finset` product over primes in `[3, P₀]`
  let S : Finset ℕ := (Finset.Icc 3 P₀).filter Nat.Prime
  have hlist_to_finset : ∀ l : List ℕ, (∀ p ∈ l, p.Prime ∧ 3 ≤ p) →
      (l.map fun p => if p ≤ P₀ then -star (χ p) else 1).prod =
        ∏ p ∈ S, (-star (χ p)) ^ (l.count p) := by
    intro l hl
    induction l with
    | nil => simp
    | cons q qs ih =>
      have hq := hl q (by simp)
      have hqs : ∀ p ∈ qs, p.Prime ∧ 3 ≤ p := fun p hp => hl p (by simp [hp])
      simp only [List.map_cons, List.prod_cons, ih hqs, List.count_cons, beq_iff_eq]
      by_cases hle : q ≤ P₀
      · have hqS : q ∈ S := by simp [S, hq.1, hq.2, hle]
        simp only [hle, ↓reduceIte]
        have hsplit : (∏ p ∈ S, (-star (χ p)) ^ (qs.count p + if q = p then 1 else 0)) =
            (∏ p ∈ S, (-star (χ p)) ^ (qs.count p)) *
              (∏ p ∈ S, (-star (χ p)) ^ (if q = p then 1 else 0)) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun p _ => pow_add _ _ _
        rw [hsplit]
        have hsingle : (∏ p ∈ S, (-star (χ p)) ^ (if q = p then 1 else 0)) = -star (χ q) := by
          rw [Finset.prod_eq_single q]
          · simp
          · intro b _ hbq; simp [Ne.symm hbq]
          · intro h; exact absurd hqS h
        rw [hsingle, mul_comm]
      · have hqS : q ∉ S := by simp [S, hle]
        simp only [hle, ↓reduceIte, one_mul]
        refine Finset.prod_congr rfl fun p hp => ?_
        have hqp : q ≠ p := fun h => hqS (h ▸ hp)
        simp [hqp]
  rw [hlist_to_finset m.primeFactorsList]
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    rw [list_count_primeFactorsList hp_prime hm_ne]
  · intro p hp
    have hp_prime := Nat.prime_of_mem_primeFactorsList hp
    have hp_odd := hm_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactorsList hp)
    have hp_ne2 : p ≠ 2 := fun h => by
      subst h
      exact (Nat.not_odd_iff_even.mpr even_two) hp_odd
    exact ⟨hp_prime, by have := hp_prime.two_le; omega⟩

/-! ## Section 3: Exact `p`-adic Divisibility Count on `(ZMod (p^s))²` -/

/-- **Theorem C (Part 1.3 — Exact `p`-adic Divisibility Count).**
For every odd prime `p`, every `k`, and `1 ≤ r ≤ s`, the number of pairs `(u, v) ∈ (ZMod (p^s))²`
satisfying `u v ≡ 2^k (mod p^r)` equals `p^(2s - r - 1) * (p - 1)`. -/
theorem padic_divisibility_card {p k s r : ℕ} [Fact p.Prime] (hodd : p ≠ 2)
    (hr1 : 1 ≤ r) (hrs : r ≤ s) :
    ((Finset.univ : Finset (ZMod (p ^ s) × ZMod (p ^ s))).filter
      fun x => ((2 ^ k : ZMod (p ^ r)) - (x.1.val : ZMod (p ^ r)) * (x.2.val : ZMod (p ^ r))) = 0).card =
      p ^ (2 * s - r - 1) * (p - 1) := by
  have hp : p.Prime := Fact.out
  haveI : NeZero (p ^ s) := ⟨pow_ne_zero s hp.ne_zero⟩
  haveI : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  have hdvd : p ^ r ∣ p ^ s := Nat.pow_dvd_pow p hrs
  let castR : ZMod (p ^ s) →+* ZMod (p ^ r) := ZMod.castHom hdvd (ZMod (p ^ r))
  have hcast_eq : ∀ z : ZMod (p ^ s), (z.val : ZMod (p ^ r)) = castR z := fun z => by
    have h1 : castR (z.val : ZMod (p ^ s)) = (z.val : ZMod (p ^ r)) := map_natCast castR z.val
    rw [ZMod.natCast_zmod_val] at h1
    exact h1.symm
  -- Rewrite the filter condition using `castR`
  have hfilt_eq :
      ((Finset.univ : Finset (ZMod (p ^ s) × ZMod (p ^ s))).filter
        fun x => ((2 ^ k : ZMod (p ^ r)) - (x.1.val : ZMod (p ^ r)) * (x.2.val : ZMod (p ^ r))) = 0) =
      ((Finset.univ : Finset (ZMod (p ^ s) × ZMod (p ^ s))).filter
        fun x => castR x.1 * castR x.2 = (2 ^ k : ZMod (p ^ r))) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcast_eq]
    rw [sub_eq_zero, eq_comm]
  rw [hfilt_eq]
  -- Every solution has `IsUnit x.1` in `ZMod (p^s)` because `2^k` is a unit mod `p^r`
  have h2k_unit : IsUnit (2 ^ k : ZMod (p ^ r)) := by
    have hcop : Nat.Coprime (2 ^ k) (p ^ r) :=
      ((Nat.coprime_primes Nat.prime_two hp).mpr hodd.symm).pow k r
    have hcast2 : (2 ^ k : ZMod (p ^ r)) = ((2 ^ k : ℕ) : ZMod (p ^ r)) := by push_cast; rfl
    rw [hcast2, ZMod.isUnit_iff_coprime]
    exact hcop
  have hunit_cast : ∀ u : ZMod (p ^ s), IsUnit (castR u) ↔ IsUnit u := by
    intro u
    rw [← hcast_eq, ZMod.isUnit_iff_coprime]
    conv_rhs => rw [← ZMod.natCast_zmod_val u]
    rw [ZMod.isUnit_iff_coprime]
    have h1 : Nat.Coprime u.val (p ^ r) ↔ Nat.Coprime u.val p :=
      Nat.coprime_pow_right_iff (by omega) u.val p
    have h2 : Nat.Coprime u.val (p ^ s) ↔ Nat.Coprime u.val p :=
      Nat.coprime_pow_right_iff (by omega) u.val p
    rw [h1, h2]
  -- Count fiberwise over `u : ZMod (p^s)`
  rw [← Finset.univ_product_univ, Finset.card_filter, Finset.sum_product]
  have hfiber : ∀ u : ZMod (p ^ s),
      (∑ v : ZMod (p ^ s), if castR u * castR v = (2 ^ k : ZMod (p ^ r)) then 1 else 0) =
        if IsUnit u then p ^ (s - r) else 0 := by
    intro u
    by_cases hu : IsUnit u
    · simp only [hu, ↓reduceIte]
      have hcu : IsUnit (castR u) := (hunit_cast u).mpr hu
      rcases hcu with ⟨cu, hcu_eq⟩
      let target : ZMod (p ^ r) := (cu⁻¹ : (ZMod (p ^ r))ˣ) * (2 ^ k : ZMod (p ^ r))
      have hiff : ∀ v : ZMod (p ^ s),
          (castR u * castR v = (2 ^ k : ZMod (p ^ r))) ↔ castR v = target := by
        intro v
        rw [← hcu_eq]
        constructor
        · intro h
          calc
            castR v = (cu⁻¹ : (ZMod (p ^ r))ˣ) * ((cu : ZMod (p ^ r)) * castR v) := by
              rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
            _ = target := by rw [h]
        · intro h
          rw [h]
          simp [target, ← mul_assoc, ← Units.val_mul]
      simp_rw [hiff]
      -- Count lifts of `target : ZMod (p^r)` in `ZMod (p^s)`: biject with `Fin (p^(s-r))`
      rw [← Finset.card_filter]
      have hbij : (Finset.univ.filter fun v : ZMod (p ^ s) => castR v = target).card =
          (Finset.univ : Finset (Fin (p ^ (s - r)))).card := by
        refine Finset.card_bij (fun v _ => ⟨v.val / p ^ r, ?_⟩) ?_ ?_ ?_
        · have hv : v.val < p ^ s := v.val_lt
          have hps : p ^ s = p ^ r * p ^ (s - r) := by rw [← pow_add, Nat.add_sub_of_le hrs]
          rw [Nat.div_lt_iff_lt_mul (pow_pos hp.pos r)]
          linarith [show p ^ (s - r) * p ^ r = p ^ s by rw [mul_comm, ← hps]]
        · intro _ _; exact Finset.mem_univ _
        · intro v₁ hv₁ v₂ hv₂ hdiv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
          have hq : v₁.val / p ^ r = v₂.val / p ^ r := congrArg Fin.val hdiv
          have hmod : v₁.val % p ^ r = v₂.val % p ^ r := by
            have hc1 : (v₁.val : ZMod (p ^ r)) = (v₂.val : ZMod (p ^ r)) := by
              rw [hcast_eq, hcast_eq, hv₁, hv₂]
            have hm1 : (v₁.val : ZMod (p ^ r)).val = v₁.val % p ^ r := ZMod.val_natCast (p ^ r) v₁.val
            have hm2 : (v₂.val : ZMod (p ^ r)).val = v₂.val % p ^ r := ZMod.val_natCast (p ^ r) v₂.val
            rw [← hm1, ← hm2, hc1]
          have hval : v₁.val = v₂.val := by
            have h1 := Nat.div_add_mod v₁.val (p ^ r)
            have h2 := Nat.div_add_mod v₂.val (p ^ r)
            rw [hq, hmod] at h1
            linarith
          exact ZMod.val_injective (p ^ s) hval
        · intro q _
          let n := target.val + p ^ r * q.val
          have hn_lt : n < p ^ s := by
            have ht : target.val < p ^ r := target.val_lt
            have hq_le : q.val + 1 ≤ p ^ (s - r) := q.isLt
            have hps : p ^ s = p ^ r * p ^ (s - r) := by rw [← pow_add, Nat.add_sub_of_le hrs]
            calc
              n = target.val + p ^ r * q.val := rfl
              _ < p ^ r + p ^ r * q.val := Nat.add_lt_add_right ht _
              _ = p ^ r * (q.val + 1) := by ring
              _ ≤ p ^ r * p ^ (s - r) := Nat.mul_le_mul_left _ hq_le
              _ = p ^ s := hps.symm
          refine ⟨(n : ZMod (p ^ s)), ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rw [← hcast_eq, ZMod.val_natCast_of_lt hn_lt]
            simp only [n, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val,
              ZMod.natCast_self, zero_mul, add_zero]
          · apply Fin.ext
            simp only [ZMod.val_natCast_of_lt hn_lt, n]
            rw [Nat.add_mul_div_left _ _ (pow_pos hp.pos r),
              Nat.div_eq_of_lt target.val_lt, zero_add]
      simpa using hbij
    · simp only [hu, ↓reduceIte]
      refine Finset.sum_eq_zero fun v _ => ?_
      split_ifs with h
      · exfalso
        apply hu
        rw [← hunit_cast]
        exact isUnit_of_mul_isUnit_left (h.symm ▸ h2k_unit)
      · rfl
  simp_rw [hfiber]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul]
  -- Card of units in `ZMod (p^s)` equals `Nat.totient (p^s) = p^(s-1) * (p - 1)`
  have hcard_units : (Finset.univ.filter fun u : ZMod (p ^ s) => IsUnit u).card =
      p ^ (s - 1) * (p - 1) := by
    have hbij : (Finset.univ.filter fun u : ZMod (p ^ s) => IsUnit u).card =
        Fintype.card (ZMod (p ^ s))ˣ := by
      symm
      refine Finset.card_bij (fun u _ => (u : ZMod (p ^ s))) ?_ ?_ ?_
      · intro u _; simp [Units.isUnit]
      · intro u₁ _ u₂ _ h; exact Units.ext h
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rcases hx with ⟨u, rfl⟩
        exact ⟨u, Finset.mem_univ _, rfl⟩
    rw [hbij, ZMod.card_units_eq_totient, Nat.totient_prime_pow hp (by omega)]
  rw [hcard_units]
  calc
    p ^ (s - 1) * (p - 1) * p ^ (s - r)
      = (p ^ (s - 1) * p ^ (s - r)) * (p - 1) := by ring
    _ = p ^ ((s - 1) + (s - r)) * (p - 1) := by rw [pow_add]
    _ = p ^ (2 * s - r - 1) * (p - 1) := by
          congr 2; omega

/-! ## Section 4: Exact `p`-adic Local Factor Identity and Universal Lower Bound -/

/-- Exact rational local factor `μ_p(z) = (1 - 1/p + (1 + z)/p²) / (1 + z/p)` (Eq. (5.3) with
`z = star (χ p)`). -/
noncomputable def localFactor (p : ℕ) (z : ℂ) : ℂ :=
  (1 - (p : ℂ)⁻¹ + (1 + z) / (p : ℂ) ^ 2) / (1 + z / (p : ℂ))

/-- Exact `p`-adic local factor term for `v_p(2^k - uv) = r` with `α = -z`. -/
noncomputable def localFactorTerm (p : ℕ) (z : ℂ) (r : ℕ) : ℂ :=
  if r = 0 then 1 - ((p : ℂ) - 1) / (p : ℂ) ^ 2
  else (((p : ℂ) - 1) ^ 2 / (p : ℂ) ^ (r + 2)) * (-z) ^ r

/-- **Theorem C (Part 1.3 — Exact Geometric Series Evaluation to Eq. (5.3)).**
For every prime `p ≥ 2` and every unit-modulus `z ∈ ℂ` (`‖z‖ = 1`), the `p`-adic expectation series
sums to `(1 - 1/p + (1 + z)/p²) / (1 + z/p)`. -/
theorem localFactor_hasSum {p : ℕ} (hp : 2 ≤ p) {z : ℂ} (hz : ‖z‖ = 1) :
    HasSum (localFactorTerm p z) (localFactor p z) := by
  have hpR : (0 : ℝ) < (p : ℝ) := by positivity
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let q : ℂ := -z / (p : ℂ)
  have hq_norm : ‖q‖ < 1 := by
    simp only [q, norm_div, norm_neg, hz, Complex.norm_natCast]
    rw [div_lt_one hpR]
    exact_mod_cast (by omega : 1 < p)
  have h1q : 1 - q ≠ 0 := by
    intro h
    have : ‖q‖ = 1 := by
      have hq1 : q = 1 := by linear_combination -h
      rw [hq1, norm_one]
    linarith
  have hgeom : HasSum (fun n : ℕ => q ^ n) (1 - q)⁻¹ :=
    hasSum_geometric_of_norm_lt_one hq_norm
  -- Shift by `1` to get the `r ≥ 1` terms
  have htail : HasSum (fun n : ℕ => (((p : ℂ) - 1) ^ 2 / (p : ℂ) ^ 2) * q * q ^ n)
      ((((p : ℂ) - 1) ^ 2 / (p : ℂ) ^ 2) * q * (1 - q)⁻¹) :=
    hgeom.mul_left _
  rw [← hasSum_nat_add_iff' 1]
  have hshift_eq : (fun n : ℕ => localFactorTerm p z (n + 1)) =
      (fun n : ℕ => (((p : ℂ) - 1) ^ 2 / (p : ℂ) ^ 2) * q * q ^ n) := by
    ext n
    simp only [localFactorTerm, Nat.succ_ne_zero, ↓reduceIte, q, div_pow]
    have hpow : (p : ℂ) ^ (n + 1 + 2) = (p : ℂ) ^ 2 * (p : ℂ) * (p : ℂ) ^ n := by
      ring
    rw [hpow, pow_succ]
    field_simp [hpC]
    ring
  rw [hshift_eq]
  have hsum_val : localFactor p z - ∑ i ∈ Finset.range 1, localFactorTerm p z i =
      (((p : ℂ) - 1) ^ 2 / (p : ℂ) ^ 2) * q * (1 - q)⁻¹ := by
    simp only [Finset.range_one, Finset.sum_singleton, localFactorTerm, ↓reduceIte, localFactor]
    have h1q' : 1 + z / (p : ℂ) ≠ 0 := by
      have : 1 + z / (p : ℂ) = 1 - q := by simp [q]; ring
      rw [this]; exact h1q
    have hpz : (p : ℂ) + z ≠ 0 := by
      intro h
      apply h1q'
      have : 1 + z / (p : ℂ) = ((p : ℂ) + z) / (p : ℂ) := by field_simp [hpC]
      rw [this, h, zero_div]
    have h1q_eq : 1 - q = 1 + z / (p : ℂ) := by simp [q]; ring
    rw [h1q_eq]
    simp only [q]
    field_simp [hpC, h1q', hpz]
    ring
  rw [hsum_val]
  exact htail

/-- **Theorem C (Part 1.3 — Exact Rational Identity for Real Signs `z ∈ {-1, 1}`).** -/
theorem localFactor_real_rat_eq {p : ℕ} (hp : 3 ≤ p) {z : ℚ} (hz : z = 1 ∨ z = -1) :
    (1 - ((p : ℚ) - 1) / (p : ℚ) ^ 2) +
        (((p : ℚ) - 1) ^ 2 / (p : ℚ) ^ 2) * ((-z / (p : ℚ)) / (1 + z / (p : ℚ))) =
      (1 - (p : ℚ)⁻¹ + (1 + z) / (p : ℚ) ^ 2) / (1 + z / (p : ℚ)) := by
  have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast (by omega : 1 < p)
  have hpz : (p : ℚ) + z ≠ 0 := by
    rcases hz with rfl | rfl <;> linarith
  have hden : 1 + z / (p : ℚ) ≠ 0 := by
    have : 1 + z / (p : ℚ) = ((p : ℚ) + z) / (p : ℚ) := by field_simp [hpQ]
    rw [this]
    exact div_ne_zero hpz hpQ
  field_simp [hpQ, hden, hpz]
  ring

/-- **Theorem C (Part 1.3 — Universal Lower Bound `‖μ_p(z)‖ ≥ (1 - 1/p) / (1 + 1/p) > 0`, Eq. (5.4)).**
Holds uniformly for EVERY odd prime `p ≥ 3` and EVERY unit-modulus complex `z` (`‖z‖ = 1`). -/
theorem localFactor_norm_lower_bound {p : ℕ} (hp : 3 ≤ p) {z : ℂ} (hz : ‖z‖ = 1) :
    0 < (1 - (p : ℝ)⁻¹) / (1 + (p : ℝ)⁻¹) ∧
      (1 - (p : ℝ)⁻¹) / (1 + (p : ℝ)⁻¹) ≤ ‖localFactor p z‖ := by
  have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hinv_lt : (p : ℝ)⁻¹ < 1 := by
    rw [inv_lt_one_iff₀]; right; linarith
  have hnum_pos : 0 < 1 - (p : ℝ)⁻¹ := by linarith
  have hden_pos : 0 < 1 + (p : ℝ)⁻¹ := by positivity
  refine ⟨div_pos hnum_pos hden_pos, ?_⟩
  unfold localFactor
  rw [norm_div]
  -- Lower bound on numerator: `1 - 1/p ≤ Re(num) ≤ ‖num‖`
  have hz_re : -1 ≤ z.re := by
    have h1 := Complex.abs_re_le_norm z
    rw [hz] at h1
    exact (abs_le.mp h1).1
  have hnum_re : 1 - (p : ℝ)⁻¹ ≤ (1 - (p : ℂ)⁻¹ + (1 + z) / (p : ℂ) ^ 2).re := by
    have hre_div : ((1 + z) / (p : ℂ) ^ 2).re = (1 + z.re) / (p : ℝ) ^ 2 := by
      have hp2 : ((p : ℂ) ^ 2) = (((p : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [hp2, Complex.div_ofReal_re]
      simp
    have hre_inv : ((p : ℂ)⁻¹).re = (p : ℝ)⁻¹ := by
      rw [show (p : ℂ) = ((p : ℝ) : ℂ) by simp, ← Complex.ofReal_inv, Complex.ofReal_re]
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re, hre_inv, hre_div]
    have hnonneg : 0 ≤ (1 + z.re) / (p : ℝ) ^ 2 := by
      apply div_nonneg (by linarith) (by positivity)
    linarith
  have hnum_lb : 1 - (p : ℝ)⁻¹ ≤ ‖1 - (p : ℂ)⁻¹ + (1 + z) / (p : ℂ) ^ 2‖ :=
    hnum_re.trans (Complex.re_le_norm _)
  -- Upper and lower bounds on denominator: `0 < 1 - 1/p ≤ ‖1 + z/p‖ ≤ 1 + 1/p`
  have hden_ub : ‖(1 : ℂ) + z / (p : ℂ)‖ ≤ 1 + (p : ℝ)⁻¹ := by
    calc
      ‖(1 : ℂ) + z / (p : ℂ)‖ ≤ ‖(1 : ℂ)‖ + ‖z / (p : ℂ)‖ := norm_add_le _ _
      _ = 1 + (p : ℝ)⁻¹ := by simp [hz, div_eq_mul_inv]
  have hden_lb : 0 < ‖(1 : ℂ) + z / (p : ℂ)‖ := by
    have hrev : ‖(1 : ℂ)‖ - ‖z / (p : ℂ)‖ ≤ ‖(1 : ℂ) + z / (p : ℂ)‖ := by
      have := norm_sub_norm_le (1 : ℂ) (-(z / (p : ℂ)))
      simpa [sub_neg_eq_add] using this
    have hval : ‖(1 : ℂ)‖ - ‖z / (p : ℂ)‖ = 1 - (p : ℝ)⁻¹ := by
      simp [hz, div_eq_mul_inv]
    linarith
  calc
    (1 - (p : ℝ)⁻¹) / (1 + (p : ℝ)⁻¹)
      ≤ (1 - (p : ℝ)⁻¹) / ‖(1 : ℂ) + z / (p : ℂ)‖ :=
        div_le_div_of_nonneg_left hnum_pos.le hden_lb hden_ub
    _ ≤ ‖1 - (p : ℂ)⁻¹ + (1 + z) / (p : ℂ) ^ 2‖ / ‖(1 : ℂ) + z / (p : ℂ)‖ :=
        div_le_div_of_nonneg_right hnum_lb hden_lb.le

end GoldbachObstructionsII.HybridAdversary
