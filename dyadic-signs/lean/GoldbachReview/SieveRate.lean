import GoldbachFormal.Dyadic.PrimeClassification

/-!
# A logarithmic sieve bound for integers free of a set of primes (review module, 2026-11-25)

Let `S` be a set of primes whose share among the primes below `N` is eventually at
least `σ - η` for every `η > 0`. Then for every `ε > 0` and all large `X` the
number of `1 ≤ n ≤ X` with no prime factor in `S` is at most `X (log X) ^ (-σ + ε)`.
This is the quantitative content of the manuscript's Lemma 6.1.

The proof is not the manuscript's truncated inclusion–exclusion. It is the
Hall–Tenenbaum argument: with `f` the indicator of the `S`-free integers,
`(∑_{n ≤ X} f n) log X ≤ (ψ-bound + 1) X ∑_{n ≤ X} f n / n`, the last sum is at most
an Euler product over the primes outside `S`, and Mertens' upper bound
`∑_{p ≤ X} 1/p ≤ log log X + C` finishes. All constants are explicit except the
threshold `N₀(η)` supplied by the hypothesis.
-/

open Finset Filter
open ArithmeticFunction hiding log
open scoped Topology Classical ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace DyadicSign.Review
open PrimeRotation

/-- `n` is positive and no element of `S` divides it. -/
def Free (S : ℕ → Prop) (n : ℕ) : Prop := n ≠ 0 ∧ ∀ ℓ, S ℓ → ¬ ℓ ∣ n

/-- Indicator of the `S`-free integers. -/
noncomputable def ind (S : ℕ → Prop) (n : ℕ) : ℝ := if Free S n then 1 else 0

theorem ind_nonneg (S : ℕ → Prop) (n : ℕ) : 0 ≤ ind S n := by
  unfold ind
  split_ifs <;> norm_num

theorem ind_le_one (S : ℕ → Prop) (n : ℕ) : ind S n ≤ 1 := by
  unfold ind
  split_ifs <;> norm_num

/-- A multiple of a non-free integer is not free. -/
theorem ind_mul_le (S : ℕ → Prop) (d m : ℕ) : ind S (d * m) ≤ ind S d := by
  unfold ind
  by_cases h : Free S (d * m)
  · have hd : Free S d :=
      ⟨left_ne_zero_of_mul h.1, fun ℓ hℓ hdvd => h.2 ℓ hℓ (dvd_mul_of_dvd_left hdvd m)⟩
    rw [if_pos h, if_pos hd]
  · rw [if_neg h]
    split_ifs <;> norm_num

/-! ### Step 1: the logarithmic weight -/

/-- The Dirichlet hyperbola identity for `log = ζ * Λ` twisted by a real sequence. -/
theorem sum_log_mul_eq (g : ℕ → ℝ) (X : ℕ) :
    ∑ n ∈ Ioc 0 X, Real.log n * g n =
      ∑ d ∈ Ioc 0 X, ∑ m ∈ Ioc 0 (X / d), Λ m * g (d * m) := by
  have h := sum_Ioc_mul_twist (ζ : ArithmeticFunction ℝ) Λ (fun n => ((g n : ℝ) : ℂ)) X
  rw [zeta_mul_vonMangoldt] at h
  have e : ∀ d ∈ Ioc 0 X, ∑ m ∈ Ioc 0 (X / d),
      ((((ζ : ArithmeticFunction ℝ) d : ℝ) : ℂ) * ((Λ m : ℝ) : ℂ) * ((g (d * m) : ℝ) : ℂ)) =
        ((∑ m ∈ Ioc 0 (X / d), Λ m * g (d * m) : ℝ) : ℂ) := by
    intro d hd
    have hd0 : d ≠ 0 := (mem_Ioc.mp hd).1.ne'
    rw [Complex.ofReal_sum]
    refine sum_congr rfl fun m _ => ?_
    simp [natCoe_apply, zeta_apply, hd0]
  rw [sum_congr rfl e] at h
  have h' : ((∑ n ∈ Ioc 0 X, Real.log n * g n : ℝ) : ℂ) =
      ((∑ d ∈ Ioc 0 X, ∑ m ∈ Ioc 0 (X / d), Λ m * g (d * m) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Complex.ofReal_sum]
    refine Eq.trans (sum_congr rfl fun n _ => ?_) h
    simp [ArithmeticFunction.log_apply]
  exact_mod_cast h'

theorem sum_ind_mul_log_le (S : ℕ → Prop) (X : ℕ) :
    ∑ n ∈ Ioc 0 X, Real.log n * ind S n ≤
      (Real.log 4 + 4) * X * ∑ n ∈ Ioc 0 X, ind S n / n := by
  have hc : 0 ≤ Real.log 4 + 4 := by
    have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    linarith
  rw [sum_log_mul_eq, mul_sum]
  refine sum_le_sum fun d hd => ?_
  have hd0 : 0 < d := (mem_Ioc.mp hd).1
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd0
  calc ∑ m ∈ Ioc 0 (X / d), Λ m * ind S (d * m)
      ≤ ∑ m ∈ Ioc 0 (X / d), Λ m * ind S d :=
        sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (ind_mul_le S d m) vonMangoldt_nonneg
    _ = (∑ m ∈ Ioc 0 (X / d), Λ m) * ind S d := by rw [sum_mul]
    _ ≤ ((Real.log 4 + 4) * ((X / d : ℕ) : ℝ)) * ind S d :=
        mul_le_mul_of_nonneg_right (sum_vonMangoldt_le _) (ind_nonneg S d)
    _ ≤ ((Real.log 4 + 4) * ((X : ℝ) / d)) * ind S d :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left Nat.cast_div_le hc)
          (ind_nonneg S d)
    _ = (Real.log 4 + 4) * X * (ind S d / d) := by ring

/-- `(∑_{n ≤ X} f n) log X ≤ (log 4 + 5) X ∑_{n ≤ X} f n / n` for the indicator `f`
of the `S`-free integers. -/
theorem sum_ind_mul_log_le' (S : ℕ → Prop) (X : ℕ) :
    (∑ n ∈ Ioc 0 X, ind S n) * Real.log X ≤
      (Real.log 4 + 5) * X * ∑ n ∈ Ioc 0 X, ind S n / n := by
  have h1 := sum_ind_mul_log_le S X
  have h2 : ∑ n ∈ Ioc 0 X, ind S n * (Real.log X - Real.log n) ≤
      X * ∑ n ∈ Ioc 0 X, ind S n / n := by
    rw [mul_sum]
    refine sum_le_sum fun n hn => ?_
    obtain ⟨hn0, hnX⟩ := mem_Ioc.mp hn
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn0
    have hXr : (0 : ℝ) < X := lt_of_lt_of_le hnr (by exact_mod_cast hnX)
    have hlog : Real.log X - Real.log n ≤ (X : ℝ) / n := by
      rw [← Real.log_div hXr.ne' hnr.ne']
      have := Real.log_le_sub_one_of_pos (div_pos hXr hnr)
      linarith
    calc ind S n * (Real.log X - Real.log n) ≤ ind S n * ((X : ℝ) / n) :=
          mul_le_mul_of_nonneg_left hlog (ind_nonneg S n)
      _ = X * (ind S n / n) := by ring
  have split : (∑ n ∈ Ioc 0 X, ind S n) * Real.log X =
      ∑ n ∈ Ioc 0 X, Real.log n * ind S n +
        ∑ n ∈ Ioc 0 X, ind S n * (Real.log X - Real.log n) := by
    rw [sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun n _ => by ring
  rw [split]
  have e : (Real.log 4 + 5) * X * ∑ n ∈ Ioc 0 X, ind S n / n =
      (Real.log 4 + 4) * X * ∑ n ∈ Ioc 0 X, ind S n / n + X * ∑ n ∈ Ioc 0 X, ind S n / n := by
    ring
  rw [e]
  exact add_le_add h1 h2

/-! ### Step 2: the Euler product -/

theorem sum_Ioc_one_inv_mul_pred_le (X : ℕ) :
    ∑ n ∈ Ioc 1 X, ((n : ℝ) * ((n : ℝ) - 1))⁻¹ ≤ 1 := by
  rcases Nat.lt_or_ge X 1 with h | h
  · rw [Ioc_eq_empty (by omega)]
    simp
  have key : ∑ n ∈ Ioc 1 X, ((n : ℝ) * ((n : ℝ) - 1))⁻¹ = 1 - (X : ℝ)⁻¹ := by
    induction X, h using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [sum_Ioc_succ_top hk, ih]
      have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
      have hk1 : (k : ℝ) ≠ 0 := hk0.ne'
      have hk2 : (k : ℝ) + 1 ≠ 0 := by linarith
      have e : (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1))⁻¹ = (k : ℝ)⁻¹ - ((k : ℝ) + 1)⁻¹ := by
        push_cast
        rw [inv_sub_inv hk1 hk2, add_sub_cancel_right, show (k : ℝ) + 1 - k = 1 by ring, one_div,
          mul_comm]
      rw [e]
      push_cast
      ring
  rw [key]
  have : (0 : ℝ) ≤ (X : ℝ)⁻¹ := by positivity
  linarith

/-- The reciprocal sum of the `S`-free integers up to `X` is at most
`exp (1 + ∑ 1/p)` over the primes `p ≤ X` outside `S`. -/
theorem sum_ind_div_le (S : ℕ → Prop) (X : ℕ) :
    ∑ n ∈ Ioc 0 X, ind S n / n ≤
      Real.exp (1 + ∑ p ∈ Ioc 0 X with p.Prime ∧ ¬ S p, (p : ℝ)⁻¹) := by
  set G : Finset ℕ := (Ioc 0 X).filter (fun p => p.Prime ∧ ¬ S p) with hG
  have hGprime : ∀ p ∈ G, p.Prime := fun p hp => (mem_filter.mp hp).2.1
  have h1 : ∑ n ∈ Ioc 0 X, ind S n / n ≤ ∑ e ∈ Ioc 0 X with e.primeFactors ⊆ G, (e : ℝ)⁻¹ := by
    rw [sum_filter]
    refine sum_le_sum fun n hn => ?_
    unfold ind
    by_cases hf : Free S n
    · have hsub : n.primeFactors ⊆ G := by
        intro p hp
        obtain ⟨hpp, hpn, hn0⟩ := Nat.mem_primeFactors.mp hp
        refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpp.pos, ?_⟩, hpp, fun hs => hf.2 p hs hpn⟩
        exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hpn).trans (mem_Ioc.mp hn).2
      rw [if_pos hf, if_pos hsub, one_div]
    · rw [if_neg hf, zero_div]
      split_ifs
      · positivity
      · exact le_rfl
  have h2 := sum_inv_of_primeFactors_subset G hGprime X
  have h3 : ∏ p ∈ G, (1 - (p : ℝ)⁻¹)⁻¹ ≤
      Real.exp (∑ p ∈ G, ((p : ℝ)⁻¹ + ((p : ℝ) * ((p : ℝ) - 1))⁻¹)) := by
    rw [Real.exp_sum]
    refine prod_le_prod (fun p hp => ?_) (fun p hp => ?_)
    · have h2p : (2 : ℝ) ≤ p := by exact_mod_cast (hGprime p hp).two_le
      have : (p : ℝ)⁻¹ ≤ 1 / 2 := by
        rw [inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) h2p
      exact inv_nonneg.mpr (by linarith)
    · have h2p : (2 : ℝ) ≤ p := by exact_mod_cast (hGprime p hp).two_le
      have hp0 : (0 : ℝ) < p := by linarith
      have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      have e : (1 - (p : ℝ)⁻¹)⁻¹ = 1 + ((p : ℝ)⁻¹ + ((p : ℝ) * ((p : ℝ) - 1))⁻¹) := by
        field_simp
        ring
      rw [e]
      have := Real.add_one_le_exp ((p : ℝ)⁻¹ + ((p : ℝ) * ((p : ℝ) - 1))⁻¹)
      linarith
  have h4 : ∑ p ∈ G, ((p : ℝ) * ((p : ℝ) - 1))⁻¹ ≤ 1 := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (t := Ioc 1 X) ?_ ?_)
      (sum_Ioc_one_inv_mul_pred_le X)
    · intro p hp
      obtain ⟨hpI, hpp, -⟩ := mem_filter.mp hp
      exact mem_Ioc.mpr ⟨hpp.one_lt, (mem_Ioc.mp hpI).2⟩
    · intro n hn _
      have h1n : (1 : ℝ) < n := by exact_mod_cast (mem_Ioc.mp hn).1
      exact inv_nonneg.mpr (mul_nonneg (by linarith) (by linarith))
  refine h1.trans (h2.trans (h3.trans (Real.exp_le_exp.mpr ?_)))
  rw [sum_add_distrib]
  linarith


/-! ### Step 3: Mertens' upper bound for the reciprocals of the primes -/

theorem sum_prime_log_div_le (N : ℕ) :
    ∑ p ∈ Ioc 0 N with p.Prime, Real.log p / p ≤ Real.log N + (Real.log 4 + 4) := by
  refine le_trans ?_ (sum_vonMangoldt_div_le N)
  rw [sum_filter]
  refine sum_le_sum fun a _ => ?_
  split_ifs with h
  · rw [vonMangoldt_apply_prime h]
  · exact div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg a)

/-- The constant in `sum_prime_inv_le`. -/
noncomputable def mertensC : ℝ := 1 - Real.log (Real.log 2) + (Real.log 4 + 4) / Real.log 2

/-- Mertens' second theorem, upper bound with leading constant one:
`∑_{p ≤ N} 1/p ≤ log log N + mertensC` for `N ≥ 2`. -/
theorem sum_prime_inv_le {N : ℕ} (hN : 2 ≤ N) :
    ∑ p ∈ Ioc 0 N with p.Prime, (p : ℝ)⁻¹ ≤ Real.log (Real.log N) + mertensC := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have inv : ∑ p ∈ Ioc 0 N with p.Prime, (p : ℝ)⁻¹ ≤
      (∑ p ∈ Ioc 0 N with p.Prime, Real.log p / p) * (1 / Real.log N) + Real.log (Real.log N)
        - Real.log (Real.log 2) + (Real.log 4 + 4) * (1 / Real.log 2)
        - (Real.log 4 + 4) * (1 / Real.log N) := by
    induction N, hN using Nat.le_induction with
    | base =>
      have h2 : (Ioc 0 2).filter Nat.Prime = {2} := by decide
      rw [h2]
      simp only [sum_singleton, Nat.cast_ofNat]
      have e : Real.log 2 / 2 * (1 / Real.log 2) = 2⁻¹ := by
        field_simp
      rw [e]
      linarith
    | succ k hk ih =>
      have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
      have hL : 0 < Real.log k := Real.log_pos (by linarith)
      have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hL' : 0 < Real.log ((k + 1 : ℕ) : ℝ) := Real.log_pos (by push_cast; linarith)
      have hLL' : Real.log k ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
        Real.log_le_log (by linarith) (by push_cast; linarith)
      have hP : ∑ p ∈ Ioc 0 (k + 1) with p.Prime, (p : ℝ)⁻¹ =
          ∑ p ∈ Ioc 0 k with p.Prime, (p : ℝ)⁻¹ +
            (if (k + 1).Prime then (((k + 1 : ℕ) : ℝ))⁻¹ else 0) := by
        rw [sum_filter, sum_Ioc_succ_top (Nat.zero_le k), ← sum_filter]
      have hA : ∑ p ∈ Ioc 0 (k + 1) with p.Prime, Real.log p / p =
          ∑ p ∈ Ioc 0 k with p.Prime, Real.log p / p +
            (if (k + 1).Prime then Real.log ((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) else 0) := by
        rw [sum_filter, sum_Ioc_succ_top (Nat.zero_le k), ← sum_filter]
      have hu : (if (k + 1).Prime then (((k + 1 : ℕ) : ℝ))⁻¹ else 0) =
          (if (k + 1).Prime then Real.log ((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) else 0) *
            (1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
        split_ifs
        · field_simp
        · simp
      have hAk := sum_prime_log_div_le k
      rw [hP, hA, hu]
      generalize (∑ p ∈ Ioc 0 k with p.Prime, (p : ℝ)⁻¹) = Pk at ih ⊢
      generalize (∑ p ∈ Ioc 0 k with p.Prime, Real.log p / p) = Ak at ih hAk ⊢
      generalize (if (k + 1).Prime then Real.log ((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) else 0) = t
      generalize Real.log ((k + 1 : ℕ) : ℝ) = L' at hL' hLL' ⊢
      generalize Real.log (k : ℝ) = L at hL hLL' ih hAk ⊢
      have d0 : 0 ≤ 1 / L - 1 / L' := sub_nonneg.mpr (one_div_le_one_div_of_le hL hLL')
      have s1 : (Ak - (Real.log 4 + 4)) * (1 / L - 1 / L') ≤ L * (1 / L - 1 / L') :=
        mul_le_mul_of_nonneg_right (by linarith) d0
      have s2 : L * (1 / L - 1 / L') = 1 - L / L' := by
        field_simp
      have s3 : 1 - L / L' ≤ Real.log L' - Real.log L := by
        have h := Real.log_le_sub_one_of_pos (div_pos hL hL')
        rw [Real.log_div hL.ne' hL'.ne'] at h
        linarith
      have s1' : (Ak - (Real.log 4 + 4)) * (1 / L - 1 / L') =
          Ak * (1 / L) - Ak * (1 / L') - (Real.log 4 + 4) * (1 / L) +
            (Real.log 4 + 4) * (1 / L') := by ring
      have e1 : (Ak + t) * (1 / L') = Ak * (1 / L') + t * (1 / L') := by ring
      rw [e1]
      linarith
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hLN : 0 < Real.log N := Real.log_pos (by linarith)
  have hA := sum_prime_log_div_le N
  have h1 : (∑ p ∈ Ioc 0 N with p.Prime, Real.log p / p) * (1 / Real.log N) ≤
      (Real.log N + (Real.log 4 + 4)) * (1 / Real.log N) :=
    mul_le_mul_of_nonneg_right hA (by positivity)
  have e : (Real.log N + (Real.log 4 + 4)) * (1 / Real.log N) =
      1 + (Real.log 4 + 4) * (1 / Real.log N) := by
    field_simp
  have e2 : (Real.log 4 + 4) / Real.log 2 = (Real.log 4 + 4) * (1 / Real.log 2) := by ring
  unfold mertensC
  rw [e2]
  linarith

/-! ### Step 4: reciprocal sums from counts -/

private noncomputable def wt (n : ℕ) : ℝ := ((max 1 n : ℕ) : ℝ)⁻¹

private noncomputable def wsum (A : ℕ → Prop) [DecidablePred A] (N : ℕ) : ℝ :=
  ∑ n ∈ range N, if A n then wt n else 0

private theorem wt_mono (n : ℕ) : wt (n + 1) ≤ wt n := by
  unfold wt
  apply inv_anti₀ (by positivity)
  exact_mod_cast (max_le_max_left 1 (Nat.le_succ n))

/-- Summation by parts with a uniform additive error in the count. This is the
argument of `SeedCounts.lean` (there private), repeated here. -/
private theorem wsum_comparison (A B : ℕ → Prop) [DecidablePred A] [DecidablePred B] {c C : ℝ}
    (count : ∀ n, 0 ≤ (Nat.count A n : ℝ) - c * (Nat.count B n : ℝ) + C) (N : ℕ) :
    c * wsum B N ≤ wsum A N + C := by
  have invariant (n : ℕ) : ((Nat.count A n : ℝ) - c * (Nat.count B n : ℝ) + C) * wt n ≤
      wsum A n - c * wsum B n + C := by
    induction n with
    | zero => simp [wt, wsum]
    | succ n ih =>
      have mono := mul_le_mul_of_nonneg_left (wt_mono n) (count (n + 1))
      have hA : wsum A (n + 1) = wsum A n + (if A n then wt n else 0) := by
        unfold wsum
        rw [Finset.sum_range_succ]
      have hB : wsum B (n + 1) = wsum B n + (if B n then wt n else 0) := by
        unfold wsum
        rw [Finset.sum_range_succ]
      have hcA : (Nat.count A (n + 1) : ℝ) = Nat.count A n + (if A n then 1 else 0) := by
        rw [Nat.count_succ]
        push_cast
        rfl
      have hcB : (Nat.count B (n + 1) : ℝ) = Nat.count B n + (if B n then 1 else 0) := by
        rw [Nat.count_succ]
        push_cast
        rfl
      rw [hA, hB]
      rw [hcA, hcB] at mono ⊢
      by_cases ha : A n <;> by_cases hb : B n <;>
        simp only [ha, hb, if_true, if_false] at mono ⊢ <;> nlinarith [mono, ih]
  have pos : 0 ≤ wt N := by unfold wt; positivity
  have lower := mul_nonneg (count N) pos
  linarith [invariant N]

private theorem wsum_prime_eq (A : ℕ → Prop) [DecidablePred A] (hA : ∀ n, A n → n.Prime) (X : ℕ) :
    wsum A (X + 1) = ∑ p ∈ Ioc 0 X with A p, (p : ℝ)⁻¹ := by
  unfold wsum
  rw [← sum_filter]
  have hset : (range (X + 1)).filter A = (Ioc 0 X).filter A := by
    ext p
    simp only [mem_filter, mem_range, mem_Ioc]
    constructor
    · rintro ⟨h, ha⟩
      exact ⟨⟨(hA p ha).pos, by omega⟩, ha⟩
    · rintro ⟨⟨_, h⟩, ha⟩
      exact ⟨by omega, ha⟩
  rw [hset]
  refine sum_congr rfl fun p hp => ?_
  have hp1 : 1 ≤ p := (hA p (mem_filter.mp hp).2).pos
  simp [wt, max_eq_right hp1]

/-- A lower share `c` of `S` among the primes, from `N₀` on, gives
`c ∑_{p ≤ X} 1/p ≤ ∑_{ℓ ≤ X, ℓ ∈ S} 1/ℓ + c N₀`. -/
theorem recip_lower {S : ℕ → Prop} (hS : ∀ ℓ, S ℓ → ℓ.Prime) {c : ℝ} (hc : 0 ≤ c) {N₀ : ℕ}
    (share : ∀ N ≥ N₀, c * (Nat.count Nat.Prime N : ℝ) ≤ (Nat.count S N : ℝ)) (X : ℕ) :
    c * ∑ p ∈ Ioc 0 X with p.Prime, (p : ℝ)⁻¹ ≤
      ∑ p ∈ Ioc 0 X with S p, (p : ℝ)⁻¹ + c * N₀ := by
  have count : ∀ N, 0 ≤ (Nat.count S N : ℝ) - c * (Nat.count Nat.Prime N : ℝ) + c * N₀ := by
    intro N
    by_cases hn : N₀ ≤ N
    · linarith [share N hn, mul_nonneg hc (Nat.cast_nonneg (α := ℝ) N₀)]
    · have bound : (Nat.count Nat.Prime N : ℝ) ≤ N₀ := by
        exact_mod_cast (Nat.count_le Nat.Prime).trans (le_of_not_ge hn)
      linarith [mul_le_mul_of_nonneg_left bound hc,
        Nat.cast_nonneg (Nat.count S N) (α := ℝ)]
  have h := wsum_comparison S Nat.Prime count (X + 1)
  rwa [wsum_prime_eq S hS, wsum_prime_eq Nat.Prime (fun _ h => h)] at h

end DyadicSign.Review
