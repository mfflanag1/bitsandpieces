import Mathlib

/-!
# Elementary counting in the edit-cost lower bound

Source: `campaigns/neutral-cofactor-2026-11-19/EDIT_COST.md`.  Only the elementary, finite
statements are formalized here; the progression hypothesis (1), the sieve bounds and all
asymptotics stay outside Lean.

* `sum_two_pow_omega_le`: `Σ_{1 ≤ j ≤ N} 2^{ω(j)} ≤ N (1 + log N)`;
* `sum_omega_tail_le`: `Σ_{1 ≤ j ≤ N, ω(j) > K} ω(j) ≤ 2 · 2^{-K/2} · N (1 + log N)`;
* `conservation`: `#{x ∈ F \ P : q ∣ x} ≤ 1 + (q - 1) E(q)` ("conservation of cardinality");
* `detect_bound`: inequality (2);
* `change_count`: `#{t ∈ U : N - t prime} = d + b`, `|I| = d + b + h`, and at most `h`
  insertions have prime reflection;
* `card_dvd_le_omega`, `pow_card_le_of_dvd`: the mark counts per deletion.
-/

namespace GoldbachObstruction.EditCost

open Finset ArithmeticFunction
open scoped ArithmeticFunction.omega ArithmeticFunction.sigma

/-! ### The divisor-sum bound -/

lemma omega_eq_card (n : ℕ) : ω n = n.primeFactors.card := by
  rw [cardDistinctFactors_apply, Nat.primeFactors, List.card_toFinset]

/-- `2^{ω(n)} ≤ τ(n)`. -/
lemma two_pow_omega_le (n : ℕ) (hn : n ≠ 0) : 2 ^ ω n ≤ n.divisors.card := by
  rw [← sigma_zero_apply, sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn,
    omega_eq_card]
  apply Finset.pow_card_le_prod
  intro p hp
  simp only [mul_zero, pow_zero, sum_const, card_range, smul_eq_mul, mul_one]
  have := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn
    (Nat.dvd_of_mem_primeFactors hp)
  omega

/-- `Σ_{1 ≤ j ≤ N} τ(j) = Σ_{1 ≤ d ≤ N} ⌊N/d⌋`. -/
lemma sum_card_divisors (N : ℕ) :
    ∑ j ∈ Ioc 0 N, j.divisors.card = ∑ d ∈ Ioc 0 N, N / d := by
  have : ∀ j ∈ Ioc 0 N, j.divisors.card = ∑ d ∈ Ioc 0 N, if d ∣ j then 1 else 0 := by
    intro j hj
    rw [mem_Ioc] at hj
    rw [← card_filter]
    congr 1
    ext d
    simp only [Nat.mem_divisors, mem_filter, mem_Ioc]
    constructor
    · rintro ⟨hd, -⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd hj.1, (Nat.le_of_dvd hj.1 hd).trans hj.2⟩, hd⟩
    · rintro ⟨-, hd⟩
      exact ⟨hd, by omega⟩
  rw [sum_congr rfl this, sum_comm]
  apply sum_congr rfl
  intro d _
  rw [← card_filter]
  exact Nat.Ioc_filter_dvd_card_eq_div N d

/-- **`Σ_{1 ≤ j ≤ N} 2^{ω(j)} ≤ N (1 + log N)`** (by counting divisors). -/
theorem sum_two_pow_omega_le (N : ℕ) :
    ∑ j ∈ Ioc 0 N, (2 : ℝ) ^ ω j ≤ N * (1 + Real.log N) := by
  have h1 : ∑ j ∈ Ioc 0 N, (2 : ℝ) ^ ω j ≤ ∑ j ∈ Ioc 0 N, (j.divisors.card : ℝ) := by
    apply sum_le_sum
    intro j hj
    rw [mem_Ioc] at hj
    exact_mod_cast two_pow_omega_le j (by omega)
  have h2 : ∑ j ∈ Ioc 0 N, (j.divisors.card : ℝ) ≤ ∑ d ∈ Ioc 0 N, (N : ℝ) / d := by
    rw [← Nat.cast_sum, sum_card_divisors, Nat.cast_sum]
    exact sum_le_sum (fun d _ => Nat.cast_div_le)
  have h3 : ∑ d ∈ Ioc 0 N, (N : ℝ) / d = N * (harmonic N : ℝ) := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum, mul_sum]
    apply sum_congr (by ext; simp [mem_Ioc, mem_Icc]; omega)
    intro d _
    push_cast
    ring
  have h4 : (N : ℝ) * (harmonic N : ℝ) ≤ N * (1 + Real.log N) :=
    mul_le_mul_of_nonneg_left (harmonic_le_one_add_log N) (Nat.cast_nonneg N)
  linarith

lemma sq_le_four_mul_two_pow (k : ℕ) : k ^ 2 ≤ 4 * 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ m ih =>
    rcases Nat.lt_or_ge m 3 with h | h
    · interval_cases m <;> norm_num
    · have : (m + 1) ^ 2 ≤ 2 * m ^ 2 := by nlinarith
      calc (m + 1) ^ 2 ≤ 2 * m ^ 2 := this
        _ ≤ 2 * (4 * 2 ^ m) := by omega
        _ = 4 * 2 ^ (m + 1) := by ring

/-- `k ≤ 2 · 2^{-K/2} · 2^k` whenever `K < k`. -/
lemma le_two_rpow (k : ℕ) (K : ℝ) (hK : K < k) :
    (k : ℝ) ≤ 2 * (2 : ℝ) ^ (-K / 2) * 2 ^ k := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  -- `k ≤ 2 · 2^{k/2}`
  have hsq : ((k : ℝ)) ^ 2 ≤ (2 * (2 : ℝ) ^ ((k : ℝ) / 2)) ^ 2 := by
    rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ ((k : ℝ) / 2)), ← Real.rpow_mul h2.le]
    have : (k : ℝ) / 2 * ((2 : ℕ) : ℝ) = k := by push_cast; ring
    rw [this, Real.rpow_natCast]
    exact_mod_cast sq_le_four_mul_two_pow k
  have hk : (k : ℝ) ≤ 2 * (2 : ℝ) ^ ((k : ℝ) / 2) :=
    le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq
  -- `2^{k/2} = 2^{-k/2} 2^k ≤ 2^{-K/2} 2^k`
  have hsplit : (2 : ℝ) ^ ((k : ℝ) / 2) = (2 : ℝ) ^ (-(k : ℝ) / 2) * 2 ^ k := by
    rw [← Real.rpow_natCast 2 k, ← Real.rpow_add h2]
    congr 1; ring
  have hmono : (2 : ℝ) ^ (-(k : ℝ) / 2) ≤ (2 : ℝ) ^ (-K / 2) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  calc (k : ℝ) ≤ 2 * (2 : ℝ) ^ ((k : ℝ) / 2) := hk
    _ = 2 * ((2 : ℝ) ^ (-(k : ℝ) / 2) * 2 ^ k) := by rw [hsplit]
    _ ≤ 2 * ((2 : ℝ) ^ (-K / 2) * 2 ^ k) := by gcongr
    _ = 2 * (2 : ℝ) ^ (-K / 2) * 2 ^ k := by ring

/-- **Tail of `ω`.** `Σ_{1 ≤ j ≤ N, ω(j) > K} ω(j) ≤ 2 · 2^{-K/2} · N (1 + log N)`. -/
theorem sum_omega_tail_le (N : ℕ) (K : ℝ) :
    ∑ j ∈ (Ioc 0 N).filter (fun j => K < ω j), (ω j : ℝ) ≤
      2 * (2 : ℝ) ^ (-K / 2) * (N * (1 + Real.log N)) := by
  calc ∑ j ∈ (Ioc 0 N).filter (fun j => K < ω j), (ω j : ℝ)
      ≤ ∑ j ∈ (Ioc 0 N).filter (fun j => K < ω j), 2 * (2 : ℝ) ^ (-K / 2) * 2 ^ ω j := by
        apply sum_le_sum
        intro j hj
        rw [mem_filter] at hj
        exact le_two_rpow _ K hj.2
    _ ≤ ∑ j ∈ Ioc 0 N, 2 * (2 : ℝ) ^ (-K / 2) * 2 ^ ω j :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ = 2 * (2 : ℝ) ^ (-K / 2) * ∑ j ∈ Ioc 0 N, (2 : ℝ) ^ ω j := by rw [mul_sum]
    _ ≤ 2 * (2 : ℝ) ^ (-K / 2) * (N * (1 + Real.log N)) := by
        gcongr
        exact sum_two_pow_omega_le N

/-! ### Mark counts on one deletion -/

/-- A set of primes dividing `m ≠ 0` has at most `ω(m)` elements. -/
theorem card_dvd_le_omega (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) (m : ℕ) (hm : m ≠ 0) :
    (Q.filter (fun q => q ∣ m)).card ≤ ω m := by
  rw [omega_eq_card]
  apply card_le_card
  intro q hq
  rw [mem_filter] at hq
  exact Nat.mem_primeFactors.mpr ⟨hQ q hq.1, hq.2, hm⟩

/-- If `k` distinct primes, each greater than `T`, divide `m ≠ 0`, then `T^k ≤ m`.
(With `T = N^ε` and `m < N` this gives fewer than `1/ε` marks.) -/
theorem pow_card_le_of_dvd (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) (T m : ℕ) (hm : m ≠ 0)
    (hT : ∀ q ∈ Q, T < q) (hdvd : ∀ q ∈ Q, q ∣ m) : T ^ Q.card ≤ m := by
  have hprod : ∏ q ∈ Q, q ∣ m :=
    Finset.prod_primes_dvd m (fun q hq => (hQ q hq).prime) hdvd
  calc T ^ Q.card ≤ ∏ q ∈ Q, q := Finset.pow_card_le_prod _ _ _ (fun q hq => (hT q hq).le)
    _ ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hprod

/-! ### Conservation of cardinality in one progression family -/

/-- `#{x ∈ S : x ≡ a (mod q)}`. -/
def cnt (S : Finset ℕ) (q a : ℕ) : ℕ := (S.filter (fun x => x % q = a % q)).card

lemma card_eq_sum_cnt (S : Finset ℕ) {q : ℕ} (hq : 0 < q) :
    S.card = ∑ a ∈ range q, cnt S q a := by
  rw [card_eq_sum_card_fiberwise (f := fun x => x % q) (t := range q)
    (fun x _ => mem_range.mpr (Nat.mod_lt x hq))]
  apply sum_congr rfl
  intro a ha
  rw [cnt, Nat.mod_eq_of_lt (mem_range.mp ha)]

/-- **Conservation.** Let `|F| = |P|`, `P` a set of primes, `q` prime, and suppose every reduced
class `a mod q` has `|#F_a - #P_a| ≤ E`.  Then at most `1 + (q - 1)E` elements of `F \ P` are
divisible by `q`. -/
theorem conservation (F P : Finset ℕ) (q : ℕ) (hq : q.Prime) (hP : ∀ x ∈ P, x.Prime)
    (hcard : F.card = P.card) (E : ℕ)
    (hE : ∀ a, Nat.Coprime a q → |(cnt F q a : ℤ) - cnt P q a| ≤ E) :
    ((F \ P).filter (fun x => q ∣ x)).card ≤ 1 + (q - 1) * E := by
  have hq0 : 0 < q := hq.pos
  have hF := card_eq_sum_cnt F hq0
  have hPc := card_eq_sum_cnt P hq0
  obtain ⟨r, hr⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  have hrq : range q = range (r + 1) := by rw [hr]
  rw [hrq, sum_range_succ'] at hF hPc
  -- the class `0` of `P` contains at most `q`
  have hP0 : cnt P q 0 ≤ 1 := by
    rw [cnt]
    calc (P.filter (fun x => x % q = 0 % q)).card ≤ ({q} : Finset ℕ).card := by
          apply card_le_card
          intro x hx
          rw [mem_filter, Nat.zero_mod] at hx
          rw [mem_singleton]
          exact ((Nat.prime_dvd_prime_iff_eq hq (hP x hx.1)).mp
            (Nat.dvd_of_mod_eq_zero hx.2)).symm
      _ = 1 := card_singleton q
  -- each nonzero class is reduced
  have hred : ∀ a ∈ range r,
      (cnt P q (a + 1) : ℤ) - cnt F q (a + 1) ≤ E := by
    intro a ha
    have hcop : Nat.Coprime (a + 1) q := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hq]
      intro hd
      have := Nat.le_of_dvd (by omega) hd
      rw [mem_range] at ha
      omega
    have := hE (a + 1) hcop
    rw [abs_le] at this
    linarith [this.1]
  have hsum : ∑ a ∈ range r, ((cnt P q (a + 1) : ℤ) - cnt F q (a + 1)) ≤ r * E := by
    calc _ ≤ ∑ a ∈ range r, (E : ℤ) := sum_le_sum hred
      _ = r * E := by rw [sum_const, card_range, nsmul_eq_mul]
  have hF0 : (cnt F q 0 : ℤ) ≤ 1 + r * E := by
    have e1 : (F.card : ℤ) = ∑ a ∈ range r, (cnt F q (a + 1) : ℤ) + cnt F q 0 := by
      exact_mod_cast hF
    have e2 : (P.card : ℤ) = ∑ a ∈ range r, (cnt P q (a + 1) : ℤ) + cnt P q 0 := by
      exact_mod_cast hPc
    rw [sum_sub_distrib] at hsum
    have : (F.card : ℤ) = P.card := by exact_mod_cast hcard
    have hP0' : (cnt P q 0 : ℤ) ≤ 1 := by exact_mod_cast hP0
    linarith
  have hsub : ((F \ P).filter (fun x => q ∣ x)).card ≤ cnt F q 0 := by
    apply card_le_card
    intro x hx
    rw [mem_filter, mem_sdiff] at hx
    rw [mem_filter, Nat.zero_mod]
    exact ⟨hx.1.1, Nat.mod_eq_zero_of_dvd hx.2⟩
  have : r = q - 1 := by omega
  rw [← this]
  have : ((F \ P).filter (fun x => q ∣ x)).card ≤ (1 + r * E : ℤ) := by
    exact_mod_cast hsub |>.trans (by exact_mod_cast hF0)
  exact_mod_cast this

/-! ### Inequality (2) -/

lemma cnt_split (F P : Finset ℕ) (q a : ℕ) :
    (cnt F q a : ℤ) - cnt P q a = (cnt (F \ P) q a : ℤ) - cnt (P \ F) q a := by
  have h1 : cnt F q a = cnt (F \ P) q a + cnt (F ∩ P) q a := by
    rw [cnt, cnt, cnt, ← card_union_of_disjoint (disjoint_filter_filter (disjoint_sdiff_inter F P)),
      ← filter_union, sdiff_union_inter]
  have h2 : cnt P q a = cnt (P \ F) q a + cnt (F ∩ P) q a := by
    rw [inter_comm, cnt, cnt, cnt,
      ← card_union_of_disjoint (disjoint_filter_filter (disjoint_sdiff_inter P F)),
      ← filter_union, sdiff_union_inter]
  rw [h1, h2]; push_cast; ring

/-- **Inequality (2).** Let `F, P ⊆ [0, N)`, `I = F \ P`, `U = P \ F`, and let `Q` be primes not
dividing `N`.  Suppose `#F_a - #P_a ≤ E(q)` in every reduced class mod `q ∈ Q` (only the one-sided
bound in the class `N mod q` is used).  Then the insertions whose reflection has a divisor in
`Q` number at most `Σ_{q ∈ Q} E(q) + Σ_{t ∈ U} #{q ∈ Q : q ∣ N - t}`. -/
theorem detect_bound (F P : Finset ℕ) (N : ℕ) (hF : ∀ x ∈ F, x < N)
    (hP : ∀ x ∈ P, x < N) (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ ¬ q ∣ N) (E : ℕ → ℕ)
    (hE : ∀ q ∈ Q, ∀ a, Nat.Coprime a q → (cnt F q a : ℤ) - cnt P q a ≤ E q) :
    ((F \ P).filter (fun x => ∃ q ∈ Q, q ∣ N - x)).card ≤
      ∑ q ∈ Q, E q + ∑ t ∈ P \ F, (Q.filter (fun q => q ∣ N - t)).card := by
  -- in `[0, N)`, `q ∣ N - x` iff `x ≡ N (mod q)`
  have hmod : ∀ x < N, ∀ q, (q ∣ N - x ↔ x % q = N % q) := by
    intro x hx q
    rw [← Nat.modEq_iff_dvd' hx.le]
    rfl
  have hI : ∀ q ∈ Q, (((F \ P).filter (fun x => q ∣ N - x)).card : ℤ) ≤
      E q + (((P \ F).filter (fun t => q ∣ N - t)).card : ℤ) := by
    intro q hq
    have hcop : Nat.Coprime N q := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (hQ q hq).1]
      exact (hQ q hq).2
    have h := hE q hq N hcop
    rw [cnt_split] at h
    have e1 : (F \ P).filter (fun x => q ∣ N - x) = (F \ P).filter (fun x => x % q = N % q) := by
      apply filter_congr
      intro x hx
      exact hmod x (hF x (mem_sdiff.mp hx).1) q
    have e2 : (P \ F).filter (fun x => q ∣ N - x) = (P \ F).filter (fun x => x % q = N % q) := by
      apply filter_congr
      intro x hx
      exact hmod x (hP x (mem_sdiff.mp hx).1) q
    rw [e1, e2]
    rw [cnt, cnt] at h
    linarith
  have hunion : ((F \ P).filter (fun x => ∃ q ∈ Q, q ∣ N - x)).card ≤
      ∑ q ∈ Q, ((F \ P).filter (fun x => q ∣ N - x)).card := by
    calc _ ≤ (Q.biUnion (fun q => (F \ P).filter (fun x => q ∣ N - x))).card := by
          apply card_le_card
          intro x hx
          rw [mem_filter] at hx
          obtain ⟨q, hq, hd⟩ := hx.2
          exact mem_biUnion.mpr ⟨q, hq, mem_filter.mpr ⟨hx.1, hd⟩⟩
      _ ≤ _ := card_biUnion_le
  have hswap : ∑ q ∈ Q, ((P \ F).filter (fun t => q ∣ N - t)).card =
      ∑ t ∈ P \ F, (Q.filter (fun q => q ∣ N - t)).card := by
    simp only [card_filter]
    exact sum_comm
  have hsum : (∑ q ∈ Q, (((F \ P).filter (fun x => q ∣ N - x)).card : ℤ)) ≤
      ∑ q ∈ Q, ((E q : ℤ) + (((P \ F).filter (fun t => q ∣ N - t)).card : ℤ)) :=
    sum_le_sum hI
  rw [sum_add_distrib] at hsum
  have : (((F \ P).filter (fun x => ∃ q ∈ Q, q ∣ N - x)).card : ℤ) ≤
      ∑ q ∈ Q, (E q : ℤ) + ∑ t ∈ P \ F, ((Q.filter (fun q => q ∣ N - t)).card : ℤ) := by
    have h1 : (((F \ P).filter (fun x => ∃ q ∈ Q, q ∣ N - x)).card : ℤ) ≤
        ∑ q ∈ Q, (((F \ P).filter (fun x => q ∣ N - x)).card : ℤ) := by exact_mod_cast hunion
    have h2 : ∑ q ∈ Q, (((P \ F).filter (fun t => q ∣ N - t)).card : ℤ) =
        ∑ t ∈ P \ F, ((Q.filter (fun q => q ∣ N - t)).card : ℤ) := by exact_mod_cast hswap
    linarith
  exact_mod_cast this

/-! ### Counting the changes -/

/-- Unordered prime pairs `p + q = N`, `p ≤ q`, the diagonal counted once. -/
def d (N : ℕ) : ℕ := ((range (N + 1)).filter (fun p => 2 * p ≤ N ∧ p.Prime ∧ (N - p).Prime)).card

/-- Two-element prime orbits `{p, N - p}` with both endpoints deleted. -/
def b (N : ℕ) (U : Finset ℕ) : ℕ :=
  ((range N).filter (fun p => 2 * p < N ∧ p ∈ U ∧ N - p ∈ U)).card

/-- Deletions whose reflection is not prime. -/
def h (N : ℕ) (U : Finset ℕ) : ℕ := (U.filter (fun t => ¬ (N - t).Prime)).card

/-- Splitting `[0, N]` into the orbits `{x, N - x}`, `2x < N`, and the centre (`N` even). -/
lemma orbit_split {N : ℕ} (hN : N % 2 = 0) (g : ℕ → ℕ) :
    ∑ x ∈ range (N + 1), g x =
      ∑ x ∈ (range (N + 1)).filter (fun x => 2 * x < N), (g x + g (N - x)) + g (N / 2) := by
  rw [← sum_filter_add_sum_filter_not _ (fun x => 2 * x < N),
    ← sum_filter_add_sum_filter_not ((range (N + 1)).filter (fun x => ¬ 2 * x < N))
      (fun x => 2 * x = N), sum_add_distrib]
  have hdiag : ((range (N + 1)).filter (fun x => ¬ 2 * x < N)).filter (fun x => 2 * x = N) =
      {N / 2} := by
    ext x; simp only [mem_filter, mem_range, mem_singleton]; omega
  have href : ∑ x ∈ ((range (N + 1)).filter (fun x => ¬ 2 * x < N)).filter
      (fun x => ¬ 2 * x = N), g x =
        ∑ x ∈ (range (N + 1)).filter (fun x => 2 * x < N), g (N - x) := by
    refine sum_nbij' (fun x => N - x) (fun x => N - x) ?_ ?_ ?_ ?_ ?_
    · intro x hx; simp only [mem_filter, mem_range] at hx ⊢; omega
    · intro x hx; simp only [mem_filter, mem_range] at hx ⊢; omega
    · intro x hx; simp only [mem_filter, mem_range] at hx; omega
    · intro x hx; simp only [mem_filter, mem_range] at hx; omega
    · intro x hx
      simp only [mem_filter, mem_range] at hx
      rw [show N - (N - x) = x by omega]
  rw [hdiag, href, sum_singleton]
  ring

lemma ind_and (p q : Prop) [Decidable p] [Decidable q] :
    (if p ∧ q then 1 else 0 : ℕ) = if p then (if q then 1 else 0) else 0 := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

/-- **Counting the changes.** Let `N` be even, `P` the primes below `N`, and `F ⊆ [1, N)` a set
with `|F| = |P|` and no pair at `N` (`x ∈ F → N - x ∉ F`, including the diagonal).  Put
`I = F \ P` and `U = P \ F`.  Then
1. exactly `d + b` deletions have prime reflection;
2. `|I| = d + b + h`;
3. at most `h` insertions have prime reflection. -/
theorem change_count (hN : N % 2 = 0) (hP : ∀ x, x ∈ P ↔ x < N ∧ x.Prime)
    (hF : ∀ x ∈ F, 0 < x ∧ x < N) (hfree : ∀ x ∈ F, N - x ∉ F) (hcard : F.card = P.card) :
    ((P \ F).filter (fun t => (N - t).Prime)).card = d N + b N (P \ F) ∧
    (F \ P).card = d N + b N (P \ F) + h N (P \ F) ∧
    ((F \ P).filter (fun x => (N - x).Prime)).card ≤ h N (P \ F) := by
  set U := P \ F with hU
  have hUlt : ∀ t ∈ U, t < N := fun t ht => ((hP t).mp (mem_sdiff.mp ht).1).1
  -- (1) orbit by orbit
  have part1 : (U.filter (fun t => (N - t).Prime)).card = d N + b N U := by
    have eA : (U.filter (fun t => (N - t).Prime)).card =
        ∑ x ∈ range (N + 1), (if x ∈ U ∧ (N - x).Prime then 1 else 0) := by
      rw [← card_filter]
      congr 1
      ext x
      simp only [mem_filter, mem_range]
      constructor
      · rintro ⟨hx, hp⟩; exact ⟨by have := hUlt x hx; omega, hx, hp⟩
      · rintro ⟨_, hx, hp⟩; exact ⟨hx, hp⟩
    have ed : d N = ∑ x ∈ range (N + 1),
        (if 2 * x ≤ N ∧ x.Prime ∧ (N - x).Prime then 1 else 0) := by
      rw [d, card_filter]
    have eb : b N U = ∑ x ∈ (range (N + 1)).filter (fun x => 2 * x < N),
        (if x ∈ U ∧ N - x ∈ U then 1 else 0) := by
      have : (range N).filter (fun x => 2 * x < N ∧ x ∈ U ∧ N - x ∈ U) =
          ((range (N + 1)).filter (fun x => 2 * x < N)).filter (fun x => x ∈ U ∧ N - x ∈ U) := by
        ext x
        simp only [mem_filter, mem_range]
        constructor
        · rintro ⟨h1, h2, h3⟩; exact ⟨⟨by omega, h2⟩, h3⟩
        · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨by omega, h2, h3⟩
      rw [b, this, card_filter]
    have hdiag : (if N / 2 ∈ U ∧ (N - N / 2).Prime then 1 else 0) =
        (if 2 * (N / 2) ≤ N ∧ (N / 2).Prime ∧ (N - N / 2).Prime then 1 else 0) := by
      rw [show N - N / 2 = N / 2 by omega]
      by_cases hp : (N / 2).Prime
      · have hmem : N / 2 ∈ U := by
          rw [hU, mem_sdiff, hP]
          refine ⟨⟨by have := hp.pos; omega, hp⟩, fun hf => hfree _ hf ?_⟩
          rwa [show N - N / 2 = N / 2 by omega]
        simp [hp, hmem, show 2 * (N / 2) ≤ N by omega]
      · simp [hp]
    have hsum : ∑ x ∈ (range (N + 1)).filter (fun x => 2 * x < N),
        ((if x ∈ U ∧ (N - x).Prime then 1 else 0) +
          (if N - x ∈ U ∧ (N - (N - x)).Prime then 1 else 0)) =
        ∑ x ∈ (range (N + 1)).filter (fun x => 2 * x < N),
          ((if 2 * x ≤ N ∧ x.Prime ∧ (N - x).Prime then 1 else 0) +
            (if 2 * (N - x) ≤ N ∧ (N - x).Prime ∧ (N - (N - x)).Prime then 1 else 0)) +
        ∑ x ∈ (range (N + 1)).filter (fun x => 2 * x < N),
          (if x ∈ U ∧ N - x ∈ U then 1 else 0) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro x hx
      simp only [mem_filter, mem_range] at hx
      have hNx : N - (N - x) = x := by omega
      rw [hNx]
      have hnot : ¬ 2 * (N - x) ≤ N := by omega
      simp only [hnot, false_and, if_false, add_zero, show 2 * x ≤ N by omega, true_and]
      -- the pointwise identity on one orbit
      by_cases hx1 : x.Prime <;> by_cases hx2 : (N - x).Prime
      · have hxP : x ∈ P := (hP x).mpr ⟨by omega, hx1⟩
        have hyP : N - x ∈ P := (hP _).mpr ⟨by have := hx1.pos; omega, hx2⟩
        have hnf : ¬ (x ∈ F ∧ N - x ∈ F) := fun ⟨h1, h2⟩ => hfree x h1 h2
        simp only [hU, mem_sdiff, hxP, hyP, true_and, hx1, hx2, and_true, if_true]
        by_cases h1 : x ∈ F <;> by_cases h2 : N - x ∈ F <;> simp_all
      · have : ¬ (N - x ∈ U) := fun h => hx2 ((hP _).mp (mem_sdiff.mp h).1).2
        simp [hx2, this]
      · have : ¬ (x ∈ U) := fun h => hx1 ((hP _).mp (mem_sdiff.mp h).1).2
        simp [hx1, this]
      · have : ¬ (x ∈ U) := fun h => hx1 ((hP _).mp (mem_sdiff.mp h).1).2
        simp [hx1, hx2, this]
    rw [eA, ed, eb, orbit_split hN, orbit_split hN]
    omega
  -- (2) `|I| = |U|`, then split `U` by primality of the reflection
  have hIU : (F \ P).card = U.card := by
    have h1 := card_sdiff_add_card_inter F P
    have h2 := card_sdiff_add_card_inter P F
    rw [inter_comm] at h2
    rw [hU]; omega
  have part2 : (F \ P).card = d N + b N U + h N U := by
    rw [hIU, ← part1, h, card_filter_add_card_filter_not]
  -- (3) inject insertions with prime reflection into deletions with nonprime reflection
  have part3 : ((F \ P).filter (fun x => (N - x).Prime)).card ≤ h N U := by
    apply card_le_card_of_injOn (fun x => N - x)
    · intro x hx
      simp only [coe_filter, mem_sdiff, Set.mem_setOf_eq] at hx
      obtain ⟨⟨hxF, hxP⟩, hpr⟩ := hx
      have := hF x hxF
      simp only [coe_filter, hU, mem_sdiff, Set.mem_setOf_eq]
      refine ⟨⟨(hP _).mpr ⟨by omega, hpr⟩, hfree x hxF⟩, ?_⟩
      rw [show N - (N - x) = x by omega]
      exact fun hx => hxP ((hP x).mpr ⟨this.2, hx⟩)
    · intro x hx y hy hxy
      simp only [coe_filter, mem_sdiff, Set.mem_setOf_eq] at hx hy
      have := hF x hx.1.1
      have := hF y hy.1.1
      simp only at hxy
      omega
  exact ⟨part1, part2, part3⟩


end GoldbachObstruction.EditCost
