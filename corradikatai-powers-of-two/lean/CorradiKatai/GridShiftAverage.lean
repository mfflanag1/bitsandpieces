import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Grid-Shift Averaging, Finite-`X` Multiplicative Moments, and Auxiliary Identities

Formalizes the elementary finite-sum and modular-arithmetic cores of Sections 2 and 3 of
*Unconditional, Self-Contained Finite-Range Divisor-Graph Trace Bounds
and Effective Polynomial Corrádi–Kátai Estimates at 2^k*:

1. **Grid-Shift Averaging (Theorem 1(2)):**
   Exact identity averaging the shifted `[1, X]` boundary strip `Bd^(t)` over all `D₀`
   grid shifts `t ∈ {0, ..., D₀ - 1}`:
     `(1 / D₀) ∑_{t < D₀} ∑_{x ∈ Bd^(t) ∩ [1, X]} W(x) = (w / D₀) ∑_{1 ≤ x ≤ X} W(x)`.
2. **Exact Finite-`X` Multiplicative Moments (eq. (2.24)):**
   Without any `Q_S`-periodicity hypothesis, for any finite set of primes `S` and nonnegative
   weights `α : ℕ → ℝ`,
     `(1 / X) ∑_{1 ≤ x ≤ X} ∏_{p ∈ S} (1 + α(p) 1_{p ∣ x}) ≤ ∏_{p ∈ S} (1 + α(p) / p)`.
   Combining (1) and (2) gives the exact boundary bound `(w / D₀) L₀ X`.
3. **Binomial Identity (Lemma 2.16(2)):**
   `C(y, k) * C(y - k, j) = C(k + j, k) * C(y, k + j) ≤ 2^(k + j) * C(y, k + j)`.
4. **Absence of Real Primitive Characters for `16 ∣ q*` (Lemma 3.6):**
   For every `b ≥ 4`, `(5^(2^(b - 4)))^2 ≡ 1 + 2^(b - 1) [MOD 2^b]`, so every real-valued
   multiplicative character mod `2^b` evaluates to `+1` on `1 + 2^(b - 1)`.
-/

namespace CorradiKatai
namespace GridShiftAverage

open scoped BigOperators

/-- Intra-block position in `{0, ..., D₀ - 1}` of `x ≥ 1` under grid shift `t < D₀`:
`x ∈ I_k^(t) = {k D₀ + t + 1, ..., (k + 1) D₀ + t}` has position `(x + D₀ - 1 - t) % D₀`. -/
def blockPos (D₀ t x : ℕ) : ℕ :=
  (x + D₀ - 1 - t) % D₀

/-- Boundary strip predicate: `x` lies in the last `w` positions of its `t`-shifted block. -/
def inBoundaryStrip (D₀ w t x : ℕ) : Prop :=
  D₀ - w ≤ blockPos D₀ t x

instance (D₀ w t x : ℕ) : Decidable (inBoundaryStrip D₀ w t x) :=
  inferInstanceAs (Decidable (D₀ - w ≤ blockPos D₀ t x))

/-- For fixed `x ≥ 1` and `t < D₀`, the map `t ↦ (x + D₀ - 1 - t) % D₀` is an involution on
`{0, ..., D₀ - 1}`. -/
lemma blockPos_involutive {D₀ x t : ℕ} (hD : 0 < D₀) (hx : 1 ≤ x) (ht : t < D₀) :
    blockPos D₀ (blockPos D₀ t x) x = t := by
  dsimp [blockPos]
  set r := (x + D₀ - 1 - t) % D₀
  have hr : r < D₀ := Nat.mod_lt _ hD
  have hmod : (x + D₀ - 1 - r) ≡ t [MOD D₀] := by
    have h1 : (x + D₀ - 1 - r) + r = (x + D₀ - 1 - t) + t := by omega
    have h2 : (x + D₀ - 1 - r) + (x + D₀ - 1 - t) ≡ (x + D₀ - 1 - r) + r [MOD D₀] :=
      (Nat.mod_modEq (x + D₀ - 1 - t) D₀).symm.add_left _
    rw [h1, add_comm (x + D₀ - 1 - t) t] at h2
    exact Nat.ModEq.add_right_cancel' (x + D₀ - 1 - t) h2
  simpa [Nat.ModEq, Nat.mod_eq_of_lt ht] using hmod

/-- For every `x ≥ 1` and `w ≤ D₀` (`D₀ > 0`), `x` falls in the boundary strip `Bd^(t)` for
**exact** count `w` of shifts `t ∈ {0, ..., D₀ - 1}`. -/
theorem card_boundary_shifts {D₀ w x : ℕ} (hD : 0 < D₀) (hw : w ≤ D₀) (hx : 1 ≤ x) :
    ((Finset.range D₀).filter (fun t => inBoundaryStrip D₀ w t x)).card = w := by
  have hbij :
      ((Finset.range D₀).filter (fun t => inBoundaryStrip D₀ w t x)).card =
        (Finset.Ico (D₀ - w) D₀).card := by
    apply Finset.card_bij (fun t _ => blockPos D₀ t x)
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_range, inBoundaryStrip] at ht
      simp only [Finset.mem_Ico]
      exact ⟨ht.2, Nat.mod_lt _ hD⟩
    · intro t₁ ht₁ t₂ ht₂ heq
      simp only [Finset.mem_filter, Finset.mem_range] at ht₁ ht₂
      have h1 := blockPos_involutive hD hx ht₁.1
      have h2 := blockPos_involutive hD hx ht₂.1
      rw [heq] at h1
      omega
    · intro r hr
      simp only [Finset.mem_Ico] at hr
      refine ⟨blockPos D₀ r x, ?_, blockPos_involutive hD hx hr.2⟩
      simp only [Finset.mem_filter, Finset.mem_range, inBoundaryStrip]
      refine ⟨Nat.mod_lt _ hD, ?_⟩
      rw [blockPos_involutive hD hx hr.2]
      exact hr.1
  rw [hbij, Nat.card_Ico]
  omega

/-- Exact Grid-Shift Averaging Identity (Theorem 1(2)): for ANY function `W : ℕ → ℝ`, `D₀ > 0`,
`w ≤ D₀`, and `X : ℕ`,
`(1 / D₀) ∑_{t < D₀} ∑_{x ∈ [1, X], x ∈ Bd^(t)} W(x) = (w / D₀) ∑_{x ∈ [1, X]} W(x)`. -/
theorem grid_shift_average_exact {D₀ w : ℕ} (hD : 0 < D₀) (hw : w ≤ D₀) (X : ℕ) (W : ℕ → ℝ) :
    (1 / (D₀ : ℝ)) *
        ∑ t ∈ Finset.range D₀,
          ∑ x ∈ (Finset.Icc 1 X).filter (fun x => inBoundaryStrip D₀ w t x), W x =
      ((w : ℝ) / (D₀ : ℝ)) * ∑ x ∈ Finset.Icc 1 X, W x := by
  have hsum :
      ∑ t ∈ Finset.range D₀,
          ∑ x ∈ (Finset.Icc 1 X).filter (fun x => inBoundaryStrip D₀ w t x), W x =
        (w : ℝ) * ∑ x ∈ Finset.Icc 1 X, W x := by
    calc
      ∑ t ∈ Finset.range D₀,
          ∑ x ∈ (Finset.Icc 1 X).filter (fun x => inBoundaryStrip D₀ w t x), W x
          = ∑ t ∈ Finset.range D₀,
              ∑ x ∈ Finset.Icc 1 X, if inBoundaryStrip D₀ w t x then W x else 0 := by
            congr 1; ext t; rw [Finset.sum_filter]
      _ = ∑ x ∈ Finset.Icc 1 X,
            ∑ t ∈ Finset.range D₀, if inBoundaryStrip D₀ w t x then W x else 0 :=
            Finset.sum_comm
      _ = ∑ x ∈ Finset.Icc 1 X, (w : ℝ) * W x := by
            apply Finset.sum_congr rfl
            intro x hx
            have hx1 : 1 ≤ x := (Finset.mem_Icc.mp hx).1
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
              card_boundary_shifts hD hw hx1]
      _ = (w : ℝ) * ∑ x ∈ Finset.Icc 1 X, W x := by rw [Finset.mul_sum]
  rw [hsum]
  ring

/-- Exact count of multiples of `m > 0` in `{1, ..., X}` is `X / m`. -/
lemma card_multiples_Icc {m : ℕ} (hm : 0 < m) (X : ℕ) :
    ((Finset.Icc 1 X).filter (fun x => m ∣ x)).card = X / m := by
  have hbij :
      ((Finset.Icc 1 X).filter (fun x => m ∣ x)).card = (Finset.range (X / m)).card := by
    apply Finset.card_bij (fun x _ => x / m - 1)
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_Icc] at hx
      rcases hx.2 with ⟨k, rfl⟩
      simp only [Finset.mem_range]
      have hk1 : 1 ≤ k := by
        by_contra h
        push Not at h
        have : k = 0 := by omega
        subst this
        omega
      have hdiv : m * k / m = k := Nat.mul_div_right k hm
      rw [hdiv]
      have hle : k ≤ X / m := (Nat.le_div_iff_mul_le hm).mpr (by linarith)
      omega
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [Finset.mem_filter, Finset.mem_Icc] at hx₁ hx₂
      rcases hx₁.2 with ⟨k₁, rfl⟩
      rcases hx₂.2 with ⟨k₂, rfl⟩
      have hk1 : 1 ≤ k₁ := by
        by_contra h
        push Not at h
        have h0 : k₁ = 0 := by omega
        subst h0
        omega
      have hk2 : 1 ≤ k₂ := by
        by_contra h
        push Not at h
        have h0 : k₂ = 0 := by omega
        subst h0
        omega
      rw [Nat.mul_div_right k₁ hm, Nat.mul_div_right k₂ hm] at heq
      have : k₁ = k₂ := by omega
      rw [this]
    · intro j hj
      simp only [Finset.mem_range] at hj
      refine ⟨m * (j + 1), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨?_, ?_⟩, dvd_mul_right m (j + 1)⟩
        · exact Nat.mul_le_mul (by omega : 1 ≤ m) (by omega : 1 ≤ j + 1)
        · have hle : j + 1 ≤ X / m := by omega
          exact (Nat.le_div_iff_mul_le hm).mp hle |> fun h => by linarith
      · rw [Nat.mul_div_right (j + 1) hm]
        omega
  rw [hbij, Finset.card_range]

/-- Upper bound `#{x ∈ [1, X] : m ∣ x} ≤ X / m` in `ℝ`. -/
lemma card_multiples_Icc_le {m : ℕ} (hm : 0 < m) (X : ℕ) :
    (((Finset.Icc 1 X).filter (fun x => m ∣ x)).card : ℝ) ≤ (X : ℝ) / (m : ℝ) := by
  rw [card_multiples_Icc hm X]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  rw [le_div_iff₀ hm_pos]
  exact_mod_cast Nat.div_mul_le_self X m

/-- If every prime in `I` divides `x`, then their product divides `x`. -/
private lemma prod_primes_dvd_of_forall_dvd (I : Finset ℕ) (hI : ∀ p ∈ I, Nat.Prime p) {x : ℕ}
    (hdvd : ∀ p ∈ I, p ∣ x) : (∏ p ∈ I, p) ∣ x := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_prime : Nat.Prime a := hI a (Finset.mem_insert_self a s)
    have hs_prime : ∀ p ∈ s, Nat.Prime p := fun p hp => hI p (Finset.mem_insert_of_mem hp)
    have ha_dvd : a ∣ x := hdvd a (Finset.mem_insert_self a s)
    have hs_dvd : (∏ p ∈ s, p) ∣ x := ih hs_prime (fun p hp => hdvd p (Finset.mem_insert_of_mem hp))
    have hcop : Nat.Coprime a (∏ p ∈ s, p) :=
      Nat.Coprime.prod_right fun p hp =>
        (Nat.coprime_primes ha_prime (hs_prime p hp)).mpr (fun h => ha (h ▸ hp))
    exact hcop.mul_dvd_of_dvd_of_dvd ha_dvd hs_dvd

/-- Product expansion of `W(x) = ∏_{p ∈ S} (1 + α(p) 1_{p ∣ x})` over subsets `I ⊆ S`
for any finite set of primes `S`. -/
lemma prod_one_add_prime_dvd_eq_powerset (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (α : ℕ → ℝ) (x : ℕ) :
    (∏ p ∈ S, (1 + if p ∣ x then α p else 0)) =
      ∑ I ∈ S.powerset, if (∏ p ∈ I, p) ∣ x then (∏ p ∈ I, α p) else 0 := by
  rw [Finset.prod_one_add]
  apply Finset.sum_congr rfl
  intro I hI
  have hI_sub : I ⊆ S := Finset.mem_powerset.mp hI
  by_cases hdvd : (∏ p ∈ I, p) ∣ x
  · rw [if_pos hdvd]
    apply Finset.prod_congr rfl
    intro p hp
    have hpx : p ∣ x := dvd_trans (Finset.dvd_prod_of_mem id hp) hdvd
    rw [if_pos hpx]
  · rw [if_neg hdvd]
    have hnotall : ¬ ∀ p ∈ I, p ∣ x := by
      intro hall
      exact hdvd (prod_primes_dvd_of_forall_dvd I (fun p hp => hS p (hI_sub hp)) hall)
    push Not at hnotall
    obtain ⟨p0, hp0, hndvd⟩ := hnotall
    apply Finset.prod_eq_zero hp0
    rw [if_neg hndvd]

/-- Exact Finite-`X` Moment Bound (eq. (2.24)): without ANY `Q_S`-periodicity hypothesis,
for every finite set of primes `S`, nonnegative weights `α`, and every `X ≥ 1`,
`(1 / X) ∑_{1 ≤ x ≤ X} W(x) ≤ ∏_{p ∈ S} (1 + α(p) / p)`. -/
theorem finite_X_W_moment_le (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (α : ℕ → ℝ) (hα : ∀ p ∈ S, 0 ≤ α p) {X : ℕ} (hX : 1 ≤ X) :
    (1 / (X : ℝ)) * ∑ x ∈ Finset.Icc 1 X, (∏ p ∈ S, (1 + if p ∣ x then α p else 0)) ≤
      ∏ p ∈ S, (1 + α p / (p : ℝ)) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hsum :
      ∑ x ∈ Finset.Icc 1 X, (∏ p ∈ S, (1 + if p ∣ x then α p else 0)) ≤
        (X : ℝ) * ∏ p ∈ S, (1 + α p / (p : ℝ)) := by
    calc
      ∑ x ∈ Finset.Icc 1 X, (∏ p ∈ S, (1 + if p ∣ x then α p else 0))
          = ∑ x ∈ Finset.Icc 1 X,
              ∑ I ∈ S.powerset, if (∏ p ∈ I, p) ∣ x then (∏ p ∈ I, α p) else 0 := by
            apply Finset.sum_congr rfl
            intro x _
            exact prod_one_add_prime_dvd_eq_powerset S hS α x
      _ = ∑ I ∈ S.powerset,
            ∑ x ∈ Finset.Icc 1 X, if (∏ p ∈ I, p) ∣ x then (∏ p ∈ I, α p) else 0 :=
            Finset.sum_comm
      _ = ∑ I ∈ S.powerset,
            (((Finset.Icc 1 X).filter (fun x => (∏ p ∈ I, p) ∣ x)).card : ℝ) * (∏ p ∈ I, α p) := by
            apply Finset.sum_congr rfl
            intro I _
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ I ∈ S.powerset, ((X : ℝ) / ((∏ p ∈ I, p : ℕ) : ℝ)) * (∏ p ∈ I, α p) := by
            apply Finset.sum_le_sum
            intro I hI
            have hI_sub : I ⊆ S := Finset.mem_powerset.mp hI
            have hm_pos : 0 < ∏ p ∈ I, p :=
              Finset.prod_pos fun p hp => (hS p (hI_sub hp)).pos
            have hα_nonneg : 0 ≤ ∏ p ∈ I, α p :=
              Finset.prod_nonneg fun p hp => hα p (hI_sub hp)
            exact mul_le_mul_of_nonneg_right (card_multiples_Icc_le hm_pos X) hα_nonneg
      _ = (X : ℝ) * ∑ I ∈ S.powerset, ∏ p ∈ I, (α p / (p : ℝ)) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro I _
            rw [Nat.cast_prod, Finset.prod_div_distrib]
            ring
      _ = (X : ℝ) * ∏ p ∈ S, (1 + α p / (p : ℝ)) := by
            rw [Finset.prod_one_add]
  have := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / (X : ℝ))
  refine this.trans_eq ?_
  field_simp [hX_pos.ne']

/-- Combined Grid-Shift Averaging Boundary Bound (Theorem 1(2), zero `Q_S`-periodicity):
`(1 / D₀) ∑_{t < D₀} ∑_{x ∈ Bd^(t) ∩ [1, X]} W(x) ≤ (w / D₀) * L₀ * X`. -/
theorem grid_shift_average_W_bound {D₀ w : ℕ} (hD : 0 < D₀) (hw : w ≤ D₀)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (α : ℕ → ℝ) (hα : ∀ p ∈ S, 0 ≤ α p) {X : ℕ} (hX : 1 ≤ X) :
    (1 / (D₀ : ℝ)) *
        ∑ t ∈ Finset.range D₀,
          ∑ x ∈ (Finset.Icc 1 X).filter (fun x => inBoundaryStrip D₀ w t x),
            (∏ p ∈ S, (1 + if p ∣ x then α p else 0)) ≤
      ((w : ℝ) / (D₀ : ℝ)) * (∏ p ∈ S, (1 + α p / (p : ℝ))) * (X : ℝ) := by
  rw [grid_shift_average_exact hD hw X]
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hmom := finite_X_W_moment_le S hS α hα hX
  have hsum : ∑ x ∈ Finset.Icc 1 X, (∏ p ∈ S, (1 + if p ∣ x then α p else 0)) ≤
      (∏ p ∈ S, (1 + α p / (p : ℝ))) * (X : ℝ) := by
    have := mul_le_mul_of_nonneg_right hmom hX_pos.le
    have hsimp : (1 / (X : ℝ)) *
        (∑ x ∈ Finset.Icc 1 X, ∏ p ∈ S, (1 + if p ∣ x then α p else 0)) * (X : ℝ) =
        ∑ x ∈ Finset.Icc 1 X, ∏ p ∈ S, (1 + if p ∣ x then α p else 0) := by
      field_simp [hX_pos.ne']
    linarith
  have hwD : (0 : ℝ) ≤ (w : ℝ) / (D₀ : ℝ) := by positivity
  calc
    ((w : ℝ) / (D₀ : ℝ)) * ∑ x ∈ Finset.Icc 1 X, (∏ p ∈ S, (1 + if p ∣ x then α p else 0))
        ≤ ((w : ℝ) / (D₀ : ℝ)) * ((∏ p ∈ S, (1 + α p / (p : ℝ))) * (X : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum hwD
    _ = ((w : ℝ) / (D₀ : ℝ)) * (∏ p ∈ S, (1 + α p / (p : ℝ))) * (X : ℝ) := by ring

/-- Lemma 2.16(2) exact binomial identity:
`C(y, k) * C(y - k, j) = C(k + j, k) * C(y, k + j)`. -/
theorem binomial_double_choose_eq (y k j : ℕ) :
    Nat.choose y k * Nat.choose (y - k) j = Nat.choose (k + j) k * Nat.choose y (k + j) := by
  have h := Nat.choose_mul (n := y) (k := k + j) (s := k) (by omega : k ≤ k + j)
  -- `Nat.choose_mul` states: `y.choose (k + j) * (k + j).choose k = y.choose k * (y - k).choose (k + j - k)`
  simp only [Nat.add_sub_cancel_left] at h
  linarith

/-- Lemma 2.16(2) upper bound: `C(y, k) * C(y - k, j) ≤ 2^(k + j) * C(y, k + j)`. -/
theorem binomial_double_choose_le (y k j : ℕ) :
    Nat.choose y k * Nat.choose (y - k) j ≤ 2 ^ (k + j) * Nat.choose y (k + j) := by
  rw [binomial_double_choose_eq]
  have hle : Nat.choose (k + j) k ≤ 2 ^ (k + j) := by
    have hsum : Nat.choose (k + j) k ≤ ∑ i ∈ Finset.range (k + j + 1), Nat.choose (k + j) i :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
    rwa [Nat.sum_range_choose] at hsum
  exact Nat.mul_le_mul_right _ hle

private lemma one_add_two_pow_lt_five_pow {k : ℕ} (hk : 4 ≤ k) :
    1 + 2 ^ (k - 1) < 5 ^ (2 ^ (k - 3)) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ j hj ihj =>
    have hexp' : 2 ^ (j + 1 - 3) = 2 ^ (j - 3) * 2 := by
      rw [show j + 1 - 3 = (j - 3) + 1 by omega, pow_succ]
    rw [hexp', pow_mul, show j + 1 - 1 = j by omega]
    have hj1 : 2 ^ j = 2 * 2 ^ (j - 1) := by
      cases j with
      | zero => omega
      | succ n => simp [pow_succ, mul_comm]
    have hpos : 2 ≤ 2 ^ (j - 1) := by
      have : 1 ≤ j - 1 := by omega
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (j - 1) := Nat.pow_le_pow_right (by norm_num) this
    nlinarith

/-- Lemma 3.6 (algebraic core): for every `b ≥ 4`, `5^(2^(b - 3)) ≡ 1 + 2^(b - 1) [MOD 2^b]`. -/
theorem five_pow_two_pow_mod {b : ℕ} (hb : 4 ≤ b) :
    5 ^ (2 ^ (b - 3)) ≡ 1 + 2 ^ (b - 1) [MOD 2 ^ b] := by
  induction b, hb using Nat.le_induction with
  | base =>
    change 5 ^ 2 ≡ 1 + 2 ^ 3 [MOD 2 ^ 4]
    decide
  | succ k hk ih =>
    have hexp : 2 ^ (k + 1 - 3) = 2 ^ (k - 3) * 2 := by
      rw [show k + 1 - 3 = (k - 3) + 1 by omega, pow_succ]
    have hsub2 : k + 1 - 1 = k := by omega
    rw [hexp, pow_mul, hsub2]
    have hgt : 1 + 2 ^ (k - 1) < 5 ^ (2 ^ (k - 3)) := one_add_two_pow_lt_five_pow hk
    obtain ⟨m, hm⟩ := (Nat.modEq_iff_dvd' hgt.le).mp ih.symm
    have hEq : 5 ^ 2 ^ (k - 3) = 1 + 2 ^ (k - 1) + 2 ^ k * m := by omega
    rw [hEq]
    have h2k : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have h2km1 : 2 ^ k = 2 * 2 ^ (k - 1) := by
      cases k with
      | zero => omega
      | succ j => simp [pow_succ, mul_comm]
    have hsq : (1 + 2 ^ (k - 1) + 2 ^ k * m) ^ 2 =
        (1 + 2 ^ k) + 2 ^ (k + 1) * (2 ^ (k - 3) + m + 2 ^ (k - 1) * m + 2 ^ (k - 1) * m ^ 2) := by
      have hpow_a : 2 ^ (k - 1) * 2 ^ (k - 1) = 2 ^ (k + 1) * 2 ^ (k - 3) := by
        rw [← pow_add, ← pow_add]
        congr 1; omega
      have hpow_b : 2 ^ k * 2 ^ k = 2 ^ (k + 1) * 2 ^ (k - 1) := by
        rw [← pow_add, ← pow_add]
        congr 1; omega
      have hpow_c : 2 ^ (k - 1) * 2 ^ k = 2 ^ (k + 1) * 2 ^ (k - 2) := by
        rw [← pow_add, ← pow_add]
        congr 1; omega
      have hpow_d : 2 * 2 ^ (k - 2) = 2 ^ (k - 1) := by
        have : k - 1 = (k - 2) + 1 := by omega
        rw [this, pow_succ]; ring
      calc
        (1 + 2 ^ (k - 1) + 2 ^ k * m) ^ 2
            = 1 + 2 * 2 ^ (k - 1) + 2 ^ (k - 1) * 2 ^ (k - 1) +
                2 * 2 ^ k * m + 2 * (2 ^ (k - 1) * 2 ^ k) * m + (2 ^ k * 2 ^ k) * m ^ 2 := by ring
        _ = 1 + 2 ^ k + 2 ^ (k + 1) * 2 ^ (k - 3) +
              2 ^ (k + 1) * m + 2 * (2 ^ (k + 1) * 2 ^ (k - 2)) * m +
              2 ^ (k + 1) * 2 ^ (k - 1) * m ^ 2 := by
            rw [← h2km1, hpow_a, ← h2k, hpow_c, hpow_b]
        _ = (1 + 2 ^ k) + 2 ^ (k + 1) *
              (2 ^ (k - 3) + m + (2 * 2 ^ (k - 2)) * m + 2 ^ (k - 1) * m ^ 2) := by ring
        _ = (1 + 2 ^ k) + 2 ^ (k + 1) *
              (2 ^ (k - 3) + m + 2 ^ (k - 1) * m + 2 ^ (k - 1) * m ^ 2) := by rw [hpow_d]
    rw [hsq]
    change ((1 + 2 ^ k) + 2 ^ (k + 1) * _) % 2 ^ (k + 1) = (1 + 2 ^ k) % 2 ^ (k + 1)
    rw [Nat.add_mul_mod_self_left]

/-- Lemma 3.6 (square form): for every `b ≥ 4`, `1 + 2^(b - 1)` is a square mod `2^b`,
witnessed explicitly by `5^(2^(b - 4))`. -/
theorem one_add_two_pow_is_square_mod {b : ℕ} (hb : 4 ≤ b) :
    (5 ^ (2 ^ (b - 4))) ^ 2 ≡ 1 + 2 ^ (b - 1) [MOD 2 ^ b] := by
  have h : 2 ^ (b - 3) = 2 ^ (b - 4) * 2 := by
    have : b - 3 = (b - 4) + 1 := by omega
    rw [this, pow_succ]
  rw [← pow_mul, ← h]
  exact five_pow_two_pow_mod hb

/-- Lemma 3.6 (character consequence): any real-valued function `χ : ℕ → ℝ` that is periodic
mod `2^b` (`b ≥ 4`), multiplicative, and satisfies `χ(a)^2 = 1` on odd `a` must satisfy
`χ(1 + 2^(b - 1)) = 1` (hence cannot be primitive mod `2^b`). -/
theorem real_char_imprimitive_mod_sixteen_dvd {b : ℕ} (hb : 4 ≤ b) (χ : ℕ → ℝ)
    (hper : ∀ m n, m ≡ n [MOD 2 ^ b] → χ m = χ n)
    (hmul : ∀ m n, χ (m * n) = χ m * χ n)
    (hreal : ∀ a, Odd a → (χ a) ^ 2 = 1) :
    χ (1 + 2 ^ (b - 1)) = 1 := by
  have hsq := one_add_two_pow_is_square_mod hb
  rw [← hper _ _ hsq, sq, hmul, ← sq]
  exact hreal _ (Odd.pow (by decide : Odd 5))

end GridShiftAverage
end CorradiKatai
