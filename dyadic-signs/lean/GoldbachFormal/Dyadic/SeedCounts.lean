import GoldbachFormal.Dyadic.SeedDensity
import GoldbachFormal.Dyadic.TwoRow
import Mathlib.NumberTheory.SumPrimeReciprocals

namespace DyadicSign

open Finset Filter
open scoped Classical Topology BigOperators

/-- The qualitative part of the prime-index count needed for classification. Counts are below N. -/
def PositiveSeedShare (p : ℕ) : Prop := ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
  c * (Nat.count Nat.Prime N : ℝ) ≤ (Nat.count (PrimeSeed p) N : ℝ)

private noncomputable def weight (n : ℕ) : ℝ := ((max 1 n : ℕ) : ℝ)⁻¹

private noncomputable def weighted (A : ℕ → Prop) (N : ℕ) : ℝ :=
  ∑ n ∈ range N, if A n then weight n else 0

private theorem weight_mono (n : ℕ) : weight (n+1) ≤ weight n := by
  unfold weight
  apply inv_anti₀ (by positivity)
  exact_mod_cast (max_le_max_left 1 (Nat.le_succ n))

/-- Summation by parts with a uniform additive error in the count. -/
private theorem weighted_count_comparison (A B : ℕ → Prop) [DecidablePred A] [DecidablePred B] {c C : ℝ}
    (count : ∀ n, 0 ≤ (Nat.count A n : ℝ) - c * (Nat.count B n : ℝ) + C) (N : ℕ) :
    c * weighted B N ≤ weighted A N + C := by
  let D := fun n => (Nat.count A n : ℝ) - c * (Nat.count B n : ℝ) + C
  have invariant (n : ℕ) : D n * weight n ≤ weighted A n - c*weighted B n + C := by
    induction n with
    | zero => simp [D,weight,weighted]
    | succ n ih =>
      have mono := mul_le_mul_of_nonneg_left (weight_mono n) (count (n+1))
      apply le_trans mono
      change D (n+1)*weight n ≤ _
      simp only [weighted,sum_range_succ] at ih ⊢
      dsimp only [D] at ih ⊢
      rw [Nat.count_succ A,Nat.count_succ B]
      by_cases ha : A n <;> by_cases hb : B n <;> simp [ha,hb] at * <;> linarith
  have pos : 0 ≤ weight N := by unfold weight; positivity
  have lower : 0 ≤ D N * weight N := mul_nonneg (count N) pos
  linarith [invariant N]

private theorem prime_sums_unbounded (L : ℝ) : ∃ N, L < weighted Nat.Prime N := by
  by_contra! bounded
  apply not_summable_one_div_on_primes
  apply summable_of_sum_range_le (c:=L)
  · intro n; exact Set.indicator_nonneg (fun p _ => by positivity) _
  · intro N
    refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) (bounded N)
    intro n _
    by_cases hp : n.Prime
    · simp [Set.indicator,hp, weight, max_eq_right hp.one_lt.le, one_div]
    · simp [Set.indicator,hp]

/-- A positive lower share among the primes implies divergent reciprocal seed weight. -/
theorem richSeeds_of_positive_share {p : ℕ} (share : PositiveSeedShare p) : RichSeeds p := by
  obtain ⟨c,hc,N₀,large⟩ := share
  let C := c * (N₀ : ℝ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have count (N) : 0 ≤ (Nat.count (PrimeSeed p) N : ℝ) - c*(Nat.count Nat.Prime N : ℝ) + C := by
    by_cases hn : N₀ ≤ N
    · linarith [large N hn]
    · have bound : (Nat.count Nat.Prime N : ℝ) ≤ N₀ := by
        exact_mod_cast (Nat.count_le Nat.Prime).trans (le_of_not_ge hn)
      dsimp [C]
      linarith [mul_le_mul_of_nonneg_left bound hc.le, Nat.cast_nonneg (Nat.count (PrimeSeed p) N) (α:=ℝ)]
  intro L
  obtain ⟨N,hN⟩ := prime_sums_unbounded ((L+C)/c)
  have h := weighted_count_comparison (PrimeSeed p) Nat.Prime count N
  refine ⟨(range N).filter (PrimeSeed p),fun _ ha => (mem_filter.mp ha).2,?_⟩
  have hw : weighted (PrimeSeed p) N = ∑ ℓ ∈ (range N).filter (PrimeSeed p), (ℓ : ℝ)⁻¹ := by
    unfold weighted
    rw [← sum_filter]
    apply sum_congr rfl
    intro q hq
    exact congrArg (fun n : ℕ => (n:ℝ)⁻¹) (max_eq_right (mem_filter.mp hq).2.1.one_lt.le)
  rw [hw] at h
  linarith [(div_lt_iff₀ hc).mp hN]

/-- The qualitative fixed-sign classification from a positive lower seed share for each prime. -/
theorem classification_of_prime_seed_counts (share : ∀ p, 11 ≤ p → p.Prime → PositiveSeedShare p)
    {h : ℕ → ℤ} (H : OddSign h) :
    (¬ HasNaturalDensity (fun k => 3 ≤ k ∧ Admissible k h) 0) ↔ FitsModel h :=
  positive_upper_density_iff_model (fun p hp pp => richSeeds_of_positive_share (share p hp pp)) H

/-- An arithmetic witness at prime index ℓ. The predicate involves only integers,
primality, divisibility, a norm equation and the strict positivity window. -/
def PellSeed (p ℓ : ℕ) : Prop := ℓ.Prime ∧ ∃ b d U V : ℕ,
  d < b ∧ (b-d)%4 = 2 ∧ d ∣ p-8 ∧ b ∣ V*V ∧ Odd V ∧
  V*V = p*(p-8)*(U*U) + 2*2^(ℓ+2) ∧ b*(p*(p-8)*(U*U)) < d*(V*V)

theorem primeSeed_of_pellSeed {p ℓ : ℕ} (witness : PellSeed p ℓ) : PrimeSeed p ℓ := by
  rcases witness with ⟨prime,b,d,U,V,hdb,mod4,ds,bv,odd,norm,window⟩
  exact ⟨prime,fun _ H => two_row (by have := prime.two_le; omega) hdb mod4 ds bv odd norm window H⟩

/-- The outstanding number-theoretic input, expressed without quantification over signs. -/
def PellSeedShare (p : ℕ) : Prop := ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
  c * (Nat.count Nat.Prime N : ℝ) ≤ (Nat.count (PellSeed p) N : ℝ)

theorem positive_share_of_pell {p : ℕ} (share : PellSeedShare p) : PositiveSeedShare p := by
  obtain ⟨c,hc,K,lower⟩ := share
  refine ⟨c,hc,K,fun N hN => (lower N hN).trans ?_⟩
  exact_mod_cast (Nat.count_mono_left (n:=N) (fun _ _ => primeSeed_of_pellSeed (p:=p)))

theorem classification_of_pell_counts (share : ∀ p, 11 ≤ p → p.Prime → PellSeedShare p)
    {h : ℕ → ℤ} (H : OddSign h) :
    (¬ HasNaturalDensity (fun k => 3 ≤ k ∧ Admissible k h) 0) ↔ FitsModel h :=
  classification_of_prime_seed_counts (fun p hp pp => positive_share_of_pell (share p hp pp)) H

/-- The two hostile characters, identified on the original odd domain. -/
def HostileModel (g : ℕ → ℤ) : Prop :=
  (∀ n, Odd n → g n = ZMod.χ₄ (n : ZMod 4)) ∨
  (∀ n, Odd n → g n = ZMod.χ₈' (n : ZMod 8))

def HostileAt (g : ℕ → ℤ) (k : ℕ) : Prop :=
  3 ≤ k ∧ ∀ n, Odd n → n < 2^k → g n * g (2^k-n) = -1

private def twist (g : ℕ → ℤ) (n : ℕ) := g n * ZMod.χ₄ (n : ZMod 4)

private theorem chi4_sign {n : ℕ} (odd : Odd n) :
    ZMod.χ₄ (n : ZMod 4) = 1 ∨ ZMod.χ₄ (n : ZMod 4) = -1 := by
  rw [ZMod.χ₄_nat_eq_if_mod_four]
  have := Nat.odd_iff.mp odd
  split_ifs <;> omega

private theorem twist_sign {g : ℕ → ℤ} (G : OddSign g) : OddSign (twist g) where
  mul a b ha hb := by simp only [twist,G.mul a b ha hb,Nat.cast_mul,map_mul]; ring
  sign n hn := by
    unfold twist
    rcases G.sign n hn with h|h <;> rcases chi4_sign hn with r|r <;> rw [h,r] <;> norm_num

private theorem hostile_pred {g : ℕ → ℤ} (G : OddSign g) :
    HostileAt g = (fun k => 3 ≤ k ∧ Admissible k (twist g)) := by
  funext k
  apply propext
  constructor
  · rintro ⟨hk,all⟩
    exact ⟨hk,twist_sign G,(reflOdd_iff_reflEven_mul_chi4 (by omega : 2 ≤ k) G).mp all⟩
  · rintro ⟨hk,H⟩
    exact ⟨hk,(reflOdd_iff_reflEven_mul_chi4 (by omega : 2 ≤ k) G).mpr H.refl⟩

private theorem fits_twist {g : ℕ → ℤ} : FitsModel (twist g) ↔ HostileModel g := by
  have rel (n : ℕ) : ZMod.χ₈' (n : ZMod 8) = ZMod.χ₄ (n : ZMod 4) * chi8 n := by
    rw [ZMod.χ₈'_eq_χ₄_mul_χ₈]; simp [chi8]
  constructor
  · intro fits
    by_cases h3 : twist g 3 = 1
    · left; intro n odd
      have en := fits n odd
      simp only [signModel,if_pos h3] at en
      unfold twist at en
      rcases chi4_sign odd with e|e <;> rw [e] at en ⊢ <;> linarith
    · right; intro n odd
      have en := fits n odd
      simp only [signModel,if_neg h3] at en
      unfold twist at en
      rw [rel n]
      rcases chi4_sign odd with e|e <;> rw [e] at en ⊢ <;> linarith
  · rintro (all|all)
    · have h3 : twist g 3 = 1 := by rw [twist, all 3 (by decide)]; decide
      intro n odd
      simp only [signModel,if_pos h3]
      rw [twist,all n odd]
      rcases chi4_sign odd with e|e <;> rw [e] <;> norm_num
    · have h3 : twist g 3 ≠ 1 := by rw [twist, all 3 (by decide)]; decide
      intro n odd
      simp only [signModel,if_neg h3]
      rw [twist,all n odd,rel]
      rcases chi4_sign odd with e|e <;> rw [e] <;> ring

theorem hostile_upper_density_one_iff {g : ℕ → ℤ} (G : OddSign g) :
    UpperDensityOne (HostileAt g) ↔ HostileModel g := by
  rw [hostile_pred G, upper_density_one_iff_model (twist_sign G), fits_twist]

theorem hostile_classification_of_pell_counts (share : ∀ p, 11 ≤ p → p.Prime → PellSeedShare p)
    {g : ℕ → ℤ} (G : OddSign g) :
    (¬ HasNaturalDensity (HostileAt g) 0) ↔ HostileModel g := by
  rw [hostile_pred G, classification_of_pell_counts share (twist_sign G), fits_twist]

end DyadicSign
