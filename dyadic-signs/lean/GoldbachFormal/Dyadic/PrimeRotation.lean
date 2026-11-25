import GoldbachFormal.Dyadic.PrimeClassMass
import GoldbachFormal.Dyadic.PrimeKernel
import GoldbachFormal.Dyadic.PellConstruction

open Finset Filter
open scoped Topology
namespace DyadicSign.PrimeRotation
open PellConstruction

private def residuePrimes (N : ℕ) := N.primesBelow.filter (fun p => p%4=1)
private noncomputable def classMean (N : ℕ) (f : ℕ → ℂ) : ℂ :=
  (∑ p ∈ residuePrimes N, f p) / N.primesBelow.card

private theorem class_card (N : ℕ) : (residuePrimes N).card =
    Nat.count (fun p : ℕ => p.Prime ∧ p%4=1) N := by
  simp [residuePrimes, Nat.primesBelow_eq_filter_range, Nat.count_eq_card_filter_range,
    Finset.filter_filter]

private theorem mean_mode (vin : PrimeCancellation) {θ : ℝ} (irr : Irrational θ) (j k : ℕ) :
    Tendsto (fun N => classMean N (fun p => phase (((j:ℝ)-k)*((p+1)*θ))))
      atTop (𝓝 (if j=k then (1/2 : ℂ) else 0)) := by
  by_cases he : j=k
  · subst k
    have lim := (Complex.continuous_ofReal.tendsto _).comp PrimeCounts.one_mod_four_share
    simpa [classMean, phase, class_card, Nat.primesBelow_card_eq_primeCounting', Nat.primeCounting',
      Function.comp_def] using lim
  · let β : ℝ := ((j:ℤ)-k)*θ
    have hz : (j:ℤ)-k ≠ 0 := by omega
    have hβ : Irrational β := by simpa [β, Int.cast_sub] using irr.intCast_mul hz
    have lim := (one_mod_four_cancellation vin hβ).mul_const (phase β)
    simp only [if_neg he, zero_mul] at *
    apply lim.congr
    intro N
    unfold primeMean classMean residuePrimes
    rw [Finset.sum_filter, div_mul_eq_mul_div, Finset.sum_mul]
    congr 1
    apply sum_congr rfl
    intro p _
    split_ifs <;> simp only [zero_mul, ← phase_add]
    congr 1
    dsimp [β]
    push_cast
    ring

private theorem mean_energy (vin : PrimeCancellation) {θ : ℝ} (irr : Irrational θ) (K : ℕ) :
    Tendsto (fun N => classMean N (fun p => (energy K ((p+1)*θ) : ℂ))) atTop (𝓝 (K/2:ℂ)) := by
  have lim := tendsto_finsetSum (range K) (fun j _ =>
    tendsto_finsetSum (range K) (fun k _ => mean_mode vin irr j k))
  convert lim.congr (fun N => ?_) using 1
  · simp only [Finset.sum_ite_eq, Finset.mem_range]
    rw [Finset.sum_congr rfl (fun j hj => if_pos (Finset.mem_range.mp hj))]
    simp [div_eq_mul_inv]
  simp only [classMean, energy_expansion, ← Finset.sum_div]
  congr 1
  conv_rhs => rw [Finset.sum_comm]; enter [2,j]; rw [Finset.sum_comm]

/-- Vinogradov cancellation over all primes implies a positive share of primes in
every Pell rotation arc, with the denominator counting all primes below N. -/
theorem lower_bound_of_cancellation (vin : PrimeCancellation) : PrimeRotationLowerBound := by
  classical
  intro θ δ irr hδ
  obtain ⟨d,hd,hgap⟩ := phase_gap hδ
  let B := (2/d)^2
  obtain ⟨K, hK⟩ := exists_nat_gt (4*B+1)
  have hB : 0 ≤ B := sq_nonneg _
  have hK' : 0 < (K:ℝ) := by linarith
  have lim := (Complex.continuous_re.tendsto _).comp (mean_energy vin irr K)
  have ev := lim.eventually_const_lt (show (K:ℝ)/4 < (↑K/2 : ℂ).re by simp; linarith)
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp ev
  refine ⟨((K:ℝ)/4-B)/(K:ℝ)^2, by positivity [show 0 < (K:ℝ)/4-B by linarith], N₀, ?_⟩
  intro N hN
  let S := residuePrimes N
  let A := S.filter (fun p => ArcPrime θ δ p)
  have ha : A.card = Nat.count (ArcPrime θ δ) N := by
    rw [Nat.count_eq_card_filter_range]
    congr 1
    ext p
    simp [A,S,residuePrimes,Nat.mem_primesBelow,ArcPrime,ArcIndex]
    tauto
  have hp : N.primesBelow.card = Nat.count Nat.Prime N := Nat.primesBelow_card_eq_primeCounting' _
  have low := hN₀ N hN
  change (K:ℝ)/4 < (classMean N (fun p => (energy K ((p+1)*θ) : ℂ))).re at low
  let F := fun p : ℕ => energy K ((p+1)*θ)
  have hl : (K:ℝ)/4 < (∑ p ∈ S, F p) / (N.primesBelow.card:ℝ) := by
    simpa only [classMean, ← Complex.ofReal_natCast, ← Complex.ofReal_sum,
      ← Complex.ofReal_div, Complex.ofReal_re, S, F] using low
  have hpos : (0:ℝ) < N.primesBelow.card := by
    by_contra! hn
    have hzero : (N.primesBelow.card:ℝ) = 0 := le_antisymm hn (by positivity)
    rw [hzero, div_zero] at hl
    linarith
  have ub : ∑ p ∈ S, F p ≤ ∑ p ∈ S, ((if ArcPrime θ δ p then (K:ℝ)^2 else 0) + B) := by
    apply sum_le_sum
    intro p hp'
    by_cases h : ArcPrime θ δ p
    · simpa [h] using (energy_le K (((p:ℝ)+1)*θ)).trans (le_add_of_nonneg_right hB)
    · have hh := Finset.mem_filter.mp (show p ∈ residuePrimes N from hp')
      have out : ¬ ∃ j : ℤ, |((p:ℝ)+1)*θ+j| < δ := fun ex =>
        h ⟨(Nat.mem_primesBelow.mp hh.1).2, hh.2, ex⟩
      simpa [h,F,B] using energy_le_of_gap K hd (hgap _ out)
  have hs : S.card ≤ N.primesBelow.card := card_le_card (filter_subset ..)
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at ub
  change (∑ p ∈ S, F p) ≤ (A.card:ℝ)*K^2 + (S.card:ℝ)*B at ub
  have hS : (S.card:ℝ)*B ≤ (N.primesBelow.card:ℝ)*B := mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hB
  rw [← ha, ← hp, div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hK')]
  have hh := (lt_div_iff₀ hpos).mp hl
  nlinarith

/-- Every prime at least eleven has a positive lower share of Pell seeds under
the single prime exponential-sum estimate. -/
theorem pellSeedShare_of_cancellation (vin : PrimeCancellation) {p : ℕ} (hp : p.Prime)
    (big : 11 ≤ p) : PellSeedShare p :=
  pellSeedShare_of_prime_rotation (lower_bound_of_cancellation vin) hp big

theorem classification_of_cancellation (vin : PrimeCancellation) {h : ℕ → ℤ} (H : OddSign h) :
    (¬HasNaturalDensity (fun k => 3 ≤ k ∧ Admissible k h) 0) ↔ FitsModel h :=
  PellConstruction.classification_of_prime_rotation (lower_bound_of_cancellation vin) H

end DyadicSign.PrimeRotation

