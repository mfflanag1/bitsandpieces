import DensitySandwich
import Mathlib.Data.Nat.Factorization.Basic

open scoped BigOperators
namespace DivisorLayer

def ExactPower (p e n : ℕ) : Prop := p^e ∣ n ∧ ¬ p^(e+1) ∣ n

theorem exactPower_factorization {p e n : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    ExactPower p e n ↔ n.factorization p = e := by
  unfold ExactPower
  rw [hp.pow_dvd_iff_le_factorization hn,hp.pow_dvd_iff_le_factorization hn]
  omega

theorem exactPower_periodic (p e : ℕ) : RPeriodic (p^(e+1)) (ExactPower p e) := by
  intro n
  have h1 : p^e ∣ p^(e+1) := pow_dvd_pow p (Nat.le_succ e)
  unfold ExactPower
  rw [Nat.dvd_mod_iff h1,Nat.dvd_mod_iff (dvd_rfl : p^(e+1) ∣ p^(e+1))]

def primePart (S : Finset ℕ) (n : ℕ) : ℕ := ∏ p ∈ S, p^n.factorization p

def otherPart (S : Finset ℕ) (n : ℕ) : ℕ := primePart (n.primeFactors \ S) n

theorem primePart_pos (S : Finset ℕ) (n : ℕ) (hS : ∀ p ∈ S, p.Prime) :
    0 < primePart S n := Finset.prod_pos fun p hp => pow_pos (hS p hp).pos _

theorem primePart_factorization (S : Finset ℕ) (n p : ℕ) (hS : ∀ p ∈ S, p.Prime) :
    (primePart S n).factorization p = if p ∈ S then n.factorization p else 0 := by
  classical
  unfold primePart
  rw [Nat.factorization_prod_apply (fun i hi => pow_ne_zero _ (hS i hi).ne_zero)]
  by_cases hp : p ∈ S
  · rw [if_pos hp,Finset.sum_eq_single_of_mem p hp]
    · exact Nat.factorization_pow_self (hS p hp)
    · intro q hq hqp
      have h0 : q.factorization p = 0 := by
        by_contra hh
        exact hqp ((hS q hq).eq_of_factorization_pos hh)
      simp [Nat.factorization_pow,Finsupp.smul_apply,h0]
  · rw [if_neg hp]
    apply Finset.sum_eq_zero
    intro q hq
    have h0 : q.factorization p = 0 := by
      by_contra hh
      exact hp (((hS q hq).eq_of_factorization_pos hh) ▸ hq)
    simp [Nat.factorization_pow,Finsupp.smul_apply,h0]

theorem other_prime (S : Finset ℕ) (n : ℕ) :
    ∀ p ∈ n.primeFactors \ S, p.Prime :=
  fun _ hp => Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1

theorem prime_part_split (S : Finset ℕ) (n : ℕ) (hS : ∀ p ∈ S, p.Prime) (hn : 0 < n) :
    primePart S n * otherPart S n = n ∧ Nat.Coprime (primePart S n) (otherPart S n) := by
  classical
  have hm := primePart_pos S n hS
  have hq := primePart_pos (n.primeFactors \ S) n (other_prime S n)
  constructor
  · apply Nat.eq_of_factorization_eq (Nat.mul_pos hm hq).ne' hn.ne'
    intro p
    rw [Nat.factorization_mul hm.ne' hq.ne', Finsupp.add_apply,
      primePart_factorization S n p hS,primePart_factorization _ n p (other_prime S n)]
    by_cases hp : p ∈ S
    · simp [hp]
    · by_cases hpn : p ∈ n.primeFactors
      · simp [hp,hpn]
      · have hz : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hpn
        simp [hp,hpn,hz]
  · by_contra! hc
    obtain ⟨p,hp,hmp,hqp⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hmp' := hp.factorization_pos_of_dvd hm.ne' hmp
    have hqp' := hp.factorization_pos_of_dvd hq.ne' hqp
    rw [primePart_factorization S n p hS] at hmp'
    change 0 < (primePart (n.primeFactors \ S) n).factorization p at hqp'
    rw [primePart_factorization _ n p (other_prime S n)] at hqp'
    by_cases hP : p ∈ S <;> simp [hP] at hmp' hqp'

/-- At positive n this is exactly the fiber for the prime part. At zero the
periodic test is expressed by divisibility and nondivisibility, not by
evaluation of Mathlib's factorization of zero. -/
def PrimeFiber (S : Finset ℕ) (a n : ℕ) : Prop :=
  0 < a ∧ (∀ p ∉ S, a.factorization p = 0) ∧
    ∀ p ∈ S, ExactPower p (a.factorization p) n

def fiberPeriod (S : Finset ℕ) (a : ℕ) : ℕ := ∏ p ∈ S, p^(a.factorization p+1)

theorem primeFiber_periodic (S : Finset ℕ) (a : ℕ) : RPeriodic (fiberPeriod S a) (PrimeFiber S a) := by
  intro n
  unfold PrimeFiber
  refine and_congr_right (fun _ => and_congr_right (fun _ => ?_))
  apply forall_congr'
  intro p
  exact imp_congr_right fun hp =>
    ((exactPower_periodic p (a.factorization p)).of_dvd
      (Finset.dvd_prod_of_mem (fun i : ℕ => i^(a.factorization i+1)) hp)) n

theorem fiberPeriod_pos (S : Finset ℕ) (a : ℕ) (hS : ∀ p ∈ S, p.Prime) : 0 < fiberPeriod S a :=
  Finset.prod_pos fun p hp => pow_pos (hS p hp).pos _

theorem primeFiber_iff_primePart (S : Finset ℕ) (a n : ℕ) (hS : ∀ p ∈ S, p.Prime) (hn : 0 < n) :
    PrimeFiber S a n ↔ primePart S n = a := by
  classical
  constructor
  · rintro ⟨ha,hOff,hE⟩
    apply Nat.eq_of_factorization_eq (primePart_pos S n hS).ne' ha.ne'
    intro p
    rw [primePart_factorization S n p hS]
    by_cases hp : p ∈ S
    · simpa [hp] using (exactPower_factorization (hS p hp) hn.ne').mp (hE p hp)
    · simp [hp,hOff p hp]
  · rintro rfl
    refine ⟨primePart_pos S n hS,fun p hp => ?_,fun p hp => ?_⟩
    · simp [primePart_factorization S n p hS,hp]
    · apply (exactPower_factorization (hS p hp) hn.ne').mpr
      simp [primePart_factorization S n p hS,hp]

def PrimeGap (T : Finset ℕ) (n : ℕ) : Prop := ∀ p ∈ T, ¬ p ∣ n

def gapPeriod (T : Finset ℕ) : ℕ := ∏ p ∈ T, p

theorem primeGap_periodic (T : Finset ℕ) : RPeriodic (gapPeriod T) (PrimeGap T) := by
  intro n
  unfold PrimeGap
  apply forall_congr'
  intro p
  exact imp_congr_right fun hp => not_congr (Nat.dvd_mod_iff (Finset.dvd_prod_of_mem _ hp))

theorem gapPeriod_pos (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) : 0 < gapPeriod T :=
  Finset.prod_pos fun p hp => (hT p hp).pos

end DivisorLayer

#print axioms DivisorLayer.prime_part_split
#print axioms DivisorLayer.primeFiber_iff_primePart
#print axioms DivisorLayer.primeFiber_periodic
#print axioms DivisorLayer.primeGap_periodic
