import Mathlib.NumberTheory.Primorial
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

namespace DyadicSign

/-- Outside the divisor window, every positive integer is a small multiplier
times an integer coprime to all primes up to 2048. -/
theorem noDivisor_iff {n : ℕ} (hn : 0 < n) :
    (¬ ∃ d : ℕ, 6 ≤ d ∧ d ≤ 2048 ∧ d ∣ n) ↔
      ∃ c ∈ Finset.Icc 1 5, ∃ m : ℕ, n = c * m ∧ Nat.Coprime m (primorial 2048) := by
  constructor
  · intro h
    let small := (Finset.Icc 1 5).filter (· ∣ n)
    have nonempty : small.Nonempty := ⟨1, by simp [small]⟩
    let c := small.max' nonempty
    have hc : c ∈ small := Finset.max'_mem _ _
    obtain ⟨hcI, hcn⟩ := Finset.mem_filter.mp hc
    obtain ⟨m, hcm⟩ := hcn
    refine ⟨c, hcI, m, hcm, ?_⟩
    by_contra hcop
    obtain ⟨p, hp, hpm, hpP⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcop
    have hp2048 := hp.dvd_primorial_iff.mp hpP
    have hpn : p ∣ n := hcm ▸ dvd_mul_of_dvd_right hpm c
    by_cases hp6 : 6 ≤ p
    · exact h ⟨p, hp6, hp2048, hpn⟩
    have hcp : c * p ∣ n := hcm ▸ Nat.mul_dvd_mul_left c hpm
    obtain ⟨hc1, hc5⟩ := Finset.mem_Icc.mp hcI
    have hcp25 : c * p ≤ 25 := Nat.mul_le_mul hc5 (by omega : p ≤ 5)
    by_cases hh : 6 ≤ c * p
    · exact h ⟨c * p, hh, by omega, hcp⟩
    have hlt : c < c * p := by nlinarith [hp.two_le, Nat.mul_le_mul_left c hp.two_le]
    have hmem : c * p ∈ small := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hcp⟩
    exact (Nat.not_le_of_lt hlt) (Finset.le_max' _ _ hmem)
  · rintro ⟨c, hc, m, rfl, hcop⟩ ⟨d, hd6, hd2048, hd⟩
    have hdm : d.Coprime m := by
      by_contra h'
      obtain ⟨p, hp, hpd, hpm⟩ := Nat.Prime.not_coprime_iff_dvd.mp h'
      have hpbound := (Nat.le_of_dvd (by omega : 0 < d) hpd).trans hd2048
      exact (Nat.Prime.not_coprime_iff_dvd.mpr
        ⟨p, hp, hpm, hp.dvd_primorial_iff.mpr hpbound⟩) hcop
    have hdc : d ∣ c := hdm.dvd_of_dvd_mul_right hd
    obtain ⟨hc1, hc5⟩ := Finset.mem_Icc.mp hc
    have := Nat.le_of_dvd hc1 hdc
    omega

/-- The five small multipliers give disjoint classes of positive integers. -/
theorem small_factor_unique {c d m r : ℕ} (hc : c ∈ Finset.Icc 1 5)
    (hd : d ∈ Finset.Icc 1 5) (hm : Nat.Coprime m (primorial 2048))
    (hr : Nat.Coprime r (primorial 2048)) (he : c * m = d * r) : c = d := by
  have cop : ∀ {a b : ℕ}, a ∈ Finset.Icc 1 5 → b.Coprime (primorial 2048) → a.Coprime b := by
    intro a b ha hb
    obtain ⟨ha1, ha5⟩ := Finset.mem_Icc.mp ha
    by_contra h
    obtain ⟨p, hp, hpa, hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have bound := Nat.le_of_dvd ha1 hpa
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p, hp, hpb, hp.dvd_primorial_iff.mpr (by omega)⟩) hb
  apply Nat.dvd_antisymm
  · exact (cop hc hr).dvd_of_dvd_mul_right (he ▸ dvd_mul_right c m)
  · exact (cop hd hm).dvd_of_dvd_mul_right (he.symm ▸ dvd_mul_right d r)

end DyadicSign
