import GoldbachFormal.Dyadic.CertSound
import GoldbachFormal.Dyadic.Models
import GoldbachFormal.Dyadic.Certs.All
import GoldbachFormal.Dyadic.Certs.Small

/-!
# Main results: the primes `p ≤ 83` are forced (phase4_rank Checked Theorem C5)

* `forced_of_dvd`: for every `k ≥ 3` such that `k - 2` has a divisor `d` with `6 ≤ d ≤ 2048`, every
  `h` admissible at `2 ^ k` satisfies `h p = h 3 ^ b(p)` for every odd prime `p ≤ 83`.
* `forced_range`: the case `8 ≤ k ≤ 2050` (take `d = k - 2`).
* `agrees_with_model_range`: equivalently `h` agrees with `1` or with `χ₈` on all odd primes
  `≤ 83`.

The explicit certificates cover the 312 exponents `k0 ∈ allKs` (`k0 - 2` prime in `[7, 2047]`, or
`k0 - 2 ∈ {6, 8, 9, 10, 15, 25}`); every other `k` is reached by the transport theorem
`admissible_of_dvd`.
-/

namespace DyadicSign

open Certs

/-- Every `d ∈ [6, 2048]` is divisible by `k0 - 2` for some explicit certificate exponent `k0`. -/
theorem cover_check :
    (List.range' 6 2043).all (fun d => allCerts.any (fun c => d % (c.k - 2) == 0)) = true := by
  decide +kernel

theorem exists_cert {d : ℕ} (hd6 : 6 ≤ d) (hd : d ≤ 2048) :
    ∃ c ∈ allCerts, c.ok = true ∧ (c.k - 2) ∣ d := by
  have h1 := cover_check
  simp only [List.all_eq_true, List.mem_range'_1, List.any_eq_true, beq_iff_eq] at h1
  obtain ⟨c, hc, hmod⟩ := h1 d ⟨hd6, by omega⟩
  have hok := allCerts_ok
  simp only [List.all_eq_true] at hok
  exact ⟨c, hc, hok c hc, Nat.dvd_of_mod_eq_zero hmod⟩

theorem odd_prime_le_83 {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hp83 : p ≤ 83) :
    p = 3 ∨ p ∈ targets := by
  interval_cases p <;> simp_all [targets] <;> norm_num at hp

/-- **Main theorem (infinite family).** If `k ≥ 3` and `k - 2` has a divisor `d` with
`6 ≤ d ≤ 2048`, then every `h` admissible at `2 ^ k` satisfies `h p = h 3 ^ b(p)` for every odd
prime `p ≤ 83`. -/
theorem forced_of_dvd {k d : ℕ} (hk : 3 ≤ k) (hd6 : 6 ≤ d) (hd : d ≤ 2048) (hdk : d ∣ k - 2)
    {h : ℕ → ℤ} (H : Admissible k h) {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hp83 : p ≤ 83) :
    h p = h 3 ^ bexp p := by
  obtain ⟨c, -, hok, hcd⟩ := exists_cert hd6 hd
  have hk0 : 3 ≤ c.k := Cert.k_ge_three_of_okFor hok
  have Hc : Admissible c.k h := admissible_of_dvd hk0 hk (hcd.trans hdk) H
  rcases odd_prime_le_83 hp hp3 hp83 with rfl | hmem
  · simp [bexp]
  · exact Cert.sound hok Hc p hmem

/-- **Main theorem (finite range, Checked Theorem C5).** For every `8 ≤ k ≤ 2050`, every `h`
admissible at `2 ^ k` satisfies `h p = h 3 ^ b(p)` for every odd prime `p ≤ 83`. -/
theorem forced_range {k : ℕ} (hk8 : 8 ≤ k) (hk : k ≤ 2050) {h : ℕ → ℤ} (H : Admissible k h)
    {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hp83 : p ≤ 83) : h p = h 3 ^ bexp p :=
  forced_of_dvd (by omega) (d := k - 2) (by omega) (by omega) dvd_rfl H hp hp3 hp83

theorem pow_bexp_eq_chi8 {p : ℕ} (hp : Odd p) : (-1 : ℤ) ^ bexp p = chi8 p := by
  have := Nat.odd_iff.mp hp
  rw [chi8_eq, bexp]
  split_ifs <;> omega

/-- Model form: `h` agrees with `1` or with `χ₈` on every odd prime `p ≤ 83`. -/
theorem agrees_with_model_of_dvd {k d : ℕ} (hk : 3 ≤ k) (hd6 : 6 ≤ d) (hd : d ≤ 2048)
    (hdk : d ∣ k - 2) {h : ℕ → ℤ} (H : Admissible k h) :
    (∀ p, p.Prime → 3 ≤ p → p ≤ 83 → h p = 1) ∨
      (∀ p, p.Prime → 3 ≤ p → p ≤ 83 → h p = chi8 p) := by
  rcases H.sign 3 (by decide) with h3 | h3
  · left; intro p hp hp3 hp83
    rw [forced_of_dvd hk hd6 hd hdk H hp hp3 hp83, h3, one_pow]
  · right; intro p hp hp3 hp83
    rw [forced_of_dvd hk hd6 hd hdk H hp hp3 hp83, h3]
    exact pow_bexp_eq_chi8 (hp.odd_of_ne_two (by omega))

theorem agrees_with_model_range {k : ℕ} (hk8 : 8 ≤ k) (hk : k ≤ 2050) {h : ℕ → ℤ}
    (H : Admissible k h) :
    (∀ p, p.Prime → 3 ≤ p → p ≤ 83 → h p = 1) ∨
      (∀ p, p.Prime → 3 ≤ p → p ≤ 83 → h p = chi8 p) :=
  agrees_with_model_of_dvd (by omega) (d := k - 2) (by omega) (by omega) dvd_rfl H

end DyadicSign

/-! ## Small-divisor families (`k - 2` divisible by 2, 3, 4 or 5)

These use certificates at `k0 = 4, 5, 6, 7` built from all reflection rows there, and transport.
They certify only the primes listed in `targets4` … `targets7`. -/

namespace DyadicSign

open Certs

theorem forced_of_small_cert {ts : List ℕ} {c : Cert} (hc : c.okFor ts = true) {k : ℕ}
    (hk : 3 ≤ k) (hdk : (c.k - 2) ∣ (k - 2)) {h : ℕ → ℤ} (H : Admissible k h) :
    ∀ p ∈ ts, h p = h 3 ^ bexp p :=
  Cert.sound_for hc (admissible_of_dvd (Cert.k_ge_three_of_okFor hc) hk hdk H)

/-- Every even `k ≥ 4`: `p ∈ {5, 7, 11, 13}` is forced. -/
theorem forced_dvd_two {k : ℕ} (hk : 4 ≤ k) (hdk : 2 ∣ k - 2) {h : ℕ → ℤ} (H : Admissible k h) :
    ∀ p ∈ targets4, h p = h 3 ^ bexp p :=
  forced_of_small_cert small4_ok (by omega) hdk H

/-- `3 ∣ k - 2`, `k ≥ 5`: `p ∈ {5, 7, 11, 17, 23, 29, 31}` is forced. -/
theorem forced_dvd_three {k : ℕ} (hk : 5 ≤ k) (hdk : 3 ∣ k - 2) {h : ℕ → ℤ} (H : Admissible k h) :
    ∀ p ∈ targets5, h p = h 3 ^ bexp p :=
  forced_of_small_cert small5_ok (by omega) hdk H

/-- `4 ∣ k - 2`, `k ≥ 6`: `p ∈ {5, …, 19, 29, 31, 37, 43, 47, 53, 59, 61}` is forced. -/
theorem forced_dvd_four {k : ℕ} (hk : 6 ≤ k) (hdk : 4 ∣ k - 2) {h : ℕ → ℤ} (H : Admissible k h) :
    ∀ p ∈ targets6, h p = h 3 ^ bexp p :=
  forced_of_small_cert small6_ok (by omega) hdk H

/-- `5 ∣ k - 2`, `k ≥ 7`: every odd prime `p ≤ 83` except `61, 67` is forced. -/
theorem forced_dvd_five {k : ℕ} (hk : 7 ≤ k) (hdk : 5 ∣ k - 2) {h : ℕ → ℤ} (H : Admissible k h) :
    ∀ p ∈ targets7, h p = h 3 ^ bexp p :=
  forced_of_small_cert small7_ok (by omega) hdk H

end DyadicSign
