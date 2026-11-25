import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.Primorial
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace DyadicSign

/-- Trial division is needed only for the first 45 inputs. Above 45, a gcd
with 45! suffices through 2048 because 46² > 2048. -/
private def primeFlag (n : ℕ) : Bool :=
  if n ≤ 45 then decide n.Prime else decide (n.gcd (Nat.factorial 45) = 1)

private theorem primeFlag_spec {n : ℕ} (hn : n ≤ 2048) : primeFlag n = true ↔ n.Prime := by
  by_cases h : n ≤ 45
  · simp [primeFlag, h]
  simp only [primeFlag, h, if_false, decide_eq_true_eq]
  change n.Coprime (Nat.factorial 45) ↔ n.Prime
  constructor
  · intro hc
    refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
    intro d hd hs hdvd
    have hbound : d ≤ 45 := by
      have hsq := Nat.le_sqrt.mp hs
      by_contra! h'
      have := Nat.mul_le_mul (show 46 ≤ d by omega) (show 46 ≤ d by omega)
      omega
    have hdf := Nat.dvd_factorial (show 0 < d by omega) hbound
    have := Nat.eq_one_of_dvd_coprimes hc hdvd hdf
    omega
  · exact fun hp => hp.coprime_factorial_of_lt (by omega)

/-- Accumulate the numerator and denominator as unreduced naturals. A single
tail-recursive pass avoids re-evaluating either projection at each prime. -/
private def productPair : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, a, b => (a, b)
  | n+1, a, b => if primeFlag (n+1) then productPair n (n*a) ((n+1)*b)
                  else productPair n a b

private theorem productPair_spec (n : ℕ) (hn : n ≤ 2048) (a b : ℕ) (hb : 0 < b) :
    0 < (productPair n a b).2 ∧
    ((productPair n a b).1 : ℝ) / (productPair n a b).2 =
      ((a : ℝ)/b) * ∏ p ∈ Nat.primesLE n, (1 - (p : ℝ)⁻¹) := by
  induction n generalizing a b with
  | zero => simpa [productPair, Nat.primesLE_zero] using hb
  | succ n ih =>
    have hn' : n ≤ 2048 := by omega
    rw [Nat.primesLE_succ]
    by_cases hp : (n+1).Prime
    · have hf := (primeFlag_spec hn).2 hp
      simp only [productPair, hf, if_true, hp, Finset.prod_insert (Nat.notMem_primesLE n)]
      obtain ⟨hpos, he⟩ := ih hn' (n*a) ((n+1)*b) (Nat.mul_pos (by omega) hb)
      refine ⟨hpos, ?_⟩
      rw [he]
      push_cast
      have hb' : (0 : ℝ) < b := by exact_mod_cast hb
      have hn'' : (0 : ℝ) < n+1 := by positivity
      field_simp
      ring
    · have hf : primeFlag (n+1) = false := Bool.eq_false_iff.mpr (fun he => hp ((primeFlag_spec hn).1 he))
      simpa only [productPair, hf, Bool.false_eq_true, hp, if_false] using ih hn' a b hb

set_option maxRecDepth 8192 in
/-- Exact eight-place decimal enclosure for the qualifying density. -/
theorem density_decimal :
    let D := 1 - (137 / 60 : ℝ) * ∏ p ∈ Nat.primesLE 2048, (1 - (p : ℝ)⁻¹)
    83228196 / 100000000 < D ∧ D < 83228197 / 100000000 := by
  let a := (productPair 2048 1 1).1
  let b := (productPair 2048 1 1).2
  have cert : 83228196 * (60 * b) + 100000000 * (137 * a) < 100000000 * (60 * b) ∧
      100000000 * (60 * b) < 83228197 * (60 * b) + 100000000 * (137 * a) := by
    decide +kernel
  obtain ⟨hl, hu⟩ := cert
  have h₁ : (83228196 : ℝ) * (60 * b) + 100000000 * (137 * a) < 100000000 * (60 * b) := by exact_mod_cast hl
  have h₂ : (100000000 : ℝ) * (60 * b) < 83228197 * (60 * b) + 100000000 * (137 * a) := by exact_mod_cast hu
  obtain ⟨hbNat, hprod⟩ := productPair_spec 2048 (by decide) 1 1 (by decide)
  have hb : 0 < (b : ℝ) := by exact_mod_cast hbNat
  have he : (a : ℝ)/b = ∏ p ∈ Nat.primesLE 2048, (1 - (p : ℝ)⁻¹) := by
    simpa only [Nat.cast_one, div_one, one_mul] using hprod
  dsimp only
  rw [← he]
  constructor <;> field_simp <;> linarith

end DyadicSign
