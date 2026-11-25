import GoldbachFormal.Dyadic.PrimeRotation
import GoldbachFormal.Dyadic.Cancellation.Main

/-!
# The unconditional dyadic classification

`PrimeRotation.primeCancellation` discharges the analytic hypothesis of the prime
rotation argument. Every prime at least eleven has a positive lower share of Pell
seeds, and the admissible exponents of a multiplicative sign fail to have natural
density zero exactly when the sign fits one of the two models.
-/

namespace DyadicSign.PrimeRotation
open PellConstruction

/-- A positive share of all primes lies in every Pell rotation arc. -/
theorem primeRotationLowerBound : PrimeRotationLowerBound :=
  lower_bound_of_cancellation primeCancellation

/-- Every prime at least eleven has a positive lower share of Pell seeds. -/
theorem pellSeedShare {p : ℕ} (hp : p.Prime) (big : 11 ≤ p) : PellSeedShare p :=
  pellSeedShare_of_cancellation primeCancellation hp big

/-- The qualitative dyadic sign classification, with no analytic hypothesis. -/
theorem classification {h : ℕ → ℤ} (H : OddSign h) :
    (¬HasNaturalDensity (fun k => 3 ≤ k ∧ Admissible k h) 0) ↔ FitsModel h :=
  classification_of_cancellation primeCancellation H

end DyadicSign.PrimeRotation
