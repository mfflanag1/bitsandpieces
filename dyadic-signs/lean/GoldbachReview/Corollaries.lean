import GoldbachFormal.Dyadic.PrimeClassification

/-!
# Unconditional qualitative corollaries (review module, 2026-11-25)

One-line consequences of `PrimeRotation.pellSeedShare`. They are the qualitative
forms of the manuscript's Theorem 1.1, Theorem 1.2 and the hostile half of
Corollary 1.3. None of them carries a rate.
-/

namespace DyadicSign.Review
open PrimeRotation

/-- For every prime `p ≥ 11` the reciprocals of the prime seeds diverge. -/
theorem richSeeds {p : ℕ} (hp : p.Prime) (big : 11 ≤ p) : RichSeeds p :=
  richSeeds_of_positive_share (positive_share_of_pell (pellSeedShare hp big))

/-- Qualitative Theorem 1.1: for a prime `p ≥ 11`, the exponents `k ≥ 3` at which
some admissible sign has `h p ≠ h (p - 8)` have natural density zero. -/
theorem badRelation_density_zero {p : ℕ} (hp : p.Prime) (big : 11 ≤ p) :
    HasNaturalDensity (BadRelation p) 0 :=
  relation_density_zero (richSeeds hp big)

/-- Qualitative Theorem 1.2: for every cutoff `P`, the exponents `k ≥ 3` at which
some admissible sign disagrees with its model at some odd `n ≤ P` have natural
density zero. The exceptional set does not depend on the sign. -/
theorem badCutoff_density_zero (P : ℕ) : HasNaturalDensity (BadCutoff P) 0 :=
  cutoff_density_zero (fun _ _ big hp => richSeeds hp big)

/-- The hostile half of Corollary 1.3, with no analytic hypothesis: a
multiplicative sign `g` on the odd naturals has `g v * g (2 ^ k - v) = -1` for all
odd `v < 2 ^ k` on a set of `k ≥ 3` that fails to have density zero exactly when
`g` is `χ₋₄` or `χ₋₈` on the odd naturals. -/
theorem hostile_classification {g : ℕ → ℤ} (G : OddSign g) :
    (¬ HasNaturalDensity (HostileAt g) 0) ↔ HostileModel g :=
  hostile_classification_of_pell_counts (fun _ big hp => pellSeedShare hp big) G

end DyadicSign.Review
