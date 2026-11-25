import GoldbachFormal
import GoldbachReview

/-! Statement and axiom audit for the dyadic sign classification: the prime
cancellation theorem, the qualitative classification, the finite forcing
certificate (`GoldbachFormal`), and the review corollaries and rate
(`GoldbachReview`). Every `#print axioms` line must report a subset of
`[propext, Classical.choice, Quot.sound]`. -/

open DyadicSign DyadicSign.PrimeRotation DyadicSign.PellConstruction

-- The target proposition, unchanged from `Dyadic/PrimeFourier.lean`.
#print DyadicSign.PrimeRotation.PrimeCancellation

-- The three headline results with their full types.
#check (DyadicSign.PrimeRotation.primeCancellation : PrimeCancellation)
#check @DyadicSign.PrimeRotation.pellSeedShare
#check @DyadicSign.PrimeRotation.classification

-- Unconditional results.
#print axioms DyadicSign.PrimeRotation.primeCancellation
#print axioms DyadicSign.PrimeRotation.selbergCancellation
#print axioms DyadicSign.PrimeRotation.uniform_selberg_bound
#print axioms DyadicSign.PrimeRotation.primeRotationLowerBound
#print axioms DyadicSign.PrimeRotation.pellSeedShare
#print axioms DyadicSign.PrimeRotation.classification

-- Supporting analytic results.
#print axioms DyadicSign.PrimeRotation.primeMean_tendsto_zero_of_mangoldtSum
#print axioms DyadicSign.PrimeRotation.primeMean_tendsto_zero_of_selbergSum
#print axioms DyadicSign.PrimeRotation.primeCancellation_of_weighted
#print axioms DyadicSign.PrimeRotation.primeCancellation_of_selberg
#print axioms DyadicSign.PrimeRotation.exists_dist_rat_of_den_lt
#print axioms DyadicSign.PrimeRotation.selbergCancellation_of_uniform
#print axioms DyadicSign.PrimeRotation.selberg_identity
#print axioms DyadicSign.PrimeRotation.sum_Ioc_mul_twist
#print axioms DyadicSign.PrimeRotation.selbergSum_eq
#print axioms DyadicSign.PrimeRotation.four_mul_abs_sub_round_le
#print axioms DyadicSign.PrimeRotation.norm_sum_log_sq_phase_le
#print axioms DyadicSign.PrimeRotation.sum_vonMangoldt_div_le
#print axioms DyadicSign.PrimeRotation.sum_lambdaTwo_le
#print axioms DyadicSign.PrimeRotation.moebiusCoprime_mul_zeta_apply
#print axioms DyadicSign.PrimeRotation.sum_inv_primeFactors_subset_le
#print axioms DyadicSign.PrimeRotation.norm_typeISum_le
#print axioms DyadicSign.PrimeRotation.sum_sieveLam_mul_div_lcm
#print axioms DyadicSign.PrimeRotation.selberg_sieve
#print axioms DyadicSign.PrimeRotation.card_primes_modEq_le
#print axioms DyadicSign.PrimeRotation.log_le_sieveG
#print axioms DyadicSign.PrimeRotation.sum_vonMangoldt_modEq_le
#print axioms DyadicSign.PrimeRotation.bt_regime
#print axioms DyadicSign.PrimeRotation.sum_vonMangoldt_modEq_le_trivial
#print axioms DyadicSign.PrimeRotation.sum_phase_rat
#print axioms DyadicSign.PrimeRotation.sum_norm_sq_dft
#print axioms DyadicSign.PrimeRotation.norm_sq_bilinear_le
#print axioms DyadicSign.PrimeRotation.norm_block_le
#print axioms DyadicSign.PrimeRotation.blockCount_le
#print axioms DyadicSign.PrimeRotation.norm_block_small_le
#print axioms DyadicSign.PrimeRotation.norm_block_large_le
#print axioms DyadicSign.PrimeRotation.norm_typeIISum_le_of_blocks
#print axioms DyadicSign.PrimeRotation.typeI_final
#print axioms DyadicSign.PrimeRotation.typeII_final

-- Conditional theorems of the previous milestone, now discharged.
#print axioms DyadicSign.PrimeRotation.lower_bound_of_cancellation
#print axioms DyadicSign.PrimeRotation.pellSeedShare_of_cancellation
#print axioms DyadicSign.PrimeRotation.classification_of_cancellation
#print axioms DyadicSign.PrimeCounts.one_mod_four_share

-- Finite forcing (Theorem 1.6), seed examples and the base lemmas.
#print axioms DyadicSign.forced_range
#print axioms DyadicSign.forced_of_dvd
#print axioms DyadicSign.agrees_with_model_range
#print axioms DyadicSign.agrees_with_model_of_dvd
#print axioms DyadicSign.Cert.sound
#print axioms DyadicSign.Certs.allCerts_ok
#print axioms DyadicSign.cover_check
#print axioms DyadicSign.reflEven_of_dvd
#print axioms DyadicSign.admissible_of_dvd
#print axioms DyadicSign.transport_row
#print axioms DyadicSign.uniform_core
#print axioms DyadicSign.admissible_one
#print axioms DyadicSign.admissible_chi8
#print axioms DyadicSign.chi4_reflOdd
#print axioms DyadicSign.chi8'_reflOdd
#print axioms DyadicSign.reflOdd_iff_reflEven_mul_chi4
#print axioms DyadicSign.Cert.sound_for
#print axioms DyadicSign.forced_dvd_two
#print axioms DyadicSign.forced_dvd_three
#print axioms DyadicSign.forced_dvd_four
#print axioms DyadicSign.forced_dvd_five
#print axioms DyadicSign.two_row_rows
#print axioms DyadicSign.two_row
#print axioms DyadicSign.seed13_transport
#print axioms DyadicSign.seed11_transport
#print axioms DyadicSign.classification_of_relations
#print axioms DyadicSign.seed13_k63
#print axioms DyadicSign.seed11_k979
#print axioms DyadicSign.qualifying_density
#print axioms DyadicSign.forcing_and_density
#print axioms DyadicSign.density_decimal
#check @DyadicSign.forced_range
#check @DyadicSign.forcing_and_density

-- Review library: qualitative Theorems 1.2 and 1.3 and both halves of Corollary 1.4
-- (manuscript numbering), Lemma 5.2 for a = 1, and the logarithmic rate for Theorem 1.2.
set_option pp.fullNames true
open DyadicSign
#print DyadicSign.PellConstruction.PrimeIntervalDistribution
#check @DyadicSign.Review.primeIntervalDistribution
#check @DyadicSign.Review.richSeeds
#print DyadicSign.RichSeeds
#check @DyadicSign.Review.badRelation_density_zero
#check @DyadicSign.Review.badCutoff_density_zero
#print DyadicSign.BadCutoff
#check @DyadicSign.Review.hostile_classification
#check @DyadicSign.Review.not_density_zero_iff_limsup_pos
#check @DyadicSign.Review.fitsModel_iff
#check @DyadicSign.Review.classification_unfolded
#check @DyadicSign.Review.recip_lower
#print axioms DyadicSign.Review.primeIntervalDistribution
#print axioms DyadicSign.Review.richSeeds
#print axioms DyadicSign.Review.badRelation_density_zero
#print axioms DyadicSign.Review.badCutoff_density_zero
#print axioms DyadicSign.Review.hostile_classification
#print axioms DyadicSign.Review.not_density_zero_iff_limsup_pos
#print axioms DyadicSign.Review.fitsModel_iff
#print axioms DyadicSign.Review.classification_unfolded
#print axioms DyadicSign.Review.recip_lower
#print axioms DyadicSign.Review.sum_prime_inv_le
#check @DyadicSign.Review.free_count_le
#check @DyadicSign.Review.badRelation_rate
#print DyadicSign.BadRelation
#print axioms DyadicSign.Review.free_count_le
#print axioms DyadicSign.Review.badRelation_rate
