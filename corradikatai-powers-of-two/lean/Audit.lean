import CorradiKatai

/-! Axiom audit of every headline declaration in `CorradiKatai`.
Run after `lake build`:
  `lake env lean Audit.lean`
Every `#print axioms` output must list ONLY a subset of
`[propext, Classical.choice, Quot.sound]`. -/

set_option pp.fullNames true
set_option pp.unicode.fun true

-- Check statements of the headline theorems
#check @CorradiKatai.HypergraphBarrier.hypergraph_amgm_bound
#check @CorradiKatai.HypergraphBarrier.hypergraph_amgm_strict
#check @CorradiKatai.HypergraphBarrier.hypergraphCeiling_unique_max_two
#check @CorradiKatai.HypergraphBarrier.k_band_hypergraph_barrier
#check @CorradiKatai.HypergraphBarrier.iwaniec_effective_ceiling_one_ninth
#check @CorradiKatai.HypergraphBarrier.kmt13_abel_ceiling_one_ninth
#check @CorradiKatai.GridShiftAverage.grid_shift_average_exact
#check @CorradiKatai.GridShiftAverage.finite_X_W_moment_le
#check @CorradiKatai.GridShiftAverage.grid_shift_average_W_bound
#check @CorradiKatai.GridShiftAverage.real_char_imprimitive_mod_sixteen_dvd
#check @CorradiKatai.ParameterCerts.regimeIII_valid
#check @CorradiKatai.ParameterCerts.regimeIII_headline_certs
#check @CorradiKatai.ParameterCerts.regimeIIIBilin_headline_certs
#check @CorradiKatai.ParameterCerts.raw_lower_bound_all_regimes

-- Axiom audit on every headline theorem
#print axioms CorradiKatai.HypergraphBarrier.single_factor_pow_bound
#print axioms CorradiKatai.HypergraphBarrier.single_factor_pow_strict
#print axioms CorradiKatai.HypergraphBarrier.single_factor_rpow_bound
#print axioms CorradiKatai.HypergraphBarrier.single_factor_rpow_strict
#print axioms CorradiKatai.HypergraphBarrier.hypergraph_amgm_bound
#print axioms CorradiKatai.HypergraphBarrier.hypergraph_amgm_strict
#print axioms CorradiKatai.HypergraphBarrier.hypergraph_amgm_attained
#print axioms CorradiKatai.HypergraphBarrier.hypergraphCeiling_two
#print axioms CorradiKatai.HypergraphBarrier.hypergraphCeiling_three
#print axioms CorradiKatai.HypergraphBarrier.hypergraphCeiling_four
#print axioms CorradiKatai.HypergraphBarrier.hypergraphCeiling_strict_step
#print axioms CorradiKatai.HypergraphBarrier.hypergraphCeiling_le_quarter
#print axioms CorradiKatai.HypergraphBarrier.hypergraphCeiling_unique_max_two
#print axioms CorradiKatai.HypergraphBarrier.two_band_one_ninth_barrier
#print axioms CorradiKatai.HypergraphBarrier.two_band_cstar_two_ninths
#print axioms CorradiKatai.HypergraphBarrier.k_band_hypergraph_barrier
#print axioms CorradiKatai.HypergraphBarrier.iwaniec_effective_ceiling_one_ninth
#print axioms CorradiKatai.HypergraphBarrier.iwaniec_effective_ceiling_attained
#print axioms CorradiKatai.HypergraphBarrier.kmt13_abel_ceiling_one_ninth
#print axioms CorradiKatai.HypergraphBarrier.kmt13_abel_ceiling_attained
#print axioms CorradiKatai.HypergraphBarrier.ceiling_boost_over_one_fortyfirst
#print axioms CorradiKatai.GridShiftAverage.card_boundary_shifts
#print axioms CorradiKatai.GridShiftAverage.grid_shift_average_exact
#print axioms CorradiKatai.GridShiftAverage.finite_X_W_moment_le
#print axioms CorradiKatai.GridShiftAverage.grid_shift_average_W_bound
#print axioms CorradiKatai.GridShiftAverage.binomial_double_choose_eq
#print axioms CorradiKatai.GridShiftAverage.binomial_double_choose_le
#print axioms CorradiKatai.GridShiftAverage.five_pow_two_pow_mod
#print axioms CorradiKatai.GridShiftAverage.one_add_two_pow_is_square_mod
#print axioms CorradiKatai.GridShiftAverage.real_char_imprimitive_mod_sixteen_dvd
#print axioms CorradiKatai.ParameterCerts.regimeI_valid
#print axioms CorradiKatai.ParameterCerts.regimeII_valid
#print axioms CorradiKatai.ParameterCerts.regimeIII_valid
#print axioms CorradiKatai.ParameterCerts.regimeIIIBilin_valid
#print axioms CorradiKatai.ParameterCerts.regimeIII_headline_certs
#print axioms CorradiKatai.ParameterCerts.regimeIIIBilin_headline_certs
#print axioms CorradiKatai.ParameterCerts.regimeI_II_thresholds
#print axioms CorradiKatai.ParameterCerts.raw_lower_bound_all_regimes
