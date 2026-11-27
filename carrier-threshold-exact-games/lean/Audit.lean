import CarrierThreshold

/-! Axiom audit: every main theorem should depend only on
`propext`, `Classical.choice` and `Quot.sound`. Run with `lake env lean Audit.lean`. -/

-- Theorems 1 and 2 and the threshold (CarrierSkel/Main.lean)
#print axioms CarrierSkel.carrier_ineq_le_six
#print axioms CarrierSkel.carrier_ineq_le_six'
#print axioms CarrierSkel.carrier_ineq_pair
#print axioms CarrierSkel.carrier_ineq_codim_one
#print axioms CarrierSkel.carrier_fails_ge_seven
#print axioms CarrierSkel.carrier_not_ci_ge_seven
#print axioms CarrierSkel.carrier_threshold

-- Seven-player counterexample and Lmin stage bounds (Carrier.lean)
#print axioms Carrier.exact
#print axioms Carrier.balanced_identity
#print axioms Carrier.gamma_zero
#print axioms Carrier.eta_zero
#print axioms Carrier.counterexample_zero
#print axioms Carrier.φ_mem_core
#print axioms Carrier.gamma_phi
#print axioms Carrier.eta_phi
#print axioms Carrier.counterexample_phi
#print axioms Carrier.stage1
#print axioms Carrier.stage2
#print axioms Carrier.stage3
#print axioms Carrier.φ_gains

-- Sanity checks (CarrierSkel/Sanity.lean)
#print axioms CarrierSkel.sanity_not_ci_seven
#print axioms CarrierSkel.sanity_ci_trivial
