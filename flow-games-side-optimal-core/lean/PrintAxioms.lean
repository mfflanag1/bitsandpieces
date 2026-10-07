-- Axiom audit. Put FlowSideOptimal.lean in a Lake library (here: ResultsWave5) and run
-- `lake env lean PrintAxioms.lean`. Output recorded in ../outputs/lean_axioms.txt.
import ResultsWave5.FlowSideOptimal
open FlowSideOptimal
#print axioms v_isGreatest_flowValue
#print axioms v_univ
#print axioms U_mem
#print axioms V_mem
#print axioms Y_mem
#print axioms cert_bound
#print axioms ideal
#print axioms sum_source_ideals
#print axioms sources_le
#print axioms max_sources
#print axioms AB_le
#print axioms max_AB
#print axioms no_source_optimal
#print axioms protected_zero
#print axioms sink_le
