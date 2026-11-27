import CoalitionSize

/-! Axiom audit: run `lake env lean Audit.lean` after `lake build`.
Expected for every line: `[propext, Classical.choice, Quot.sound]` (or a subset). -/

#print axioms FanoK3.kappa_ge
#print axioms Coalition.CertS2.kappa_ge
#print axioms Coalition.Main.symmetrisation
#print axioms Coalition.Main.fanoK3_admissible
#print axioms Coalition.Main.kappa_ge_eleven_tenths
#print axioms Coalition.Main.kappa_ge_eleven_tenths_wp
#print axioms Coalition.Main.kappa_ge_thirteen_ninths
#print axioms Coalition.Main.kappa_ge_thirteen_ninths_wp
#print axioms Coalition.Main.fano_beats_ladder
#print axioms Coalition.Main.ladder_bound
#print axioms Coalition.Main.ladder_bound_B
#print axioms Coalition.Main.B_is_ladder_max
#print axioms Coalition.Main.B_values
#print axioms Coalition.Main.Q_facts
#print axioms Coalition.Main.B_ge_sqrt
#print axioms Coalition.Main.B_asymptotic
#print axioms Coalition.Sanity.hypotheses_satisfiable
#print axioms Coalition.Sanity.wp_hypotheses_satisfiable
#print axioms Coalition.Sanity.ladder_hyps_satisfiable
#print axioms Coalition.Sanity.fano_vs_ladder
