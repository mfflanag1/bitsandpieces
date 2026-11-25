import GoldbachObstruction

/-! Axiom audit of every headline declaration.  Run after `lake build`:
`lake env lean Audit.lean`.  Each `#print axioms` must list only
`propext`, `Classical.choice`, `Quot.sound`. -/

set_option pp.fullNames true
set_option pp.unicode.fun true

-- Statements of the new results (prime-sum comparison, cor:titch, sharp two-centre constants)
#check @GoldbachObstruction.EditCost.prime_sum_comparison_sharp
#check @GoldbachObstruction.EditCost.prime_sum_comparison_literal
#check @GoldbachObstruction.EditCost.titchmarsh_corollary
#check @GoldbachObstruction.EightRow.graph_quant8388608
#check @GoldbachObstruction.EightRow.graph_quant16777216

#print axioms GoldbachObstruction.DyadicRange.range_iff_pow_two
#print axioms GoldbachObstruction.DyadicRange.range_iff
#print axioms GoldbachObstruction.DyadicRange.upper_sub_lower
#print axioms GoldbachObstruction.DyadicRange.pairCount_eq_card_powersetCard
#print axioms GoldbachObstruction.DyadicRange.pairCount_eq_sum
#print axioms GoldbachObstruction.EightRow.dual_identity
#print axioms GoldbachObstruction.EightRow.rpow_lt_D
#print axioms GoldbachObstruction.EightRow.rigidity_142590
#print axioms GoldbachObstruction.EightRow.sharp_142590
#print axioms GoldbachObstruction.EightRow.nine_142590
#print axioms GoldbachObstruction.EightRow.nine_sharp_142590
#print axioms GoldbachObstruction.EightRow.rows_actual_142590
#print axioms GoldbachObstruction.EightRow.classes_142590
#print axioms GoldbachObstruction.EightRow.rigidity_143010
#print axioms GoldbachObstruction.EightRow.sharp_143010
#print axioms GoldbachObstruction.EightRow.nine_143010
#print axioms GoldbachObstruction.EightRow.nine_sharp_143010
#print axioms GoldbachObstruction.EightRow.rows_actual_143010
#print axioms GoldbachObstruction.EightRow.classes_143010
#print axioms GoldbachObstruction.EightRow.rigidity_148470
#print axioms GoldbachObstruction.EightRow.sharp_148470
#print axioms GoldbachObstruction.EightRow.nine_148470
#print axioms GoldbachObstruction.EightRow.nine_sharp_148470
#print axioms GoldbachObstruction.EightRow.rows_actual_148470
#print axioms GoldbachObstruction.EightRow.classes_148470
#print axioms GoldbachObstruction.Wheel.bb_sub_rr
#print axioms GoldbachObstruction.Wheel.F_add_210
#print axioms GoldbachObstruction.Wheel.F_ge_15
#print axioms GoldbachObstruction.Wheel.F_530
#print axioms GoldbachObstruction.Wheel.primePairs_add_seven_le
#print axioms GoldbachObstruction.Wheel.wheel_model
#print axioms GoldbachObstruction.EditCost.sum_two_pow_omega_le
#print axioms GoldbachObstruction.EditCost.sum_omega_tail_le
#print axioms GoldbachObstruction.EditCost.card_dvd_le_omega
#print axioms GoldbachObstruction.EditCost.pow_card_le_of_dvd
#print axioms GoldbachObstruction.EditCost.conservation
#print axioms GoldbachObstruction.EditCost.detect_bound
#print axioms GoldbachObstruction.EditCost.change_count
#print axioms GoldbachObstruction.EditCost.titchmarsh_shift
#print axioms GoldbachObstruction.EditCost.square_reflections_le
#print axioms GoldbachObstruction.EditCost.minimum_edit_shift
#print axioms GoldbachObstruction.EditCost.budgeted_shift
#print axioms GoldbachObstruction.EditCost.prime_sum_comparison_sharp
#print axioms GoldbachObstruction.EditCost.prime_sum_comparison
#print axioms GoldbachObstruction.EditCost.card_eq_primesBelow_card
#print axioms GoldbachObstruction.EditCost.prime_sum_comparison_literal
#print axioms GoldbachObstruction.EditCost.prime_sum_comparison_main_term
#print axioms GoldbachObstruction.EditCost.eventually_budget_real
#print axioms GoldbachObstruction.EditCost.eventually_titch_budget
#print axioms GoldbachObstruction.EditCost.titchmarsh_corollary
#print axioms GoldbachObstruction.EightRow.walk_value
#print axioms GoldbachObstruction.EightRow.odd_walk_zero
#print axioms GoldbachObstruction.EightRow.graph_actual8388608
#print axioms GoldbachObstruction.EightRow.graph_classes8388608
#print axioms GoldbachObstruction.EightRow.graph_obstruction8388608
#print axioms GoldbachObstruction.EightRow.graph_actual16777216
#print axioms GoldbachObstruction.EightRow.graph_classes16777216
#print axioms GoldbachObstruction.EightRow.graph_obstruction16777216
#print axioms GoldbachObstruction.EightRow.graph_quant8388608
#print axioms GoldbachObstruction.EightRow.graph_sharp8388608
#print axioms GoldbachObstruction.EightRow.graph_quant16777216
#print axioms GoldbachObstruction.EightRow.graph_sharp16777216
#print axioms GoldbachObstruction.Ceiling.level_ceiling
#print axioms GoldbachObstruction.Ceiling.level_ceiling_sharp
#print axioms GoldbachObstruction.Ceiling.forbidden_intervals
#print axioms GoldbachObstruction.Ceiling.theoremA
#print axioms GoldbachObstruction.Ceiling.theoremA_family
#print axioms GoldbachObstruction.Ceiling.quartet_uncovered
#print axioms GoldbachObstruction.Ceiling.quartet_descendants
