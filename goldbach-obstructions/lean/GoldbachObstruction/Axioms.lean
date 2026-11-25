import GoldbachObstruction.Titchmarsh
import GoldbachObstruction.Ceiling
import GoldbachObstruction.DyadicGraph
import GoldbachObstruction.DyadicRange
import GoldbachObstruction.EightRowCerts
import GoldbachObstruction.WheelModel
import GoldbachObstruction.EditCost

/-! Axiom audit of every main theorem.  Each must report only
`propext`, `Classical.choice`, `Quot.sound`. -/

open GoldbachObstruction

-- L1
#print axioms DyadicRange.range_iff_pow_two
#print axioms DyadicRange.range_iff
#print axioms DyadicRange.upper_sub_lower
#print axioms DyadicRange.pairCount_eq_card_powersetCard
#print axioms DyadicRange.pairCount_eq_sum
-- L2
#print axioms EightRow.dual_identity
#print axioms EightRow.rpow_lt_D
#print axioms EightRow.rigidity_142590
#print axioms EightRow.sharp_142590
#print axioms EightRow.nine_142590
#print axioms EightRow.nine_sharp_142590
#print axioms EightRow.rows_actual_142590
#print axioms EightRow.classes_142590
#print axioms EightRow.rigidity_143010
#print axioms EightRow.sharp_143010
#print axioms EightRow.nine_143010
#print axioms EightRow.nine_sharp_143010
#print axioms EightRow.rows_actual_143010
#print axioms EightRow.classes_143010
#print axioms EightRow.rigidity_148470
#print axioms EightRow.sharp_148470
#print axioms EightRow.nine_148470
#print axioms EightRow.nine_sharp_148470
#print axioms EightRow.rows_actual_148470
#print axioms EightRow.classes_148470
-- L3
#print axioms Wheel.bb_sub_rr
#print axioms Wheel.F_add_210
#print axioms Wheel.F_ge_15
#print axioms Wheel.F_530
#print axioms Wheel.primePairs_add_seven_le
#print axioms Wheel.wheel_model
-- L4
#print axioms EditCost.sum_two_pow_omega_le
#print axioms EditCost.sum_omega_tail_le
#print axioms EditCost.card_dvd_le_omega
#print axioms EditCost.pow_card_le_of_dvd
#print axioms EditCost.conservation
#print axioms EditCost.detect_bound
#print axioms EditCost.change_count

#print axioms GoldbachObstruction.EditCost.titchmarsh_shift
#print axioms GoldbachObstruction.EditCost.square_reflections_le
#print axioms GoldbachObstruction.EditCost.minimum_edit_shift
#print axioms GoldbachObstruction.EditCost.budgeted_shift
#print axioms GoldbachObstruction.Ceiling.level_ceiling
#print axioms GoldbachObstruction.Ceiling.level_ceiling_sharp
#print axioms GoldbachObstruction.Ceiling.forbidden_intervals
#print axioms GoldbachObstruction.Ceiling.theoremA
#print axioms GoldbachObstruction.Ceiling.theoremA_family
#print axioms GoldbachObstruction.Ceiling.quartet_uncovered
#print axioms GoldbachObstruction.Ceiling.quartet_descendants
#print axioms GoldbachObstruction.EightRow.walk_value
#print axioms GoldbachObstruction.EightRow.odd_walk_zero
#print axioms GoldbachObstruction.EightRow.graph_actual8388608
#print axioms GoldbachObstruction.EightRow.graph_classes8388608
#print axioms GoldbachObstruction.EightRow.graph_obstruction8388608
#print axioms GoldbachObstruction.EightRow.graph_actual16777216
#print axioms GoldbachObstruction.EightRow.graph_classes16777216
#print axioms GoldbachObstruction.EightRow.graph_obstruction16777216
