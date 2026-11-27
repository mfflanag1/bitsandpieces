import PaddingHC
import MonotoneSelector.Selector.Main

/-! Run `lake env lean Audit.lean` after `lake build`. Every line should print a subset of
`[propext, Classical.choice, Quot.sound]`. -/

#print axioms PaddingHC.theoremA
#print axioms Selector.Main.theoremC
#print axioms Selector.Main.theoremCstar
#print axioms Selector.Main.theoremB_vertices
#print axioms Selector.Main.theoremB_istar0
#print axioms Selector.Main.theoremB
