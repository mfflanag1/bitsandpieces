import ResultsNash.JointFixed
import FixedPointTheorems.brouwer

namespace TerminatingNash

variable {V E : Type*} [Fintype V] [DecidableEq V]
  [Fintype E] [DecidableEq E] [Nonempty E]

/-- Unconditional theorem for the original finite-graph model, using the
external kernel-checked proof of Brouwer's theorem. -/
theorem main_unconditional
    {tail head : E → V} {owner : V → Fin 2} {c : Fin 2 → E → ℝ}
    (pos : ∀ i e, 0 < c i e) (s : V) (hs : Reach tail head s) :
    ∃ σ, IsTerminalNE tail head owner c s σ := by
  apply main_of_brouwer (V := V) (E := E) _ pos s hs
  exact @brouwer_fixed_point (DiscAmbient V E) _ _ _

#print axioms main_unconditional
end TerminatingNash
