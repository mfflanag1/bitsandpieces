import TreeCycle.Pilot.DefsTriangle
import TreeCycle.Pilot.L09_tri_alloc_mem_core

/-!
# Pilot lemma L19: `tri_attain0`

Group: triangle. Difficulty guess: medium. Uses: `tri_alloc_mem_core` (L09_tri_alloc_mem_core).

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L19_tri_attain0.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Pilot

open Finset TriMarket LexCore TriMarket.Pilot.Net

/-- Proof of `prop:rho-triangle`, 'Attainment', sector 1: the vertices `α = 1/(q+1)` and `h = 1` of the simplex.

**Proof hint.** Use `alloc q π ∈ core` (`tri_alloc_mem_core`). Weak `t` (`L s`, `R k`):
`π = ⟨1/(q+1), 0, 0, 0, 0, 0⟩` (as functions `fun _ => 0`); feasibility: `(q+1)·(1/(q+1)) = 1`
(`field_simp`), and `alloc` pays `α`. `O k`: `π = ⟨0, 0, fun _ => 0, …⟩` (the vertex `h = 1`):
`a_(O_k)` gets `4 - 0 - (ell k + 0) = 4` since `ell k = 0` (`simp [Params.ell]`).
`simp [alloc, H, Params.o, Params.ell, Params.Feasible]`. -/
theorem tri_attain0 (q : ℕ) (t : Lab q) : ∃ p ∈ (Mq q).core, p (0, t) = H q (0, t) := by
  have hq : (0:ℚ) < (q:ℚ) + 1 := by positivity
  have hm : ((q:ℚ) + 1) * (1 / ((q:ℚ) + 1)) = 1 := mul_one_div_cancel hq.ne'
  have hm' : ((q:ℚ) + 1) * ((q:ℚ) + 1)⁻¹ = 1 := mul_inv_cancel₀ hq.ne'
  rcases t with s | k | k
  · refine ⟨alloc q ⟨1 / ((q:ℚ) + 1), 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0⟩,
      (tri_alloc_mem_core q).2 _ ?_, ?_⟩
    · simp [Params.Feasible, hm, hm', hq.le]
    · simp [alloc, H, Params.o, Params.ell]
  · refine ⟨alloc q ⟨0, 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0⟩,
      (tri_alloc_mem_core q).2 _ ?_, ?_⟩
    · simp [Params.Feasible]
    · simp [alloc, H, Params.o, Params.ell]
  · refine ⟨alloc q ⟨1 / ((q:ℚ) + 1), 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0⟩,
      (tri_alloc_mem_core q).2 _ ?_, ?_⟩
    · simp [Params.Feasible, hm, hm', hq.le]
    · simp [alloc, H, Params.o, Params.ell]

end TriMarket.Pilot
