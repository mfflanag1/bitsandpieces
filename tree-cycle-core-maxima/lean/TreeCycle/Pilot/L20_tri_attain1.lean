import TreeCycle.Pilot.DefsTriangle
import TreeCycle.Pilot.L09_tri_alloc_mem_core

/-!
# Pilot lemma L20: `tri_attain1`

Group: triangle. Difficulty guess: medium. Uses: `tri_alloc_mem_core` (L09_tri_alloc_mem_core).

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L20_tri_attain1.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Pilot

open Finset TriMarket LexCore TriMarket.Pilot.Net

/-- Proof of `prop:rho-triangle`, 'Attainment', sector 2: the vertices `h = 1` and `d_s = 1`.

**Proof hint.** `L s`, `R k`: the zero parameters (`h = 1`) pay `b_(L_s) = 1 - 0 - ell s = 1` (ell = 0) and
`b_(R_k) = 1`. `O k`: `π.d = fun j => if j = k.val then 1 else 0`, all else 0; feasibility needs
`Σ_(j<q) d j = 1` (`Finset.sum_ite_eq'`, `Finset.mem_range`, `k.isLt`). Then `alloc` pays
`b_(O_k) = d_k = 1`. Membership by `tri_alloc_mem_core`. -/
theorem tri_attain1 (q : ℕ) (t : Lab q) : ∃ p ∈ (Mq q).core, p (1, t) = 1 := by
  rcases t with s | k | k
  · refine ⟨alloc q ⟨0, 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0⟩,
      (tri_alloc_mem_core q).2 _ ?_, ?_⟩
    · simp [Params.Feasible]
    · simp [alloc, Params.ell]
  · refine ⟨alloc q ⟨0, 0, fun j => if j = k.val then 1 else 0, fun _ => 0, fun _ => 0, fun _ => 0⟩,
      (tri_alloc_mem_core q).2 _ ?_, ?_⟩
    · unfold Params.Feasible
      refine ⟨le_refl _, le_refl _, fun j _ => ⟨by dsimp only; split_ifs <;> norm_num, le_refl _, le_refl _, le_refl _⟩, ?_⟩
      simp [Finset.sum_ite_eq', k.isLt]
    · simp [alloc, Params.ell]
  · refine ⟨alloc q ⟨0, 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0⟩,
      (tri_alloc_mem_core q).2 _ ?_, ?_⟩
    · simp [Params.Feasible]
    · simp [alloc, Params.ell]

end TriMarket.Pilot
