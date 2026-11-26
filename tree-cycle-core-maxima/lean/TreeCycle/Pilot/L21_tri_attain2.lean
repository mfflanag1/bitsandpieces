import TreeCycle.Pilot.DefsTriangle
import TreeCycle.Pilot.L09_tri_alloc_mem_core
import TreeCycle.Pilot.L10_tri_phi_psi

/-!
# Pilot lemma L21: `tri_attain2`

Group: triangle. Difficulty guess: medium. Uses: `tri_alloc_mem_core` (L09_tri_alloc_mem_core), `tri_phi_psi` (L10_tri_phi_psi).

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L21_tri_attain2.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Pilot

open Finset TriMarket LexCore TriMarket.Pilot.Net

/-- Proof of `prop:rho-triangle`, 'Attainment', sector 3: the vertices `l₀ = 1` (that is `ψ`) and `r_s = 1`.

**Proof hint.** `L s`, `O k`: `psiParams` (feasible by `tri_phi_psi`) gives `ell s = 1` and `o_k = ell k + 0 = 1`.
`R k`: `π.r = fun j => if j = k.val then 1 else 0`, all else 0; feasible as `Σ_(j<q) r j = 1`.
`alloc` pays `c_(R_k) = r_k = 1`. Membership by `tri_alloc_mem_core`. -/
theorem tri_attain2 (q : ℕ) (t : Lab q) : ∃ p ∈ (Mq q).core, p (2, t) = 1 := by
  have hψ := (tri_phi_psi q).2.2.2
  rcases t with s | k | k
  · refine ⟨alloc q psiParams, (tri_alloc_mem_core q).2 _ hψ, ?_⟩
    simp [alloc, psiParams, Params.ell]
  · refine ⟨alloc q psiParams, (tri_alloc_mem_core q).2 _ hψ, ?_⟩
    simp [alloc, psiParams, Params.o, Params.ell]
  · refine ⟨alloc q ⟨0, 0, fun _ => 0, fun j => if j = k.val then 1 else 0, fun _ => 0, fun _ => 0⟩,
      (tri_alloc_mem_core q).2 _ ?_, ?_⟩
    · unfold Params.Feasible
      refine ⟨le_refl _, le_refl _, fun j _ => ⟨le_refl _, by dsimp only; split_ifs <;> norm_num, le_refl _, le_refl _⟩, ?_⟩
      simp [Finset.sum_ite_eq', k.isLt]
    · simp [alloc]

end TriMarket.Pilot
