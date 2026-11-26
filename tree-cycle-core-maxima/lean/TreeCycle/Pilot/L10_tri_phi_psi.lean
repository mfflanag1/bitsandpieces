import TreeCycle.Pilot.DefsTriangle

/-!
# Pilot lemma L10: `tri_phi_psi`

Group: triangle. Difficulty guess: medium. Uses: none.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L10_tri_phi_psi.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Pilot

open Finset TriMarket LexCore TriMarket.Pilot.Net

/-- `φ` and `ψ` of (`eq:witnesses`) are the allocations with parameters `α = l₀ = d = r = τ`, `e = f = 0` (`h = τ`) and the vertex `l₀ = 1`.

**Proof hint.** For `phiParams`: `ell s = τ + s·3τ = (3s+1)τ` (`Params.ell`, `Finset.sum_const`, `card_range`,
`nsmul_eq_mul`). Then `funext ⟨a, t⟩`, `rcases t with s | k | k`, `fin_cases a`,
`simp [phi, alloc, phiParams, Params.o, Params.ell]`, `ring`. Feasibility: `τ ≥ 0` and
`(q+1)τ + τ + q·2τ = (3q+2)τ ≤ 1 = (3q+3)τ` (`unfold tau; field_simp`, then `linarith`/`nlinarith`).
For `psiParams`: `ell s = 1`, everything else 0; `simp`. -/
theorem tri_phi_psi (q : ℕ) :
    phi q = alloc q (phiParams q) ∧ (phiParams q).Feasible q ∧
      psi q = alloc q psiParams ∧ psiParams.Feasible q := by
  have hell : ∀ s : ℕ, (phiParams q).ell s = (3 * (s : ℚ) + 1) * tau q := by
    intro s
    simp only [Params.ell, phiParams, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  have hpell : ∀ s : ℕ, psiParams.ell s = 1 := by
    intro s
    simp [Params.ell, psiParams]
  have hτ : tau q * (3 * ((q : ℚ) + 1)) = 1 := by
    unfold tau; field_simp
  have hτpos : 0 ≤ tau q := by unfold tau; positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext ⟨a, t⟩
    rcases t with s | k | k
    · fin_cases a <;> simp [phi, alloc, Params.o, hell] <;> (try simp [phiParams]) <;> (try ring) <;> (try simp)
    · fin_cases a <;> simp [phi, alloc, Params.o, hell] <;> (try simp [phiParams]) <;> (try ring) <;> (try simp)
    · fin_cases a <;> simp [phi, alloc, Params.o, hell] <;> (try simp [phiParams]) <;> (try ring) <;> (try simp)
  · refine ⟨hτpos, hτpos, fun k _ => ⟨hτpos, hτpos, le_refl _, le_refl _⟩, ?_⟩
    simp only [phiParams, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    nlinarith
  · funext ⟨a, t⟩
    rcases t with s | k | k
    · fin_cases a <;> simp [psi, alloc, Params.o, hpell] <;> (try simp [psiParams]) <;> (try norm_num)
    · fin_cases a <;> simp [psi, alloc, Params.o, hpell] <;> (try simp [psiParams]) <;> (try norm_num)
    · fin_cases a <;> simp [psi, alloc, Params.o, hpell] <;> (try simp [psiParams]) <;> (try norm_num)
  · refine ⟨le_refl _, zero_le_one, fun k _ => ⟨le_refl _, le_refl _, le_refl _, le_refl _⟩, ?_⟩
    simp [psiParams]

end TriMarket.Pilot
