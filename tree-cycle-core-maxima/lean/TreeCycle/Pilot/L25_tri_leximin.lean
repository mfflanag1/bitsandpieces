import TreeCycle.Pilot.DefsTriangle
import TreeCycle.Pilot.L09_tri_alloc_mem_core
import TreeCycle.Pilot.L10_tri_phi_psi
import TreeCycle.Pilot.L11_tri_phi_ge
import TreeCycle.Pilot.L16_tri_unmatched

/-!
# Pilot lemma L25: `tri_leximin`

Group: triangle. Difficulty guess: medium. Uses: `tri_alloc_mem_core` (L09_tri_alloc_mem_core), `tri_phi_psi` (L10_tri_phi_psi), `tri_phi_ge` (L11_tri_phi_ge), `tri_unmatched` (L16_tri_unmatched).

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L25_tri_leximin.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Pilot

open Finset TriMarket LexCore TriMarket.Pilot.Net

/-- Proposition `prop:target` (via Lemma `lem:partial`(iii)): the leximin payoff of `c_(L_0)` is `τ = 1/(3(q+1))`.

**Proof hint.** `φ ∈ core` (`tri_phi_psi` + `tri_alloc_mem_core`) and `φ ≥ τ` (`tri_phi_ge`), so
`hx.min_ge hφ (tri_phi_ge q) i : τ ≤ x i` for all `i` (`LexCore.IsLeximin.min_ge`).
`sumU q x ≤ 1` (`tri_unmatched hx.1`). All `3q+3` terms of `sumU` are ≥ τ; the sum over
`k : Fin q` is ≥ `q·3τ` (`Finset.sum_le_sum`, `Finset.sum_const`, `Finset.card_fin`). Hence
`x(2,L 0) ≤ 1 - (3q+2)τ = τ` (`tau q * (3*(q+1)) = 1`), and `≥ τ`; `le_antisymm`/`linarith`. -/
theorem tri_leximin {q : ℕ} (x : Player (Lab q) → ℚ) (hx : IsLeximin (Mq q).core x) :
    x (2, Lab.L 0) = tau q := by
  have hφ : phi q ∈ (Mq q).core := by
    rw [(tri_phi_psi q).1]
    exact (tri_alloc_mem_core q).2 _ (tri_phi_psi q).2.1
  have hge : ∀ i, tau q ≤ x i := fun i => hx.min_ge hφ (tri_phi_ge q) i
  have hU := tri_unmatched hx.1
  unfold sumU at hU
  have hsum : ∑ _k : Fin q, (3 * tau q) ≤
      ∑ k : Fin q, (x (0, Lab.R k) + x (1, Lab.O k) + x (2, Lab.R k)) :=
    Finset.sum_le_sum fun k _ => by linarith [hge (0, Lab.R k), hge (1, Lab.O k), hge (2, Lab.R k)]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hτ : tau q * (3 * ((q:ℚ) + 1)) = 1 := by
    unfold tau
    field_simp
  have h1 := hge (0, Lab.L (Fin.last q))
  have h2 := hge (1, Lab.L (Fin.last q))
  have h3 := hge (2, Lab.L 0)
  have hle : x (2, Lab.L 0) ≤ tau q := by linarith
  exact le_antisymm hle h3

end TriMarket.Pilot
