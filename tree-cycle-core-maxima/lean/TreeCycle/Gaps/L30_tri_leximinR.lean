import TreeCycle.Gaps.DefsGraph
import TreeCycle.Gaps.DefsSimplex
import TreeCycle.Pilot.Main
import TreeCycle.Gaps.L16_isLeximinR_min_ge
import TreeCycle.Gaps.L19_coreR_of_core
import TreeCycle.Gaps.L26_tri_unmatchedR

/-! # Lemma L30: `tri_leximinR` -/

namespace TriMarket.Gaps

open Finset TriMarket TriMarket.Pilot

/-- `prop:target` over `ℝ` (via `lem:partial`(iii)): the leximin payoff of `c_(L_0)` is `1/(3(q+1))`.

**Proof hint.** Copy the proof of `tri_leximin` (L25): `castR (phi q) ∈ coreR` (`coreR_of_core` with `Pilot.Main.triangle_phi_mem`), `castR (phi q) i ≥ 1/(3(q+1))` (cast of `Pilot.Main.triangle_phi_ge`: `Rat.cast_le.mpr`, `push_cast`), so `isLeximinR_min_ge` gives `x i ≥ τ`; `tri_unmatchedR hx.1`; the `3q+3` terms of `sumUR`. -/
theorem tri_leximinR {q : ℕ} (x : Player (Lab q) → ℝ) (hx : IsLeximinR (Mq q).coreR x) :
    x (2, Lab.L 0) = 1 / (3 * ((q : ℝ) + 1)) := by
  have hφ : castR (phi q) ∈ (Mq q).coreR := coreR_of_core (Mq q) (Pilot.Main.triangle_phi_mem q)
  set τ : ℝ := 1 / (3 * ((q : ℝ) + 1)) with hτdef
  have hq : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  have hcl : ∀ j, τ ≤ castR (phi q) j := fun j => by
    have := Pilot.Main.triangle_phi_ge q j
    rw [hτdef]
    simp only [castR]
    have h' := (Rat.cast_le (K := ℝ)).mpr this
    push_cast at h'
    exact h'
  have hge : ∀ i, τ ≤ x i := fun i => isLeximinR_min_ge hx hφ hcl i
  have hU := tri_unmatchedR hx.1
  unfold sumUR at hU
  have hsum : ∑ _k : Fin q, (3 * τ) ≤
      ∑ k : Fin q, (x (0, Lab.R k) + x (1, Lab.O k) + x (2, Lab.R k)) :=
    Finset.sum_le_sum fun k _ => by linarith [hge (0, Lab.R k), hge (1, Lab.O k), hge (2, Lab.R k)]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hτ : τ * (3 * ((q : ℝ) + 1)) = 1 := by
    rw [hτdef]
    field_simp
  have h1 := hge (0, Lab.L (Fin.last q))
  have h2 := hge (1, Lab.L (Fin.last q))
  have h3 := hge (2, Lab.L 0)
  have hle : x (2, Lab.L 0) ≤ τ := by linarith
  exact le_antisymm hle h3

end TriMarket.Gaps
