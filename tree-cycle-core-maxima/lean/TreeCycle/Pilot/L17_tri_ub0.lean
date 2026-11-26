import TreeCycle.Pilot.DefsTriangle
import TreeCycle.Pilot.L13_tri_core_diag
import TreeCycle.Pilot.L14_tri_weak_equal
import TreeCycle.Pilot.L16_tri_unmatched

/-!
# Pilot lemma L17: `tri_ub0`

Group: triangle. Difficulty guess: medium. Uses: `tri_core_diag` (L13_tri_core_diag), `tri_weak_equal` (L14_tri_weak_equal), `tri_unmatched` (L16_tri_unmatched).

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L17_tri_ub0.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Pilot

open Finset TriMarket LexCore TriMarket.Pilot.Net

/-- Proof of `prop:rho-triangle`, 'Upper bounds', sector 1: `(q+1)α ≤ 1` for weak labels and `p_(a_(O_s)) ≤ 4`.

**Proof hint.** `O k`: diagonal tightness (`tri_core_diag`) and nonnegativity of `p(1,O k)`, `p(2,O k)`
(`((mem_core_iff _ p).mp hp).1.1`). Weak `t`: `p(0,t) = α := p(0,L 0)` (`tri_weak_equal`) and
`sumU q p ≥ p(0, L_q) + Σ_k p(0, R k) = (q+1)·α` (all other terms ≥ 0;
`Finset.sum_le_sum`, `Finset.sum_const`, `Finset.card_univ`, `Fintype.card_fin`), so
`(q+1)α ≤ 1` by `tri_unmatched`; then `α ≤ 1/(q+1)` (`le_div_iff₀`, positivity).
`simp [H]` evaluates `H q (0, t)`. -/
theorem tri_ub0 {q : ℕ} {p : Player (Lab q) → ℚ} (hp : p ∈ (Mq q).core) (t : Lab q) :
    p (0, t) ≤ H q (0, t) := by
  have hnn := ((mem_core_iff (Mq q) p).mp hp).1.1
  have hdiag := tri_core_diag hp
  have hw := tri_weak_equal hp
  have hU := tri_unmatched hp
  have hsumR : ∑ k : Fin q, p (0, Lab.R k) = (q : ℚ) * p (0, Lab.L 0) := by
    rw [Finset.sum_congr rfl (fun k _ => hw.2 k)]
    simp [Finset.sum_const, Finset.card_univ]
  have hlow : ∑ k : Fin q, p (0, Lab.R k) ≤
      ∑ k : Fin q, (p (0, Lab.R k) + p (1, Lab.O k) + p (2, Lab.R k)) :=
    Finset.sum_le_sum (fun k _ => by linarith [hnn (1, Lab.O k), hnn (2, Lab.R k)])
  have hα : ((q : ℚ) + 1) * p (0, Lab.L 0) ≤ 1 := by
    unfold sumU at hU
    have hlast := hw.1 (Fin.last q)
    linarith [hnn (2, Lab.L 0), hnn (1, Lab.L (Fin.last q))]
  rcases t with s | k | k
  · have hH : H q (0, Lab.L s) = 1 / ((q : ℚ) + 1) := by simp [H]
    rw [hH, hw.1 s, le_div_iff₀ (by positivity)]
    linarith
  · have hH : H q (0, Lab.O k) = 4 := by simp [H]
    rw [hH]
    linarith [hdiag.2.2 k, hnn (1, Lab.O k), hnn (2, Lab.O k)]
  · have hH : H q (0, Lab.R k) = 1 / ((q : ℚ) + 1) := by simp [H]
    rw [hH, hw.2 k, le_div_iff₀ (by positivity)]
    linarith

end TriMarket.Pilot
