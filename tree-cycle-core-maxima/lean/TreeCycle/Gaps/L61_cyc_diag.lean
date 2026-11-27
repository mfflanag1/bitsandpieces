import TreeCycle.Gaps.DefsGraph
import TreeCycle.Gaps.DefsSimplex
import TreeCycle.Pilot.Main
import TreeCycle.Gaps.L56_cyc_worth
import TreeCycle.Gaps.L57_cyc_pay_lift

/-!
# Gaps lemma L61: `cyc_diag`

Group: cycle. Difficulty guess: medium. Uses: `cyc_worth` (L56_cyc_worth), `cyc_pay_lift` (L57_cyc_pay_lift).

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `GAPS/check_lemma.sh` compares it with `GAPS/frozen/L61_cyc_diag.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Gaps

open Finset TriMarket TriMarket.Pilot

/-- Diagonal teams of `M_(G,q)` gain `n·D_j` (paper l. 709–712): `T' = T + n Σ_j D_j = 6q+1 + 4qn`.

**Proof hint.** (1), (2): `cyc_worth`, `cyc_pay_lift` at the constant team (`if j = j`), `Finset.sum_const`, `card_fin`, `Market.worth`, `payR`. (3): `∑_j (Mq q).worth (j,j,j) = 6q+1` (cast of `(tri_diag q).2`) and `∑_j Dcol j = 4q` (`Fintype.sum_sum_type`; `L s`: `2` for `s ≠ 0` (`Fin.sum_univ_succ`), `O`: `2`, `R`: `0`); `Finset.sum_add_distrib`, `Finset.mul_sum`, `ring`. -/
theorem cyc_diag {V : Type*} [Fintype V] [DecidableEq V] (q n : ℕ) (c : Fin (n + 3) → V) :
    (∀ j : Lab q, (Mcyc q n c).worth (fun _ => j) = ((Mq q).worth (j, j, j) : ℝ) + n * Dcol j) ∧
      (∀ (z : Player (Lab q) → ℝ) (j : Lab q),
        gpay (cycLift q n c z) (fun _ => j) = payR z (j, j, j) + n * Dcol j) ∧
      ∑ j : Lab q, (Mcyc q n c).worth (fun _ => j) = 6 * (q : ℝ) + 1 + 4 * q * n := by
  have hW : ∀ j : Lab q, (Mcyc q n c).worth (fun _ => j) = ((Mq q).worth (j, j, j) : ℝ) + n * Dcol j := by
    intro j
    rw [cyc_worth]
    simp only [Mq, Market.worth]
    push_cast
    simp [Finset.sum_const, nsmul_eq_mul]
    ring
  have hD : ∑ j : Lab q, Dcol j = 4 * q := by
    rw [Fintype.sum_sum_type]
    simp [Dcol, Fin.sum_univ_succ, Finset.sum_const, nsmul_eq_mul]
    ring
  have hA : ∑ j : Lab q, ((Mq q).worth (j, j, j) : ℝ) = 6 * q + 1 := by
    rw [Fintype.sum_sum_type]
    simp [Mq, Market.worth, triA, triB, triC, Fin.sum_univ_succ, Finset.sum_const, nsmul_eq_mul]
    ring
  refine ⟨hW, fun z j => ?_, ?_⟩
  · rw [cyc_pay_lift]
    simp [payR, Finset.sum_const, nsmul_eq_mul]
  · simp only [hW]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hA, hD]
    ring

end TriMarket.Gaps
