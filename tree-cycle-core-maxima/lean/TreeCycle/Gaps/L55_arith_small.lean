import TreeCycle.Gaps.DefsGraph
import TreeCycle.Gaps.DefsSimplex
import TreeCycle.Pilot.Main

/-!
# Gaps lemma L55: `arith_small`

Group: cycle. Difficulty guess: easy. Uses: none.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `GAPS/check_lemma.sh` compares it with `GAPS/frozen/L55_arith_small.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Gaps

open Finset TriMarket TriMarket.Pilot

/-- Arithmetic for `c(G) = R(G) = 0` (letting `q → ∞`, paper l. 774–775).

**Proof hint.** `obtain ⟨q, hq⟩ := exists_nat_gt (1/ε)`. Then `1/(q+1) < ε` (`div_lt_iff₀`, `one_div_lt`), `1/(2q+2) ≤ 1/(q+1)` and `1/(K(q+1)) ≤ 1/(q+1)` for `K ≥ 1` (`one_div_le_one_div_of_le`, `le_mul_of_one_le_left`). -/
theorem arith_small (ε : ℝ) (hε : 0 < ε) :
    ∃ q : ℕ, 1 / (2 * (q : ℝ) + 2) ≤ ε ∧ ∀ K : ℝ, 1 ≤ K → 1 / (K * ((q : ℝ) + 1)) ≤ ε := by
  obtain ⟨q, hq⟩ := exists_nat_gt (1 / ε)
  rw [div_lt_iff₀ hε] at hq
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  refine ⟨q, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    nlinarith
  · intro K hK
    rw [div_le_iff₀ (by nlinarith)]
    nlinarith [mul_le_mul_of_nonneg_right hK (by positivity : (0 : ℝ) ≤ (q : ℝ) + 1)]

end TriMarket.Gaps
