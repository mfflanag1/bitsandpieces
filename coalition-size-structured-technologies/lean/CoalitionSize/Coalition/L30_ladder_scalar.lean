import CoalitionSize.Coalition.DefsLadder
import CoalitionSize.Coalition.L29_lad_prod

/-!
# Coalition skeleton lemma L30: `ladder_scalar`

Group: ladder. Difficulty guess: easy. Uses: lad_prod.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L30_ladder_scalar.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace Coalition

open Finset Filter Topology

/-- The scalar ladder certificate: seed, rungs, terminal coverage `z + 2q_M ≥ 1` and the budget `κ ≥ z + 2M q_M` give `κ ≥ 1 + 2(M-1)/3 · P_{M,s}` (note.tex l. 222–225).

**Proof hint.** `κ ≥ z + 2M q_M ≥ (1 - 2 q_M) + 2M q_M = 1 + 2(M-1) q_M`, and `q_M ≥ P/3` by `lad_prod` at `m = M`; `(M:ℝ) - 1 ≥ 0`. `simp only [ladderVal]; push_cast; nlinarith`. -/
theorem ladder_scalar (s M : ℕ) (hM : 1 ≤ M) (q : ℕ → ℝ) (z κ : ℝ) (seed : 1 ≤ 3 * q 1)
    (step : ∀ m, 2 ≤ m → m ≤ M → (lad s m : ℝ) * q (m - 1) ≤ ((lad s m : ℝ) + 1) * q m)
    (term : 1 ≤ z + 2 * q M) (bud : z + 2 * (M : ℝ) * q M ≤ κ) : (ladderVal M s : ℝ) ≤ κ := by
  have hq : (ladP M s : ℝ) / 3 ≤ q M := lad_prod s M q seed step M hM le_rfl
  have hMr : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hm1 : (0:ℝ) ≤ (M : ℝ) - 1 := by linarith
  have hprod := mul_nonneg hm1 (sub_nonneg.2 hq)
  have hval : ((ladderVal M s : ℚ) : ℝ) = 1 + 2 * ((M : ℝ) - 1) / 3 * (ladP M s : ℝ) := by
    unfold ladderVal
    push_cast
    ring
  rw [hval]
  nlinarith [hprod, term, bud, hq]

end Coalition
