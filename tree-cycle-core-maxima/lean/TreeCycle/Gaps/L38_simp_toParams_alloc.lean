import TreeCycle.Gaps.DefsGraph
import TreeCycle.Gaps.DefsSimplex
import TreeCycle.Pilot.Main

/-!
# Gaps lemma L38: `simp_toParams_alloc`

Group: simplex. Difficulty guess: easy. Uses: none.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `GAPS/check_lemma.sh` compares it with `GAPS/frozen/L38_simp_toParams_alloc.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Gaps

open Finset TriMarket TriMarket.Pilot

/-- `prop:simplex`: the parameters of `alloc q π` are `π` (on the indices `k < q`); no feasibility needed.

**Proof hint.** `refine ⟨?_, ?_, fun k hk => ?_⟩`; `simp [toParams, alloc, Params.o, hk]`; for `l0` use `Params.ell` at `0` (empty sum); for `f` use `ell (k+1) = ell k + (α + d + r + e + f)` (`Params.ell`, `Finset.sum_range_succ`); `ring`. -/
theorem simp_toParams_alloc (q : ℕ) (π : Params) : (toParams q (alloc q π)).Agree q π := by
  unfold Params.Agree
  refine ⟨by simp [toParams, alloc], by simp [toParams, alloc, Params.ell], fun k hk => ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [toParams, alloc, hk, Params.o, Params.ell, Finset.sum_range_succ] <;> ring

end TriMarket.Gaps
