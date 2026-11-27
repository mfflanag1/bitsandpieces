import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.DefsHier

/-!
# Lemma L52: `cfgProf_raise`

Group: leo. Difficulty guess: easy. Uses: none.
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- The profile of `H` is the profile of `raise H j o` with owner `(j,o)` lowered from `m` to `1`; all reports are in `[0, m]`.

**Proof hint.** `funext p`; `rcases p with ⟨j', o'⟩`; `by_cases j' = j` and `o' = o`; `simp [cfgProf, raise, Function.update_apply]`. -/
theorem cfgProf_raise {k m : ℕ} (hm : 1 ≤ m) (H : Cfg k m) (j : Fin k) (o : Fin m) (ho : o ∉ H j) :
    (∀ p, 0 ≤ cfgProf H p) ∧
      cfgProf H = Function.update (cfgProf (raise H j o)) (j, o) 1 := by
  refine ⟨fun p => ?_, ?_⟩
  · unfold cfgProf
    split_ifs <;> positivity
  · funext p
    rcases p with ⟨j', o'⟩
    by_cases hj : j' = j <;> by_cases ho' : o' = o <;> subst_vars <;>
      simp_all [cfgProf, raise, Function.update_apply]

end Withholding.Skel
