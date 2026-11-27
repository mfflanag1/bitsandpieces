import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.DefsFd
import WithholdingNetworks.Skel.L35_UG_basic

/-!
# Lemma L40: `UG_budget_owners`

Group: fd. Difficulty guess: easy. Uses: `UG_basic` (L35_UG_basic).
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- Prop. 4.5: `U_N ≤ n T`.

**Proof hint.** `sum_le_sum` with `UG_basic`, `sum_const`, `card_univ`. -/
theorem UG_budget_owners {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {G : (Fin d → ℝ) → ℝ}
    (hG : IsFd G) {b : ι → Fin d → ℝ} (hb : Nonneg b) :
    ∑ i, UG G b i ≤ Fintype.card ι * G (agg b) := by
  calc ∑ i, UG G b i ≤ ∑ _i : ι, G (agg b) :=
        Finset.sum_le_sum fun i _ => (UG_basic hG hb i).2
    _ = Fintype.card ι * G (agg b) := by simp

end Withholding.Skel
