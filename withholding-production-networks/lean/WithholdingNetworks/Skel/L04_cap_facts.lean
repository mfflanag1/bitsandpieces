import WithholdingNetworks.Skel.DefsForms

/-!
# Lemma L04: `cap_facts`

Group: forms. Difficulty guess: easy. Uses: none.
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- Capped contributions lie in `[0, T]`, and `T ≥ 0`.

**Proof hint.** `dot_mono`/`F_nonneg` from `GrandMarginal`: `0 ≤ dot w (b i)` (nonnegative form and bundle) and `0 ≤ Tg φ b = Fm φ (agg b)` (`F_nonneg`, coordinates of `agg b` are sums of nonnegatives). Then `le_min`, `min_le_right`. -/
theorem cap_facts {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (φ : Forms d)
    {b : ι → Fin d → ℝ} (hb : Nonneg b) (k : Fin φ.K) (i : ι) :
    0 ≤ capC φ b k i ∧ capC φ b k i ≤ Tg φ b ∧ 0 ≤ Tg φ b := by
  have hT : 0 ≤ Tg φ b := F_nonneg φ.toTech (fun e => by
    simp only [agg, Finset.sum_apply]
    exact sum_nonneg fun h _ => hb h e)
  have hk : 0 ≤ dot (φ.w k) (b i) := by
    unfold dot
    exact sum_nonneg fun e _ => mul_nonneg (φ.nonneg k e) (hb i e)
  exact ⟨le_min hk hT, min_le_right _ _, hT⟩

end Withholding.Skel
