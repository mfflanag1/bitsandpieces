import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.L03_wt_facts

/-!
# Lemma L20: `g_facts`

Group: forms. Difficulty guess: easy. Uses: `wt_facts` (L03_wt_facts).
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- `g(0) = T` and `g ≥ 0` on `[0,1]`.

**Proof hint.** At `q = 0`, `wt univ P 0 = 0^(n-|P|)·1` is `1` for `P = univ` and `0` otherwise (`zero_pow`, `card_lt_card`/`Finset.eq_univ_of_card`); use `Finset.sum_eq_single univ`. `aggS b univ = agg b`. Nonnegativity: weights `≥ 0` and `Fm ≥ 0` (`F_nonneg`). -/
theorem g_facts {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (φ : Forms d)
    {b : ι → Fin d → ℝ} (hb : Nonneg b) :
    gq φ b 0 = Tg φ b ∧ ∀ q, 0 ≤ q → q ≤ 1 → 0 ≤ gq φ b q := by
  have hwt : ∀ P : Finset ι, ∀ q : ℝ, 0 ≤ q → q ≤ 1 → 0 ≤ wt univ P q := fun P q hq0 hq1 => by
    unfold wt
    exact mul_nonneg (pow_nonneg hq0 _) (pow_nonneg (by linarith) _)
  constructor
  · unfold gq Tg
    rw [Finset.sum_eq_single (univ : Finset ι)]
    · simp [wt, aggS, agg]
    · intro P _ hP
      have hlt : P.card < (univ : Finset ι).card :=
        Finset.card_lt_card (Finset.ssubset_univ_iff.2 hP)
      unfold wt
      rw [zero_pow (by omega : univ.card - P.card ≠ 0)]
      simp
    · intro h
      exact absurd (mem_powerset.2 (subset_refl _)) h
  · intro q hq0 hq1
    unfold gq
    refine sum_nonneg fun P _ => mul_nonneg (hwt P q hq0 hq1) ?_
    have : 0 ≤ Fm φ (aggS b P) := F_nonneg φ.toTech (fun e => by
      simp only [aggS, Finset.sum_apply]
      exact sum_nonneg fun h _ => hb h e)
    exact this

end Withholding.Skel
