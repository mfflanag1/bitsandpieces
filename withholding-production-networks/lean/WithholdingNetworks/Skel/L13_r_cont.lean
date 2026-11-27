import WithholdingNetworks.Skel.DefsForms

/-!
# Lemma L13: `r_cont`

Group: forms. Difficulty guess: easy. Uses: none.
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- At a fixed profile all the quantities are polynomials in `q`, hence continuous.

**Proof hint.** `unfold rq pq mq zq gq wt`; finite sums of products of powers of `q` and `1 - q` with constant coefficients: `fun_prop` (or `continuity`, `continuous_finset_sum`). -/
theorem r_cont {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (φ : Forms d)
    (b : ι → Fin d → ℝ) (i : ι) :
    Continuous (rq φ b i) ∧ Continuous (zq φ b i) ∧ Continuous (gq φ b) ∧
      Continuous (mq φ b i) ∧ Continuous (pq φ b i) := by
  have hwt : ∀ s S : Finset ι, Continuous (fun q : ℝ => wt s S q) := fun s S => by
    unfold wt
    fun_prop
  have hpq : Continuous (pq φ b i) := by
    unfold pq
    exact continuous_finset_sum _ fun S _ => (hwt _ S).mul continuous_const
  have hmq : Continuous (mq φ b i) := by
    unfold mq
    exact continuous_finset_sum _ fun S _ => (hwt _ S).mul continuous_const
  have hzq : Continuous (zq φ b i) := by
    unfold zq
    exact continuous_finset_sum _ fun P _ => (hwt _ P).mul continuous_const
  have hgq : Continuous (gq φ b) := by
    unfold gq
    exact continuous_finset_sum _ fun P _ => (hwt _ P).mul continuous_const
  refine ⟨?_, hzq, hgq, hmq, hpq⟩
  unfold rq
  exact (continuous_id.mul hpq).add ((continuous_const.sub continuous_id).mul hmq)

end Withholding.Skel
