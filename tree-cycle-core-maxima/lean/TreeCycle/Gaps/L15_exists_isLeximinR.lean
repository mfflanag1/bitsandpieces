import TreeCycle.Gaps.DefsGraph
import TreeCycle.Gaps.DefsSimplex
import TreeCycle.Pilot.Main
import TreeCycle.Gaps.L07_continuous_sortedUpR
import TreeCycle.Gaps.L08_sortedUpR_indep
import TreeCycle.Gaps.L10_exists_lexMax
import TreeCycle.Gaps.L11_lexLtR_trichotomy
import TreeCycle.Gaps.L14_lexLtR_midpoint

/-!
# Gaps lemma L15: `exists_isLeximinR`

Group: realgen. Difficulty guess: medium. Uses: `continuous_sortedUpR` (L07_continuous_sortedUpR), `sortedUpR_indep` (L08_sortedUpR_indep), `exists_lexMax` (L10_exists_lexMax), `lexLtR_trichotomy` (L11_lexLtR_trichotomy), `lexLtR_midpoint` (L14_lexLtR_midpoint).

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `GAPS/check_lemma.sh` compares it with `GAPS/frozen/L15_exists_isLeximinR.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Gaps

open Finset TriMarket TriMarket.Pilot

/-- Existence of the leximin point of a nonempty compact convex set (paper l. 305–311, citing Vazirani 2025, Lemma 3).

**Proof hint.** Let `e₀ = Fintype.equivFin ι`. `exists_lexMax hK hne (sortedUpR e₀) (continuous_sortedUpR e₀)` gives `x ∈ K` with no `y ∈ K` lexicographically above. For `y ∈ K`, `y ≠ x` and any `e`, rewrite `sortedUpR e = sortedUpR e₀` (`sortedUpR_indep`) and use `lexLtR_trichotomy`: `LexLtR (sorted x) (sorted y)` is excluded; if the sorted vectors are equal, the midpoint `fun i => (x i + y i)/2 = (1/2 : ℝ) • x + (1/2 : ℝ) • y ∈ K` (`hconv`, `funext`, `ring`) is strictly above `x` by `lexLtR_midpoint` (with `hxy := Ne.symm`), contradiction. -/
theorem exists_isLeximinR {ι : Type*} [Fintype ι] {K : Set (ι → ℝ)} (hne : K.Nonempty)
    (hK : IsCompact K) (hconv : Convex ℝ K) : ∃ x, IsLeximinR K x := by
  obtain ⟨x, hxK, hmax⟩ :=
    exists_lexMax hK hne (sortedUpR (Fintype.equivFin ι)) (continuous_sortedUpR _)
  refine ⟨x, hxK, fun y hy hyx e => ?_⟩
  rw [sortedUpR_indep e (Fintype.equivFin ι) y, sortedUpR_indep e (Fintype.equivFin ι) x]
  rcases lexLtR_trichotomy (sortedUpR (Fintype.equivFin ι) y)
      (sortedUpR (Fintype.equivFin ι) x) with h | h | h
  · exfalso
    have hz : (fun i => (x i + y i) / 2) = (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y := by
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hzK : (fun i => (x i + y i) / 2) ∈ K := by
      rw [hz]
      exact hconv hxK hy (by norm_num) (by norm_num) (by norm_num)
    exact hmax _ hzK (lexLtR_midpoint (Fintype.equivFin ι) (Ne.symm hyx) h.symm)
  · exact h
  · exfalso
    exact hmax y hy h

end TriMarket.Gaps
