import TreeCycle.Gaps.DefsGraph
import TreeCycle.Gaps.DefsSimplex
import TreeCycle.Pilot.Main
import TreeCycle.Gaps.L09_exists_lexMax_prefix

/-!
# Gaps lemma L10: `exists_lexMax`

Group: realgen. Difficulty guess: easy. Uses: `exists_lexMax_prefix` (L09_exists_lexMax_prefix).

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `GAPS/check_lemma.sh` compares it with `GAPS/frozen/L10_exists_lexMax.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Gaps

open Finset TriMarket TriMarket.Pilot

/-- A continuous vector-valued function has a lexicographic maximum on a nonempty compact set.

**Proof hint.** Apply `exists_lexMax_prefix` with `m = n`; take `x ∈ K'`. If `LexLtR (F x) (F y)` with witness `k`, then `∀ j < k, F x j = F y j` (use `.symm`) and `F x k < F y k`, contradicting the last property (`k.val < n` by `k.isLt`). -/
theorem exists_lexMax {X : Type*} [TopologicalSpace X] {n : ℕ} {K : Set X}
    (hK : IsCompact K) (hne : K.Nonempty) (F : X → Fin n → ℝ)
    (hF : ∀ k, Continuous fun x => F x k) :
    ∃ x ∈ K, ∀ y ∈ K, ¬ LexLtR (F x) (F y) := by
  obtain ⟨K', hK'K, hne', _, _, _, hmx⟩ := exists_lexMax_prefix hK hne F hF n le_rfl
  obtain ⟨x, hx⟩ := hne'
  refine ⟨x, hK'K hx, ?_⟩
  rintro y hy ⟨k, hlt, hk⟩
  have := hmx x hx y hy k k.isLt (fun j hj => (hlt j hj).symm)
  linarith

end TriMarket.Gaps
