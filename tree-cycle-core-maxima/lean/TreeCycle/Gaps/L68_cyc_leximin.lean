import TreeCycle.Gaps.DefsGraph
import TreeCycle.Gaps.DefsSimplex
import TreeCycle.Pilot.Main
import TreeCycle.Gaps.L52_gm_partial_iii
import TreeCycle.Gaps.L62_cyc_T
import TreeCycle.Gaps.L65_cyc_pos_alloc
import TreeCycle.Gaps.L66_cyc_matching
import TreeCycle.Gaps.L67_cyc_unmatched

/-!
# Gaps lemma L68: `cyc_leximin`

Group: cycle. Difficulty guess: medium. Uses: `gm_partial_iii` (L52_gm_partial_iii), `cyc_T` (L62_cyc_T), `cyc_pos_alloc` (L65_cyc_pos_alloc), `cyc_matching` (L66_cyc_matching), `cyc_unmatched` (L67_cyc_unmatched).

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `GAPS/check_lemma.sh` compares it with `GAPS/frozen/L68_cyc_leximin.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Gaps

open Finset TriMarket TriMarket.Pilot

/-- thm:class(a) (paper l. 763–766): the leximin payoff of `c_(L_0)` in `M_(G,q)` is `1/[K(q+1)]`.

**Proof hint.** `gm_partial_iii` with `P = cycP q n c` (`cyc_matching`), the allocation of `cyc_pos_alloc`, and `η = (6q+1+4qn) - (6q+4qn) = 1` (`cyc_T`, `cyc_matching`), `|U| = K(q+1)` (`cyc_unmatched`, `push_cast`); `U` is nonempty since `(c 2, L 0) ∈ U`. Then `η/|U| = 1/(K(q+1))` (`ring`). -/
theorem cyc_leximin {V : Type*} [Fintype V] [DecidableEq V] {q n : ℕ} {c : Fin (n + 3) → V} (hc : Function.Injective c)
    {x : V × Lab q → ℝ} (hx : IsLeximinR (Mcyc q n c).core x) :
    x (c 2, Lab.L 0) = 1 / ((Fintype.card V : ℝ) * ((q : ℝ) + 1)) := by
  classical
  have hP := cyc_matching (q := q) (n := n) (c := c) hc
  have hT := (cyc_T q n c).1
  have hU := cyc_unmatched (q := q) (n := n) (c := c) hc
  obtain ⟨z, hz, hzlow⟩ := cyc_pos_alloc (q := q) (n := n) (c := c) hc
  have hUne : (univ \ (cycP q n c).biUnion gmembers).Nonempty := ⟨_, hU.2.1⟩
  have hcardU : ((univ \ (cycP q n c).biUnion gmembers).card : ℝ) =
      (Fintype.card V : ℝ) * ((q : ℝ) + 1) := by
    rw [hU.1]
    push_cast
    ring
  have hη : (Mcyc q n c).v univ - ∑ t ∈ cycP q n c, (Mcyc q n c).worth t = 1 := by
    rw [hT, hP.2.2]
    ring
  have hlow : ∀ i, ((Mcyc q n c).v univ - ∑ t ∈ cycP q n c, (Mcyc q n c).worth t) /
      ((univ \ (cycP q n c).biUnion gmembers).card : ℝ) ≤ z i := by
    intro i
    rw [hη, hcardU]
    exact hzlow i
  have key := gm_partial_iii (Mcyc q n c) hP.1 hUne hz hlow hx
  rw [key (c 2, Lab.L 0) hU.2.1, hη, hcardU]

end TriMarket.Gaps
