import TreeCycle.Gaps.DefsGraph
import TreeCycle.Gaps.DefsSimplex
import TreeCycle.Pilot.Main
import TreeCycle.Gaps.L19_coreR_of_core
import TreeCycle.Gaps.L27_tri_ub0R
import TreeCycle.Gaps.L28_tri_ub12R

/-!
# Gaps lemma L29: `tri_core_maxR`

Group: realtri. Difficulty guess: easy. Uses: `coreR_of_core` (L19_coreR_of_core), `tri_ub0R` (L27_tri_ub0R), `tri_ub12R` (L28_tri_ub12R).

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `GAPS/check_lemma.sh` compares it with `GAPS/frozen/L29_tri_core_maxR.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Gaps

open Finset TriMarket TriMarket.Pilot

/-- `eq:ideals` over `ℝ`: the real core maxima of `M_q` are `H`.

**Proof hint.** Attainment: `(tri_core_max q i).1` gives a rational `p ∈ core` with `p i = H q i`; `coreR_of_core` and `castR` give the real witness. Bound: `obtain ⟨a, t⟩ := i; fin_cases a`; sector 0 `tri_ub0R`; sectors 1, 2: `H q (1, t) = 1 = H q (2, t)` (`rcases t with _ | _ | _ <;> simp [H]`) and `tri_ub12R`. -/
theorem tri_core_maxR (q : ℕ) (i : Player (Lab q)) :
    IsCoreMaxIn (Mq q).coreR i (H q i : ℝ) := by
  obtain ⟨a, t⟩ := i
  have h1 : (H q (1, t) : ℝ) = 1 := by rcases t with _ | _ | _ <;> simp [H]
  have h2 : (H q (2, t) : ℝ) = 1 := by rcases t with _ | _ | _ <;> simp [H]
  have key0 : IsCoreMaxIn (Mq q).coreR (0, t) (H q (0, t) : ℝ) := by
    obtain ⟨p, hp, hpi⟩ := tri_attain0 q t
    refine ⟨⟨castR p, coreR_of_core (Mq q) hp, ?_⟩, fun x hx => tri_ub0R hx t⟩
    show ((p (0, t) : ℚ) : ℝ) = _
    rw [hpi]
  have key1 : IsCoreMaxIn (Mq q).coreR (1, t) (H q (1, t) : ℝ) := by
    rw [h1]
    obtain ⟨p, hp, hpi⟩ := tri_attain1 q t
    refine ⟨⟨castR p, coreR_of_core (Mq q) hp, ?_⟩, fun x hx => (tri_ub12R hx t).1⟩
    show ((p (1, t) : ℚ) : ℝ) = 1
    rw [hpi, Rat.cast_one]
  have key2 : IsCoreMaxIn (Mq q).coreR (2, t) (H q (2, t) : ℝ) := by
    rw [h2]
    obtain ⟨p, hp, hpi⟩ := tri_attain2 q t
    refine ⟨⟨castR p, coreR_of_core (Mq q) hp, ?_⟩, fun x hx => (tri_ub12R hx t).2⟩
    show ((p (2, t) : ℚ) : ℝ) = 1
    rw [hpi, Rat.cast_one]
  fin_cases a
  exacts [key0, key1, key2]

end TriMarket.Gaps
