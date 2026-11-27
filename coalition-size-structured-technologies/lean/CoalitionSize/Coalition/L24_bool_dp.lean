import CoalitionSize.Coalition.Defs
import CoalitionSize.Coalition.L20_embed_facts

/-!
# Coalition skeleton lemma L24: `bool_dp`

Group: bridge. Difficulty guess: medium. Uses: embed_facts.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L24_bool_dp.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace Coalition

open Finset Filter Topology

/-- `s`-destruction-proofness restricts to 0/1 profiles.

**Proof hint.** Apply `h` with `b = embed P`, `δ = embed P - embed Q`, `S = C`: `embed P - (embed P - embed Q) = embed Q` (`sub_sub_cancel`); `0 ≤ δ ≤ b` from `Q ≤ P` (case split on `Q i r`, `P i r`); `δ` is zero outside `C` because `Q i = P i` there. -/
theorem bool_dp {s : ℕ} {y : RProfile → Fin 5 → ℝ} (h : DP s y) : BoolDP s (fun P i => y (embed P) i) := by
  intro P Q C hC hQP hQout
  have hbox : InBox (embed P) := fun i r => by
    unfold embed; split_ifs <;> norm_num
  have key := h (embed P) (embed P - embed Q) C hbox hC
    (fun i r => by
      have h1 := hQP i r
      simp only [embed, Pi.sub_apply]
      cases hq : Q i r <;> cases hp : P i r <;> simp_all)
    (fun i hi r => by
      have e := congrFun (hQout i hi) r
      simp only [embed, Pi.sub_apply, e, sub_self])
  rw [sub_sub_cancel] at key
  exact key

end Coalition
