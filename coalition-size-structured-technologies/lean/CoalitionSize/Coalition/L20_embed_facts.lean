import CoalitionSize.Coalition.Defs

/-!
# Coalition skeleton lemma L20: `embed_facts`

Group: bridge. Difficulty guess: easy. Uses: none.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L20_embed_facts.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace Coalition

open Finset Filter Topology

/-- 0/1 profiles are in the box; relabelling commutes with the embedding; coalition aggregates of an embedded profile are the capacities `FanoK3.cap`.

**Proof hint.** (1) `split_ifs <;> norm_num`. (2) `funext j r; rfl` (both are `if P (σ j) (g.symm r) then 1 else 0`). (3) `simp only [agg, embed, FanoK3.cap, Finset.sum_filter]`, `push_cast`, then `Finset.sum_congr` and `cases C i <;> cases P i r <;> simp`. -/
theorem embed_facts (P : FanoK3.Profile) :
    InBox (embed P) ∧ (∀ g σ, ract g σ (embed P) = embed (FanoK3.act g σ P)) ∧
      ∀ (C : Fin 5 → Bool) r, agg (embed P) (univ.filter fun i => C i = true) r = (FanoK3.cap P C r : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i r
    unfold embed
    split_ifs <;> norm_num
  · intro g σ
    funext j r
    rfl
  · intro C r
    unfold agg FanoK3.cap embed
    rw [Finset.sum_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    cases C i <;> cases P i r <;> simp

end Coalition
