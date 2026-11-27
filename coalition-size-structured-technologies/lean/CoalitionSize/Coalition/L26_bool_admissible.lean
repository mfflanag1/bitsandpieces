import CoalitionSize.Coalition.Defs
import CoalitionSize.Coalition.L20_embed_facts
import CoalitionSize.Coalition.L22_bool_cover
import CoalitionSize.Coalition.L23_bool_budget
import CoalitionSize.Coalition.L24_bool_dp
import CoalitionSize.Coalition.L25_boolDP_one

/-!
# Coalition skeleton lemma L26: `bool_admissible`

Group: bridge. Difficulty guess: easy. Uses: embed_facts, bool_cover, bool_budget, bool_dp, boolDP_one.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L26_bool_admissible.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace Coalition

open Finset Filter Topology

/-- Removing `FanoK3`'s assumption: an invariant, nonnegative, covering, single-owner destruction-proof rule with factor `κ`, restricted to 0/1 profiles, satisfies `FanoK3.Admissible`.

**Proof hint.** Build the structure: `nonneg` from `h.nonneg _ (embed_facts P).1`; `cover := bool_cover h`; `budget := bool_budget h`; `dp := boolDP_one (bool_dp hdp)`; `equiv`: `rw [← (embed_facts P).2.1]; exact heq g σ hg (embed P) i`. -/
theorem bool_admissible {y : RProfile → Fin 5 → ℝ} {κ : ℝ} (h : RAdmissible y κ) (hdp : DP 1 y)
    (heq : ∀ g σ, FanoK3.IsColl g → ∀ b i, y (ract g σ b) (σ.symm i) = y b i) :
    FanoK3.Admissible (fun P i => y (embed P) i) κ := by
  have hbox : ∀ P, InBox (embed P) := fun P i r => by
    unfold embed; split_ifs <;> norm_num
  have hact : ∀ (g : Equiv.Perm (Fin 7)) (σ : Equiv.Perm (Fin 5)) (P : FanoK3.Profile),
      ract g σ (embed P) = embed (FanoK3.act g σ P) := fun g σ P => by
    funext j r; rfl
  exact
    { nonneg := fun P i => h.nonneg _ (hbox P) i
      cover := fun P C x k hx => bool_cover h P C x k hx
      budget := fun P w k hk hw => bool_budget h P w k hk hw
      dp := fun P i R hR => boolDP_one (bool_dp hdp) P i R hR
      equiv := fun g σ hg P i => by
        show y (embed (FanoK3.act g σ P)) (σ.symm i) = y (embed P) i
        rw [← hact]
        exact heq g σ hg (embed P) i }

end Coalition
