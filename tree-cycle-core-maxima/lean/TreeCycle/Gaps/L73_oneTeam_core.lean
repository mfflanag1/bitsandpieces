import TreeCycle.Gaps.DefsGraph
import TreeCycle.Gaps.DefsSimplex
import TreeCycle.Pilot.Main
import TreeCycle.Gaps.L47_gm_mem_core_iff
import TreeCycle.Gaps.L48_gm_v_univ_eq_of_cover

/-!
# Gaps lemma L73: `oneTeam_core`

Group: oneteam. Difficulty guess: medium. Uses: `gm_mem_core_iff` (L47_gm_mem_core_iff), `gm_v_univ_eq_of_cover` (L48_gm_v_univ_eq_of_cover).

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `GAPS/check_lemma.sh` compares it with `GAPS/frozen/L73_oneTeam_core.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Gaps

open Finset TriMarket TriMarket.Pilot

/-- thm:class(c), the one-team market (paper l. 974–979): the core is the unit simplex.

**Proof hint.** There is only one team `t₀ = fun _ => ()` (`Subsingleton`/`funext`), of worth `∑ u ∑ v ite = 1` (`Finset.sum_ite_eq'`, `hne` not even needed for the value), and `gpay p t₀ = ∑ i, p i` (`Fintype.sum_prod_type`, `Fintype.univ_unit`). `v univ = 1`: `gm_v_univ_eq_of_cover` with the matching `{t₀}` and the cover `p = indicator of (u₀, ())` (total 1). Then `gm_mem_core_iff`. -/
theorem oneTeam_core {V : Type*} [Fintype V] [DecidableEq V] {u₀ v₀ : V} (hne : u₀ ≠ v₀) (p : V × Unit → ℝ) :
    p ∈ (oneTeam u₀ v₀).core ↔ (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 := by
  have hworth : ∀ t : V → Unit, (oneTeam u₀ v₀).worth t = 1 := by
    intro t
    simp only [GMarket.worth, oneTeam]
    rw [Finset.sum_eq_single u₀]
    · simp
    · intro b _ hb
      simp [hb]
    · intro h
      exact absurd (Finset.mem_univ u₀) h
  have hgpay : ∀ (q : V × Unit → ℝ) (t : V → Unit), gpay q t = ∑ u, q (u, ()) := by
    intro q t
    unfold gpay
    exact Finset.sum_congr rfl fun u _ => by rw [Subsingleton.elim (t u) ()]
  have key : ∀ q : V × Unit → ℝ, ∑ i, q i = ∑ u, q (u, ()) := fun q => by
    simp [Fintype.sum_prod_type]
  have hv : (oneTeam u₀ v₀).v univ = 1 := by
    refine (gm_v_univ_eq_of_cover (oneTeam u₀ v₀)
      (p := fun i : V × Unit => if i = (u₀, ()) then (1 : ℝ) else 0)
      (fun i => by split_ifs <;> norm_num) ?_ (P := {fun _ => ()}) ?_ ?_ ?_).1
    · intro t
      rw [hworth t, hgpay]
      simp
    · intro t _ t' _ hne
      exact absurd (funext fun u => Subsingleton.elim _ _) hne
    · simp
    · rw [Finset.sum_singleton, hworth]
  rw [gm_mem_core_iff, hv]
  constructor
  · rintro ⟨h1, _, h3⟩
    exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩
    refine ⟨h1, fun t => ?_, h3⟩
    rw [hworth t, hgpay]
    exact ((key p).symm.trans h3).ge

end TriMarket.Gaps
