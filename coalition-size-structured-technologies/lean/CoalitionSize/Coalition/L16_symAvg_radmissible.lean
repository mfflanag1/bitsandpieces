import CoalitionSize.Coalition.Defs
import CoalitionSize.Coalition.L10_F_perm
import CoalitionSize.Coalition.L11_symGroup_card_pos
import CoalitionSize.Coalition.L12_avg_bounds
import CoalitionSize.Coalition.L13_ract_facts
import CoalitionSize.Coalition.L14_agg_ract
import CoalitionSize.Coalition.L15_sum_symAvg

/-!
# Coalition skeleton lemma L16: `symAvg_radmissible`

Group: sym. Difficulty guess: medium. Uses: F_perm, symGroup_card_pos, avg_bounds, ract_facts, agg_ract, sum_symAvg.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L16_symAvg_radmissible.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace Coalition

open Finset Filter Topology

set_option linter.constructorNameAsVariable false

set_option maxHeartbeats 1000000 in
private lemma symGroup_coll {p : Equiv.Perm (Fin 7) × Equiv.Perm (Fin 5)} (hp : p ∈ symGroup) :
    FanoK3.IsColl p.1 := by
  simp only [symGroup, collSet, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hp
  exact hp

set_option maxHeartbeats 1000000 in
/-- P9 Lemma 5.2, first part: the group average of a nonnegative covering rule with factor `κ` is again nonnegative, covering, with factor `κ`.

**Proof hint.** As `avg_admissible` in withholding `FiniteObstruction.lean`. `nonneg`: `mul_nonneg` and `Finset.sum_nonneg` with `h.nonneg _ ((ract_facts ..).1 hb)`. `cover`: `rw [sum_symAvg]`, `(avg_bounds ..).1`; for `p ∈ symGroup` (so `FanoK3.IsColl p.1`: `Finset.mem_product`, `Finset.mem_filter`) apply `h.cover` at `ract p.1 p.2 b` with coalition `S.map p.2.symm.toEmbedding`; rewrite with `agg_ract` and `F_perm` (aggregates are `≥ 0` on the box). `budget`: same with `S = univ`, `Finset.map_univ_equiv`, and `(avg_bounds ..).2`. -/
theorem symAvg_radmissible {y : RProfile → Fin 5 → ℝ} {κ : ℝ} (h : RAdmissible y κ) :
    RAdmissible (symAvg y) κ := by
  refine ⟨?_, ?_, ?_⟩
  · intro b hb i
    unfold symAvg
    apply mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
    apply Finset.sum_nonneg
    intro p _
    exact h.nonneg _ ((ract_facts p.1 p.2 b 0).1 hb) _
  · intro b hb S
    have hc : ∀ r, 0 ≤ agg b S r := fun r => Finset.sum_nonneg (fun i _ => (hb i r).1)
    rw [sum_symAvg]
    refine (avg_bounds symGroup symGroup_card_pos
      (fun p => ∑ j ∈ S.map p.2.symm.toEmbedding, y (ract p.1 p.2 b) j) (F (agg b S))).1 ?_
    intro p hp
    have hcoll : FanoK3.IsColl p.1 := by
      simp only [symGroup, collSet, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hp
      exact hp
    have hd := h.cover (ract p.1 p.2 b) ((ract_facts p.1 p.2 b 0).1 hb) (S.map p.2.symm.toEmbedding)
    rw [agg_ract, F_perm hcoll hc] at hd
    exact hd
  · intro b hb
    have hc : ∀ r, 0 ≤ agg b univ r := fun r => Finset.sum_nonneg (fun i _ => (hb i r).1)
    rw [sum_symAvg]
    refine (avg_bounds symGroup symGroup_card_pos
      (fun p => ∑ j ∈ univ.map p.2.symm.toEmbedding, y (ract p.1 p.2 b) j) (κ * F (agg b univ))).2 ?_
    intro p hp
    have hcoll : FanoK3.IsColl p.1 := by
      simp only [symGroup, collSet, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hp
      exact hp
    have hA := agg_ract p.1 p.2 b univ
    rw [Finset.map_univ_equiv] at hA
    have hbud := h.budget (ract p.1 p.2 b) ((ract_facts p.1 p.2 b 0).1 hb)
    rw [hA, F_perm hcoll hc] at hbud
    simpa only [Finset.map_univ_equiv] using hbud

end Coalition
