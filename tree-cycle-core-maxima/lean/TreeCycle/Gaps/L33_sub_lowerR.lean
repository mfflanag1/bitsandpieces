import TreeCycle.Gaps.DefsGraph
import TreeCycle.Gaps.DefsSimplex
import TreeCycle.Pilot.Main
import TreeCycle.Gaps.L20_sum_biUnion_membersR

/-!
# Gaps lemma L33: `sub_lowerR`

Group: realtri. Difficulty guess: medium. Uses: `sum_biUnion_membersR` (L20_sum_biUnion_membersR).

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `GAPS/check_lemma.sh` compares it with `GAPS/frozen/L33_sub_lowerR.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Gaps

open Finset TriMarket TriMarket.Pilot

/-- Proof of `prop:family` over `ℝ`: every real feasible `y` of (`eq:subsidy`) has total at least `T + 2ℓ`.

**Proof hint.** Copy the proof of `sub_lower` (L38) with `sum_biUnion_membersR`; worths are cast (`(sub_spec ℓ).2.1` gives worth 5 of each special team, `exact_mod_cast`). -/
theorem sub_lowerR (ℓ : ℕ) (y : Player (Fin (2 * ℓ + 1)) → ℝ)
    (hy : SubsidyFeasibleR (Msub ℓ) (fun _ => 3) y) :
    3 * (2 * (ℓ : ℝ) + 1) + 2 * ℓ ≤ ∑ i, y i := by
  obtain ⟨hfl, hcov⟩ := hy
  have hfl' : ∀ i, 1 ≤ y i := fun i => by
    have := hfl i
    norm_num at this ⊢
    linarith
  have hinjS : Function.Injective (spec ℓ) := by
    intro a b h
    have h1 : (spec ℓ a).1.val = (spec ℓ b).1.val := congrArg (fun t => t.1.val) h
    exact Fin.ext (by simpa [spec] using h1)
  have hspec : ∀ s : Fin ℓ, 2 ≤ payR (fun i => y i - 1) (spec ℓ s) := by
    intro s
    have h5 := hcov (spec ℓ s)
    have hw : ((Msub ℓ).worth (spec ℓ s) : ℝ) = 5 := by
      rw [(sub_spec ℓ).2.1 s]
      norm_num
    rw [hw] at h5
    simp only [payR] at h5 ⊢
    linarith
  have hsumP : 2 * (ℓ : ℝ) ≤ ∑ t ∈ Psp ℓ, payR (fun i => y i - 1) t := by
    unfold Psp
    rw [Finset.sum_image (fun a _ b _ h => hinjS h)]
    calc 2 * (ℓ : ℝ) = ∑ _s : Fin ℓ, (2 : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ ≤ ∑ s : Fin ℓ, payR (fun i => y i - 1) (spec ℓ s) :=
          Finset.sum_le_sum fun s _ => hspec s
  have hB : ∑ i ∈ (Psp ℓ).biUnion members, (y i - 1)
      = ∑ t ∈ Psp ℓ, payR (fun i => y i - 1) t :=
    sum_biUnion_membersR (sub_spec ℓ).1 (fun i => y i - 1)
  have hle : ∑ i ∈ (Psp ℓ).biUnion members, (y i - 1) ≤ ∑ i, (y i - 1) :=
    Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => by linarith [hfl' i]
  have hcard : ∑ _i : Player (Fin (2 * ℓ + 1)), (1 : ℝ) = 3 * (2 * (ℓ : ℝ) + 1) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    push_cast
    ring
  have hsub : ∑ i, (y i - 1) = ∑ i, y i - 3 * (2 * (ℓ : ℝ) + 1) := by
    rw [Finset.sum_sub_distrib, hcard]
  linarith

end TriMarket.Gaps
