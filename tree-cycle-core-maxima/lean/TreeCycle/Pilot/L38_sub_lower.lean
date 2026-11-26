import TreeCycle.Pilot.DefsSubsidy
import TreeCycle.Pilot.L27_sub_spec

/-!
# Pilot lemma L38: `sub_lower`

Group: subsidy. Difficulty guess: medium. Uses: `sub_spec` (L27_sub_spec).

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L38_sub_lower.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Pilot

open Finset TriMarket LexCore TriMarket.Pilot.Net

/-- Proof of `prop:family`: every feasible `y` has total at least `5ℓ + (3m - 3ℓ) = T + 2ℓ`.

**Proof hint.** Put `z i = y i - 1 ≥ 0` (floors `3/3 = 1`). Each special team has `pay z (spec ℓ s) ≥ 5 - 3 = 2`
(coverage + `sub_spec`). Since `Psp ℓ` is a matching (`sub_spec`), `sum_biUnion_members` gives
`Σ_(i ∈ Psp.biUnion members) z i = Σ_(t ∈ Psp) pay z t ≥ 2ℓ`, and
`Σ_i z i ≥ Σ_(biUnion) z i` (`Finset.sum_le_sum_of_subset_of_nonneg`). Finally
`Σ_i y i = Σ_i z i + 3(2ℓ+1)` (`Finset.sum_add_distrib`, `card_univ`). -/
theorem sub_lower (ℓ : ℕ) (y : Player (Fin (2 * ℓ + 1)) → ℚ)
    (hy : SubsidyFeasible (Msub ℓ) (fun _ => 3) y) :
    3 * (2 * (ℓ : ℚ) + 1) + 2 * ℓ ≤ ∑ i, y i := by
  obtain ⟨hfl, hcov⟩ := hy
  have hfl' : ∀ i, 1 ≤ y i := fun i => by
    have := hfl i
    norm_num at this ⊢
    linarith
  have hinjS : Function.Injective (spec ℓ) := by
    intro a b h
    have h1 : (spec ℓ a).1.val = (spec ℓ b).1.val := congrArg (fun t => t.1.val) h
    exact Fin.ext (by simpa [spec] using h1)
  have hspec : ∀ s : Fin ℓ, 2 ≤ pay (fun i => y i - 1) (spec ℓ s) := by
    intro s
    have h5 := hcov (spec ℓ s)
    rw [(sub_spec ℓ).2.1 s] at h5
    simp only [pay] at h5 ⊢
    linarith
  have hsumP : 2 * (ℓ : ℚ) ≤ ∑ t ∈ Psp ℓ, pay (fun i => y i - 1) t := by
    unfold Psp
    rw [Finset.sum_image (fun a _ b _ h => hinjS h)]
    calc 2 * (ℓ : ℚ) = ∑ _s : Fin ℓ, (2 : ℚ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ ≤ ∑ s : Fin ℓ, pay (fun i => y i - 1) (spec ℓ s) :=
          Finset.sum_le_sum fun s _ => hspec s
  have hB : ∑ i ∈ (Psp ℓ).biUnion members, (y i - 1)
      = ∑ t ∈ Psp ℓ, pay (fun i => y i - 1) t :=
    sum_biUnion_members (sub_spec ℓ).1 (fun i => y i - 1)
  have hle : ∑ i ∈ (Psp ℓ).biUnion members, (y i - 1) ≤ ∑ i, (y i - 1) :=
    Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => by linarith [hfl' i]
  have hcard : ∑ _i : Player (Fin (2 * ℓ + 1)), (1 : ℚ) = 3 * (2 * (ℓ : ℚ) + 1) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    push_cast
    ring
  have hsub : ∑ i, (y i - 1) = ∑ i, y i - 3 * (2 * (ℓ : ℚ) + 1) := by
    rw [Finset.sum_sub_distrib, hcard]
  linarith

end TriMarket.Pilot
