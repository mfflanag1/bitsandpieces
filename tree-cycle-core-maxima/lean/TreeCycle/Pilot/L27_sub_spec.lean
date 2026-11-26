import TreeCycle.Pilot.DefsSubsidy

/-!
# Pilot lemma L27: `sub_spec`

Group: subsidy. Difficulty guess: medium. Uses: none.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L27_sub_spec.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Pilot

open Finset TriMarket LexCore TriMarket.Pilot.Net

/-- Proof of `prop:family`: the special teams are pairwise disjoint (they use labels `{0..ℓ-1}`, `{ℓ..2ℓ-1}`, `{2ℓ, 0..ℓ-2}`) and each has worth `2 + 1 + 2 = 5`.

**Proof hint.** `spec ℓ s = (s, ℓ+s, e3 ℓ s)`; the three coordinates are injective in `s` (for `e3`:
`e3 ℓ 0 = 2ℓ`, `e3 ℓ s = s - 1 < ℓ` for `s ≥ 1`), so distinct special teams differ in every
coordinate (`unfold IsMatching Psp`, `Finset.mem_image`, `Fin.ext_iff`, `unfold e3`, `omega`).
Worth: the three labels are pairwise distinct, so the identity parts vanish and the `∃ s` parts hold
with the same `s` (`simp [Market.worth, Msub, subA, subB, subC]`, provide `⟨s, rfl, rfl⟩`, show
`i ≠ j` by `Fin.ext_iff`/`omega`). Sum: `Finset.sum_image` (injectivity) and `Finset.sum_const`,
`Finset.card_univ`, `Fintype.card_fin`. -/
theorem sub_spec (ℓ : ℕ) :
    IsMatching (Psp ℓ) ∧ (∀ s, (Msub ℓ).worth (spec ℓ s) = 5) ∧
      ∑ t ∈ Psp ℓ, (Msub ℓ).worth t = 5 * (ℓ : ℚ) := by
  have he3 : ∀ s s' : ℕ, s < ℓ → s' < ℓ → e3 ℓ s = e3 ℓ s' → s = s' := by
    intro s s' hs hs' h
    unfold e3 at h
    split_ifs at h <;> omega
  have hinj : ∀ s s' : Fin ℓ, spec ℓ s = spec ℓ s' → s = s' := by
    intro s s' h
    have h1 := congrArg (fun t => t.1.val) h
    exact Fin.ext h1
  have hfirst : ∀ s : Fin ℓ, (spec ℓ s).1 ≠ (spec ℓ s).2.1 := by
    intro s h
    have h2 : (s : ℕ) = ℓ + s := congrArg Fin.val h
    omega
  have hmid : ∀ s : Fin ℓ, (spec ℓ s).1 ≠ (spec ℓ s).2.2 := by
    intro s h
    have h2 : (spec ℓ s).1.val = (spec ℓ s).2.2.val := congrArg Fin.val h
    have h3 : (s : ℕ) = e3 ℓ s := h2
    have := s.isLt
    unfold e3 at h3
    split_ifs at h3 <;> omega
  have hlast : ∀ s : Fin ℓ, (spec ℓ s).2.1 ≠ (spec ℓ s).2.2 := by
    intro s h
    have h3 : ℓ + (s : ℕ) = e3 ℓ s := congrArg Fin.val h
    have := s.isLt
    unfold e3 at h3
    split_ifs at h3 <;> omega
  have hA : ∀ s : Fin ℓ, subA ℓ (spec ℓ s).1 (spec ℓ s).2.1 = 2 := by
    intro s
    unfold subA
    rw [if_neg (hfirst s), if_pos ⟨s, rfl, rfl⟩]
  have hB : ∀ s : Fin ℓ, subB ℓ (spec ℓ s).1 (spec ℓ s).2.2 = 1 := by
    intro s
    unfold subB
    rw [if_neg (hmid s), if_pos ⟨s, rfl, rfl⟩]
  have hC : ∀ s : Fin ℓ, subC ℓ (spec ℓ s).2.1 (spec ℓ s).2.2 = 2 := by
    intro s
    unfold subC
    rw [if_neg (hlast s), if_pos ⟨s, rfl, rfl⟩]
  have hw : ∀ s : Fin ℓ, (Msub ℓ).worth (spec ℓ s) = 5 := by
    intro s
    unfold Market.worth
    show subA ℓ _ _ + subB ℓ _ _ + subC ℓ _ _ = 5
    rw [hA s, hB s, hC s]
    norm_num
  refine ⟨?_, hw, ?_⟩
  · intro t ht t' ht' hne
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨s', -, rfl⟩ := Finset.mem_image.mp ht'
    have hs : s ≠ s' := fun h => hne (h ▸ rfl)
    refine ⟨?_, ?_, ?_⟩
    · intro h
      apply hs
      exact Fin.ext (by simpa [spec] using congrArg Fin.val h)
    · intro h
      apply hs
      apply Fin.ext
      have := congrArg Fin.val h
      simp [spec] at this
      omega
    · intro h
      apply hs
      have hv : e3 ℓ s.val = e3 ℓ s'.val := congrArg Fin.val h
      exact Fin.ext (he3 s s' s.isLt s'.isLt hv)
  · rw [Psp, Finset.sum_image (fun a _ b _ h => hinj a b h)]
    simp [hw, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ring


end TriMarket.Pilot
