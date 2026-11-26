import TreeCycle.Pilot.DefsSubsidy
import TreeCycle.Pilot.L27_sub_spec

/-!
# Pilot lemma L29: `sub_worth_le_three`

Group: subsidy. Difficulty guess: hard. Uses: `sub_spec` (L27_sub_spec).

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L29_sub_worth_le_three.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Pilot

open Finset TriMarket LexCore TriMarket.Pilot.Net

/-- Proof of `prop:family`, 'Coverage': a team with two positive off-diagonal pair values is a special team; any other team has at most one off-diagonal (≤ 2) and at most one diagonal (= 1) positive pair value, unless it is diagonal (worth 3).

**Proof hint.** Write `t = (i, j, k)`. Off-diagonal positive entries: `A(i,j)=2` iff `i = s, j = ℓ+s`;
`B(i,k)=1` iff `i = s, k = e3 ℓ s`; `C(j,k)=2` iff `j = ℓ+s, k = e3 ℓ s` (for some `s : Fin ℓ`).
Any two of them force `t = spec ℓ s` (same `s`: use injectivity of `s ↦ ℓ+s` and of `e3 ℓ` on
`[0,ℓ)`), contradicting `ht` (`Psp ℓ = univ.image (spec ℓ)`). Two diagonal entries force `i = j = k`,
worth `1+1+1 = 3`; a diagonal entry and an off-diagonal entry on the same pair cannot both hold
(special labels are distinct). So the worth is ≤ `2 + 1` or ≤ `1 + 1 + 1`.
Structure: `unfold Market.worth Msub subA subB subC; split_ifs` then close each branch by
`norm_num` or derive `t ∈ Psp ℓ` (`Finset.mem_image`, `Prod.ext`, `Fin.ext`, `omega` after
`unfold spec e3`). -/
theorem sub_worth_le_three (ℓ : ℕ) (t : Team (Fin (2 * ℓ + 1))) (ht : t ∉ Psp ℓ) :
    (Msub ℓ).worth t ≤ 3 := by
  have he3 : ∀ s s' : ℕ, s < ℓ → s' < ℓ → e3 ℓ s = e3 ℓ s' → s = s' := by
    intro s s' hs hs' h
    unfold e3 at h
    split_ifs at h <;> omega
  have hmem : ∀ s : Fin ℓ, t.1 = (spec ℓ s).1 → t.2.1 = (spec ℓ s).2.1 →
      t.2.2 = (spec ℓ s).2.2 → False := by
    intro s h1 h2 h3
    apply ht
    rw [Psp, Finset.mem_image]
    exact ⟨s, Finset.mem_univ _, Prod.ext h1.symm (Prod.ext h2.symm h3.symm)⟩
  have hAB : (∃ s : Fin ℓ, (spec ℓ s).1 = t.1 ∧ (spec ℓ s).2.1 = t.2.1) →
      (∃ s : Fin ℓ, (spec ℓ s).1 = t.1 ∧ (spec ℓ s).2.2 = t.2.2) → False := by
    rintro ⟨s1, a1, a2⟩ ⟨s2, b1, b2⟩
    have h0 : ((spec ℓ s1).1 : ℕ) = ((spec ℓ s2).1 : ℕ) := congrArg Fin.val (a1.trans b1.symm)
    have h : (s1 : ℕ) = (s2 : ℕ) := h0
    have hs : s1 = s2 := Fin.ext h
    subst hs
    exact hmem s1 a1.symm a2.symm b2.symm
  have hAC : (∃ s : Fin ℓ, (spec ℓ s).1 = t.1 ∧ (spec ℓ s).2.1 = t.2.1) →
      (∃ s : Fin ℓ, (spec ℓ s).2.1 = t.2.1 ∧ (spec ℓ s).2.2 = t.2.2) → False := by
    rintro ⟨s1, a1, a2⟩ ⟨s2, c1, c2⟩
    have h : ℓ + (s1 : ℕ) = ℓ + (s2 : ℕ) := congrArg Fin.val (a2.trans c1.symm)
    have hs : s1 = s2 := Fin.ext (by omega)
    subst hs
    exact hmem s1 a1.symm a2.symm c2.symm
  have hBC : (∃ s : Fin ℓ, (spec ℓ s).1 = t.1 ∧ (spec ℓ s).2.2 = t.2.2) →
      (∃ s : Fin ℓ, (spec ℓ s).2.1 = t.2.1 ∧ (spec ℓ s).2.2 = t.2.2) → False := by
    rintro ⟨s1, b1, b2⟩ ⟨s2, c1, c2⟩
    have hk : e3 ℓ (s1 : ℕ) = e3 ℓ (s2 : ℕ) := congrArg Fin.val (b2.trans c2.symm)
    have hs : s1 = s2 := Fin.ext (he3 _ _ s1.isLt s2.isLt hk)
    subst hs
    exact hmem s1 b1.symm c1.symm c2.symm
  show subA ℓ t.1 t.2.1 + subB ℓ t.1 t.2.2 + subC ℓ t.2.1 t.2.2 ≤ 3
  unfold subA subB subC
  split_ifs <;> first
    | (norm_num; done)
    | (exfalso
       first
        | exact hAB (by assumption) (by assumption)
        | exact hAC (by assumption) (by assumption)
        | exact hBC (by assumption) (by assumption)
        | exact absurd (‹t.1 = t.2.2›.trans ‹t.2.1 = t.2.2›.symm) ‹¬ t.1 = t.2.1›
        | exact absurd (‹t.1 = t.2.1›.symm.trans ‹t.1 = t.2.2›) ‹¬ t.2.1 = t.2.2›)


end TriMarket.Pilot
