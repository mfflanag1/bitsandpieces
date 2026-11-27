import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.DefsDag
import WithholdingNetworks.Skel.L84_reach_chain
import WithholdingNetworks.Skel.L85_reach_module

/-!
# Lemma L86: `structural_series`

Group: dagcuts. Difficulty guess: hard. Uses: `reach_chain` (L84_reach_chain), `reach_module` (L85_reach_module).
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

private lemma sp_mem {k m R : ℕ} (C : Finset (DE k m R)) (i : Fin k) (f : DE 1 m R) :
    f ∈ modPart C i ↔ ((i, f.2) : DE k m R) ∈ C := by
  obtain ⟨j, me⟩ := f
  have hj : j = 0 := Subsingleton.elim _ _
  subst hj
  simp [modPart]

private lemma sp_cut {k m R : ℕ} (C : Finset (DE k m R)) :
    IsCut dtl dhd dsrc dsnk C ↔
      ∃ i : Fin k, IsCut (dtl (k := 1) (m := m) (R := R)) dhd dsrc dsnk (modPart C i) := by
  unfold IsCut
  rw [reach_chain C]
  simp only [reach_module, not_forall]

/-- A structural cut of the series network lies in one module and is a structural cut of that module (paper l. 2130–2133).

**Proof hint.** By `reach_chain` and `reach_module`, `C` is a cut iff `modPart C i` is a cut of the module for some `i`. (→) For such `i`, the edges of `C` in module `i` already form a cut, so minimality forces `C ⊆` module `i`; minimality transfers through the injective map `e ↦ (i, e)`. (←) If `C ⊆` module `i` and `modPart C i` is structural, every proper subset of `C` is a proper subset in module `i` and the other modules are untouched, so it is not a cut. -/
theorem structural_series {k m R : ℕ} (C : Finset (DE k m R)) :
    IsStructuralCut dtl dhd dsrc dsnk C ↔
      ∃ i : Fin k, (∀ e ∈ C, e.1 = i) ∧
        IsStructuralCut (dtl (k := 1) (m := m) (R := R)) dhd dsrc dsnk (modPart C i) := by
  constructor
  · rintro ⟨hcut, hmin⟩
    obtain ⟨i0, hi0⟩ := (sp_cut C).1 hcut
    have hall : ∀ e ∈ C, e.1 = i0 := by
      intro e he
      by_contra hne
      apply hmin (C.erase e) (Finset.erase_ssubset he)
      rw [sp_cut]
      refine ⟨i0, ?_⟩
      have heq : modPart (C.erase e) i0 = modPart C i0 := by
        ext f
        rw [sp_mem, sp_mem, Finset.mem_erase]
        constructor
        · exact fun h => h.2
        · intro h
          refine ⟨?_, h⟩
          intro he'
          exact hne (by rw [← he'])
      rw [heq]
      exact hi0
    refine ⟨i0, hall, hi0, ?_⟩
    intro C'' hlt hcutC''
    obtain ⟨f, hfmod, hfnot⟩ := Finset.exists_of_ssubset hlt
    have hfC : ((i0, f.2) : DE k m R) ∈ C := (sp_mem C i0 f).1 hfmod
    have hf0 : f = ((0 : Fin 1), f.2) := Prod.ext (Subsingleton.elim _ _) rfl
    obtain ⟨D, hDmem⟩ : ∃ D : Finset (DE k m R),
        ∀ e, e ∈ D ↔ e ∈ C ∧ ((0 : Fin 1), e.2) ∈ C'' :=
      ⟨C.filter (fun e => ((0 : Fin 1), e.2) ∈ C''), fun e => by simp [Finset.mem_filter]⟩
    have hDC : D ⊂ C := by
      refine (Finset.ssubset_iff_of_subset (fun e he => ((hDmem e).1 he).1)).2 ⟨(i0, f.2), hfC, ?_⟩
      intro h
      apply hfnot
      rw [hf0]
      exact ((hDmem _).1 h).2
    have hmod : modPart D i0 = C'' := by
      ext g
      rw [sp_mem, hDmem]
      constructor
      · rintro ⟨_, h⟩
        have hg0 : g = ((0 : Fin 1), g.2) := Prod.ext (Subsingleton.elim _ _) rfl
        rw [hg0]
        exact h
      · intro hg
        have hgmod : g ∈ modPart C i0 := hlt.subset hg
        have hg0 : g = ((0 : Fin 1), g.2) := Prod.ext (Subsingleton.elim _ _) rfl
        refine ⟨(sp_mem C i0 g).1 hgmod, ?_⟩
        show ((0 : Fin 1), g.2) ∈ C''
        rw [← hg0]
        exact hg
    exact hmin D hDC ((sp_cut D).2 ⟨i0, by rw [hmod]; exact hcutC''⟩)
  · rintro ⟨i, hall, hstruct⟩
    refine ⟨(sp_cut C).2 ⟨i, hstruct.1⟩, ?_⟩
    intro C' hlt hcutC'
    have hC'sub : C' ⊆ C := hlt.subset
    obtain ⟨e, heC, heC'⟩ := Finset.exists_of_ssubset hlt
    have hei : e.1 = i := hall e heC
    have hep : ((i, e.2) : DE k m R) = e := Prod.ext hei.symm rfl
    have hx : ((0 : Fin 1), e.2) ∈ modPart C i := (sp_mem C i _).2 (by rw [hep]; exact heC)
    obtain ⟨j, hj⟩ := (sp_cut C').1 hcutC'
    have hss : modPart C' j ⊂ modPart C i := by
      by_cases hji : j = i
      · have hsub : modPart C' j ⊆ modPart C i := fun f hf => by
          have h1 := hC'sub ((sp_mem C' j f).1 hf)
          rw [hji] at h1
          exact (sp_mem C i f).2 h1
        refine (Finset.ssubset_iff_of_subset hsub).2 ⟨_, hx, ?_⟩
        intro hfx
        apply heC'
        have h2 : ((j, e.2) : DE k m R) = e := Prod.ext (hji.trans hei.symm) rfl
        rw [← h2]
        exact (sp_mem C' j _).1 hfx
      · have hempty : modPart C' j = ∅ := by
          ext f
          simp only [Finset.notMem_empty, iff_false]
          intro hf
          exact hji (hall _ (hC'sub ((sp_mem C' j f).1 hf)))
        rw [hempty]
        exact Finset.empty_ssubset.2 ⟨_, hx⟩
    exact hstruct.2 (modPart C' j) hss hj

end Withholding.Skel
