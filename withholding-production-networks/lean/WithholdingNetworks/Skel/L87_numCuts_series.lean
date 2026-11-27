import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.DefsDag
import WithholdingNetworks.Skel.L86_structural_series

/-!
# Lemma L87: `numCuts_series`

Group: dagcuts. Difficulty guess: medium. Uses: `structural_series` (L86_structural_series).
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

private lemma nc_mem {k m R : ℕ} (C : Finset (DE k m R)) (i : Fin k) (f : DE 1 m R) :
    f ∈ modPart C i ↔ ((i, f.2) : DE k m R) ∈ C := by
  obtain ⟨j, me⟩ := f
  have hj : j = 0 := Subsingleton.elim _ _
  subst hj
  simp [modPart]

private lemma nc_fg_inj {k m R : ℕ} (i : Fin k) :
    Function.Injective (fun f : DE 1 m R => ((i, f.2) : DE k m R)) := by
  intro a b h
  have h2 : a.2 = b.2 := (Prod.mk.inj h).2
  exact Prod.ext (Subsingleton.elim _ _) h2

private lemma nc_image_modPart {k m R : ℕ} (C : Finset (DE k m R)) (i : Fin k)
    (hall : ∀ e ∈ C, e.1 = i) :
    (modPart C i).image (fun f : DE 1 m R => ((i, f.2) : DE k m R)) = C := by
  ext e
  rw [Finset.mem_image]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact (nc_mem C i f).1 hf
  · intro he
    have hep : ((i, e.2) : DE k m R) = e := Prod.ext (hall e he).symm rfl
    refine ⟨((0 : Fin 1), e.2), (nc_mem C i _).2 ?_, ?_⟩
    · show ((i, e.2) : DE k m R) ∈ C
      rw [hep]
      exact he
    · show ((i, e.2) : DE k m R) = e
      exact hep

private lemma nc_modPart_image {k m R : ℕ} (i : Fin k) (D : Finset (DE 1 m R)) :
    modPart (D.image (fun f : DE 1 m R => ((i, f.2) : DE k m R))) i = D := by
  ext f
  rw [nc_mem, Finset.mem_image]
  constructor
  · rintro ⟨h, hh, heq⟩
    have h2 : h.2 = f.2 := (Prod.mk.inj heq).2
    have hhf : h = f := Prod.ext (Subsingleton.elim _ _) h2
    rw [← hhf]
    exact hh
  · intro hf
    exact ⟨f, hf, rfl⟩

private lemma nc_small_path {m R : ℕ} (hm : 0 < m) (hR : 0 < R) :
    ReachAvoid (dtl (k := 1) (m := m) (R := R)) dhd (∅ : Finset (DE 1 m R)) dsrc dsnk := by
  unfold ReachAvoid
  have hσ : (⟨0, hR⟩ : Fin R) = ⟨0, hR⟩ := rfl
  have hj : (⟨0, hm⟩ : Fin m) = ⟨0, hm⟩ := rfl
  refine Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail
    (Relation.ReflTransGen.tail (Relation.ReflTransGen.single
      ⟨((0 : Fin 1), ME.sl ⟨0, hR⟩), Finset.notMem_empty _, rfl, rfl⟩)
      ⟨((0 : Fin 1), ME.lu ⟨0, hR⟩ ⟨0, hm⟩), Finset.notMem_empty _, rfl, rfl⟩)
      ⟨((0 : Fin 1), ME.uv ⟨0, hm⟩), Finset.notMem_empty _, rfl, rfl⟩)
      ⟨((0 : Fin 1), ME.vr ⟨0, hm⟩ ⟨0, hR⟩), Finset.notMem_empty _, rfl, rfl⟩)
      ⟨((0 : Fin 1), ME.rs ⟨0, hR⟩), Finset.notMem_empty _, rfl, rfl⟩

private lemma nc_struct_nonempty {m R : ℕ} (hm : 0 < m) (hR : 0 < R) (D : Finset (DE 1 m R))
    (hD : IsStructuralCut (dtl (k := 1) (m := m) (R := R)) dhd dsrc dsnk D) : D.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro h
  subst h
  exact hD.1 (nc_small_path hm hR)

/-- `K = k χ_{m,R}`: the structural cuts of the series network are the structural cuts of the `k` modules (paper l. 2133).

**Proof hint.** Biject `Fin k × {structural cuts of one module}` with the structural cuts of the series network by `(i, C₁) ↦ C₁.image (fun e => (i, e.2))` (`Finset.card_bij`/`Finset.card_sigma`); `structural_series` gives that the map lands in and covers the structural cuts; injectivity: the module index is recovered from any edge (a structural cut is nonempty when `s ≠ t`), and `modPart (image ..) i = C₁`. -/
theorem numCuts_series {k m R : ℕ} (hm : 0 < m) (hR : 0 < R) :
    numCuts (dtl (k := k) (m := m) (R := R)) dhd dsrc dsnk =
      k * numCuts (dtl (k := 1) (m := m) (R := R)) dhd dsrc dsnk := by
  classical
  unfold numCuts
  set T : Finset (Finset (DE 1 m R)) := univ.filter
    (fun D => IsStructuralCut (dtl (k := 1) (m := m) (R := R)) dhd dsrc dsnk D) with hT
  have hTmem : ∀ D, D ∈ T ↔ IsStructuralCut (dtl (k := 1) (m := m) (R := R)) dhd dsrc dsnk D := by
    intro D
    simp [hT]
  have hfam : ∀ (i : Fin k) (x : Finset (DE k m R)), x ∈ T.image
      (fun D => D.image (fun f : DE 1 m R => ((i, f.2) : DE k m R))) →
      (∀ e ∈ x, e.1 = i) ∧ x.Nonempty := by
    intro i x hx
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨f, hf⟩ := nc_struct_nonempty hm hR D ((hTmem D).1 hD)
    refine ⟨?_, ⟨(i, f.2), Finset.mem_image.2 ⟨f, hf, rfl⟩⟩⟩
    intro e he
    obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 he
    rfl
  have hS : (univ.filter (fun C : Finset (DE k m R) =>
      IsStructuralCut (dtl (k := k) (m := m) (R := R)) dhd dsrc dsnk C)) =
      (univ : Finset (Fin k)).biUnion (fun i => T.image
        (fun D => D.image (fun f : DE 1 m R => ((i, f.2) : DE k m R)))) := by
    ext C
    rw [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨-, hC⟩
      obtain ⟨i, hall, hs⟩ := (structural_series C).1 hC
      refine ⟨i, Finset.mem_univ _, ?_⟩
      rw [Finset.mem_image]
      exact ⟨modPart C i, (hTmem _).2 hs, nc_image_modPart C i hall⟩
    · rintro ⟨i, -, hx⟩
      rw [Finset.mem_image] at hx
      obtain ⟨D, hD, rfl⟩ := hx
      refine ⟨Finset.mem_univ _, ?_⟩
      refine (structural_series _).2 ⟨i, ?_, ?_⟩
      · intro e he
        obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 he
        rfl
      · rw [nc_modPart_image]
        exact (hTmem D).1 hD
  have hdisj : ∀ i ∈ (univ : Finset (Fin k)), ∀ j ∈ (univ : Finset (Fin k)), i ≠ j →
      Disjoint (T.image (fun D => D.image (fun f : DE 1 m R => ((i, f.2) : DE k m R))))
        (T.image (fun D => D.image (fun f : DE 1 m R => ((j, f.2) : DE k m R)))) := by
    intro i _ j _ hij
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨hxi, ⟨e, he⟩⟩ := hfam i x hx
    have hxj := (hfam j x hy).1 e he
    exact hij ((hxi e he).symm.trans hxj)
  rw [hS, Finset.card_biUnion hdisj]
  rw [Finset.sum_congr rfl (fun i _ => Finset.card_image_of_injective T
    (Finset.image_injective (nc_fg_inj i)))]
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]

end Withholding.Skel
