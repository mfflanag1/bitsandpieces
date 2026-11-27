import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.DefsDag

/-!
# Lemma L81: `structural_boundary`

Group: dagcuts. Difficulty guess: medium. Uses: none.
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- A structural cut is the set of edges leaving the set of vertices reachable from the source after its deletion (paper l. 2128–2130).

**Proof hint.** Let `X = {v | ReachAvoid C s v}`. (⊇) an edge `e ∉ C` with `tl e ∈ X` has `hd e ∈ X` (`Relation.ReflTransGen.tail`), so an edge leaving `X` is in `C`. The edge set `C' = {e | tl e ∈ X ∧ hd e ∉ X}` is a cut: a path from `s` avoiding `C'` stays in `X` (induction on `ReflTransGen`, using `ReachAvoid C`), and `t ∉ X` (`C` is a cut). `C' ⊆ C` and minimality give `C' = C`. -/
theorem structural_boundary {E V : Type*} [Fintype E] [DecidableEq E] [DecidableEq V] (tl hd : E → V)
    (s t : V) (C : Finset E) (hC : IsStructuralCut tl hd s t C) (e : E) :
    e ∈ C ↔ (ReachAvoid tl hd C s (tl e) ∧ ¬ ReachAvoid tl hd C s (hd e)) := by
  classical
  set D : Finset E := univ.filter
    (fun e' => ReachAvoid tl hd C s (tl e') ∧ ¬ ReachAvoid tl hd C s (hd e')) with hDdef
  have hDC : D ⊆ C := by
    intro e' he
    rw [hDdef, mem_filter] at he
    by_contra hnC
    exact he.2.2 (Relation.ReflTransGen.tail he.2.1 ⟨e', hnC, rfl, rfl⟩)
  have hcut : IsCut tl hd s t D := by
    intro hreach
    unfold ReachAvoid at hreach
    have key : ∀ v, Relation.ReflTransGen (fun a b => ∃ e', e' ∉ D ∧ tl e' = a ∧ hd e' = b) s v →
        ReachAvoid tl hd C s v := by
      intro v hv
      induction hv with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        obtain ⟨e', hnD, h1, h2⟩ := hstep
        subst h1
        subst h2
        by_contra hX
        have hmem : e' ∈ D := by
          rw [hDdef]; exact mem_filter.2 ⟨mem_univ _, ih, hX⟩
        exact hnD hmem
    exact hC.1 (key t hreach)
  have hDeq : D = C := by
    by_contra hne
    exact hC.2 D (Finset.ssubset_iff_subset_ne.2 ⟨hDC, hne⟩) hcut
  constructor
  · intro he
    have hmem : e ∈ D := by rw [hDeq]; exact he
    rw [hDdef, mem_filter] at hmem
    exact hmem.2
  · intro h
    have hmem : e ∈ D := by rw [hDdef]; exact mem_filter.2 ⟨mem_univ _, h⟩
    rw [hDeq] at hmem
    exact hmem

end Withholding.Skel
