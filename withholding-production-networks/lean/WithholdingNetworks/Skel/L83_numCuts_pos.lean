import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.DefsDag

/-!
# Lemma L83: `numCuts_pos`

Group: dagcuts. Difficulty guess: easy. Uses: none.
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- At least one structural cut when `s ≠ t`.

**Proof hint.** `univ` is a cut: with every edge deleted, `ReachAvoid univ s t` forces `s = t` (`Relation.ReflTransGen.cases_head`). A minimal cut below it exists (`Finset.exists_minimal` on the nonempty set of cuts ordered by `⊂`, or strong induction on the card). -/
theorem numCuts_pos {E V : Type*} [Fintype E] [DecidableEq E] [DecidableEq V] (tl hd : E → V)
    (s t : V) (hst : s ≠ t) : 1 ≤ numCuts tl hd s t := by
  classical
  have hall : ∀ a b : V, Relation.ReflTransGen
      (fun a b => ∃ e : E, e ∉ (univ : Finset E) ∧ tl e = a ∧ hd e = b) a b → a = b := by
    intro a b h
    induction h with
    | refl => rfl
    | tail _ hbc ih =>
      obtain ⟨e, he, _⟩ := hbc
      exact absurd (mem_univ e) he
  have hcut : IsCut tl hd s t univ := fun h => hst (hall s t h)
  obtain ⟨C, hC, hmin⟩ := Finset.exists_min_image
    (univ.filter (fun C : Finset E => IsCut tl hd s t C)) Finset.card
    ⟨univ, Finset.mem_filter.mpr ⟨mem_univ _, hcut⟩⟩
  have hstruct : IsStructuralCut tl hd s t C := by
    refine ⟨(Finset.mem_filter.mp hC).2, fun C' hlt hcut' => ?_⟩
    have h1 := hmin C' (Finset.mem_filter.mpr ⟨mem_univ _, hcut'⟩)
    have h2 := Finset.card_lt_card hlt
    omega
  unfold numCuts
  exact Finset.card_pos.mpr ⟨C, Finset.mem_filter.mpr ⟨mem_univ _, hstruct⟩⟩

end Withholding.Skel
