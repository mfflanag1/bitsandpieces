import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.DefsDag
import WithholdingNetworks.Skel.L81_structural_boundary

/-!
# Lemma L82: `numCuts_le`

Group: dagcuts. Difficulty guess: medium. Uses: `structural_boundary` (L81_structural_boundary).
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- At most `2^{|V|-2}` structural cuts: a structural cut is determined by its reachable set, which contains `s` and not `t`.

**Proof hint.** Map `C ↦ X_C = univ.filter (ReachAvoid C s ·)` (classical decidability). By `structural_boundary`, `C` is determined by `X_C` (if `X_C = X_{C'}` then `e ∈ C ↔ e ∈ C'`), so the map is injective on structural cuts (`Finset.card_le_card_of_injOn`). Its image lies in the sets containing `s` and not `t` (`ReflTransGen.refl`; `t ∉ X_C` as `C` is a cut), which are `2^{|V|-2}` many (`insert s` of subsets of `univ \ {s,t}`; `Finset.card_powerset`). -/
theorem numCuts_le {E V : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (tl hd : E → V) (s t : V) (hst : s ≠ t) : numCuts tl hd s t ≤ 2 ^ (Fintype.card V - 2) := by
  classical
  unfold numCuts
  set f : Finset E → Finset V := fun C => (univ.filter (fun v => ReachAvoid tl hd C s v)).erase s
    with hfdef
  have hmaps : ∀ C : Finset E, IsStructuralCut tl hd s t C → f C ∈ (univ \ {s, t}).powerset := by
    intro C hC
    rw [Finset.mem_powerset]
    intro x hx
    rw [hfdef, Finset.mem_erase, Finset.mem_filter] at hx
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨hx.1, fun ht => hC.1 ?_⟩
    rw [← ht]
    exact hx.2.2
  have hinj : Set.InjOn f (univ.filter (fun C : Finset E => IsStructuralCut tl hd s t C) : Set (Finset E)) := by
    intro C1 hC1 C2 hC2 heq
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_univ, true_and] at hC1 hC2
    have hX : ∀ v, ReachAvoid tl hd C1 s v ↔ ReachAvoid tl hd C2 s v := by
      intro v
      by_cases hv : v = s
      · subst hv
        exact ⟨fun _ => Relation.ReflTransGen.refl, fun _ => Relation.ReflTransGen.refl⟩
      · have h : v ∈ f C1 ↔ v ∈ f C2 := by rw [heq]
        rw [hfdef] at h
        simpa [Finset.mem_erase, Finset.mem_filter, hv] using h
    apply Finset.ext
    intro e
    rw [structural_boundary tl hd s t C1 hC1 e, structural_boundary tl hd s t C2 hC2 e]
    simp only [hX]
  calc (univ.filter (fun C : Finset E => IsStructuralCut tl hd s t C)).card
      ≤ ((univ \ {s, t}).powerset).card := by
        refine Finset.card_le_card_of_injOn f ?_ hinj
        intro C hC
        exact hmaps C (Finset.mem_filter.1 hC).2
    _ = 2 ^ (Fintype.card V - 2) := by
        rw [Finset.card_powerset, Finset.card_univ_diff, Finset.card_pair hst]

end Withholding.Skel
