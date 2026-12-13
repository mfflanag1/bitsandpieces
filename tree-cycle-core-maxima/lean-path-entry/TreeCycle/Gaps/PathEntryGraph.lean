import TreeCycle.Gaps.PathEntryAll

open scoped BigOperators
namespace TriMarket.Gaps.PathEntry
open Finset
set_option linter.unusedSectionVars false
variable {J : Type*} [Fintype J] [DecidableEq J] {m : ℕ}

def orderedPathGraph (m : ℕ) : SimpleGraph (Fin (m+1)) where
  Adj u v := u.val+1=v.val ∨ v.val+1=u.val
  symm := ⟨fun {_ _} h => h.symm⟩
  loopless := ⟨by intro u h; rcases h with h|h <;> omega⟩

def pathWeights (M : GMarket (Fin (m+1)) J) (i : Fin m) (a b : J) : ℝ :=
  M.A i.castSucc i.succ a b + M.A i.succ i.castSucc b a

private theorem sum_forward_adj (f : Fin (m+1) → Fin (m+1) → ℝ) :
    (∑ u, ∑ v, if u.val+1=v.val then f u v else 0) =
      ∑ i : Fin m, f i.castSucc i.succ := by
  classical
  rw [Fin.sum_univ_castSucc]
  have hLast : (∑ v, if (Fin.last m).val+1=v.val then f (Fin.last m) v else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro v _
    apply if_neg
    have := v.isLt
    simp only [Fin.val_last]
    omega
  rw [hLast, add_zero]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i.succ]
  · simp
  · intro v _ hv
    exact if_neg (fun eq => hv (Fin.ext eq.symm))
  · simp

/-- The standard graph-support premise induces precisely the paper's
nonnegative adjacent pair matrices. Both directed storage orientations are
included, and explicit zero matrices are allowed. -/
theorem pathMarket_worth (M : GMarket (Fin (m+1)) J)
    (hM : M.OnGraph (orderedPathGraph m)) (t : Fin (m+1) → J) :
    M.worth t = pathWorth (pathWeights M) t := by
  classical
  let f : Fin (m+1) → Fin (m+1) → ℝ := fun u v => M.A u v (t u) (t v)
  have he (u v : Fin (m+1)) : f u v =
      ((if u.val+1=v.val then f u v else 0) +
      (if v.val+1=u.val then f u v else 0)) := by
    by_cases hl : u.val+1=v.val
    · have hr : ¬ v.val+1=u.val := by omega
      simp [hl, hr]
    · by_cases hr : v.val+1=u.val
      · simp [hl,hr]
      · have h0 : f u v = 0 := by
          by_contra hn
          have hs := hM.1 u v (t u) (t v) hn
          exact hs.elim hl hr
        simp [hl,hr,h0]
  change (∑ u, ∑ v, f u v) = _
  let fl : Fin (m+1) → Fin (m+1) → ℝ := fun u v => if u.val+1=v.val then f u v else 0
  let fr : Fin (m+1) → Fin (m+1) → ℝ := fun u v => if v.val+1=u.val then f u v else 0
  have heq : (∑ u, ∑ v, f u v) = (∑ u, ∑ v, (fl u v + fr u v)) :=
    Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => he u v))
  rw [heq]
  simp only [Finset.sum_add_distrib]
  dsimp only [fl,fr]
  rw [sum_forward_adj f, Finset.sum_comm (f := fun u v => if v.val+1=u.val then f u v else 0)]
  rw [sum_forward_adj (fun u v => f v u)]
  simp only [pathWorth,pathWeights, Finset.sum_add_distrib]
  rfl

/-- Path protected entry for the repository's actual graph market and core
definitions, for every prescribed old subgame core and any entrant sector. -/
theorem protected_entry_on_path (M : GMarket (Fin (m+1)) J)
    (hM : M.OnGraph (orderedPathGraph m)) (d : Fin (m+1)) :
    ProtectedEntryAt M d :=
  path_entry_any_sector M (pathWeights M)
    (fun _ _ _ => add_nonneg (hM.2 _ _ _ _) (hM.2 _ _ _ _))
    (pathMarket_worth M hM) d

theorem protected_entry_on_path_coalitional (M : GMarket (Fin (m+1)) J)
    (hM : M.OnGraph (orderedPathGraph m)) (d : Fin (m+1)) (e : J)
    (z : Fin (m+1) × J → ℝ)
    (hvalue : ∑ x ∈ oldCoalition d e, z x = M.v (oldCoalition d e))
    (hcoal : ∀ T ⊆ oldCoalition d e, M.v T ≤ ∑ x ∈ T, z x) :
    ∃ y ∈ M.core, y (d,e) = M.v univ - M.v (oldCoalition d e) ∧
      ∀ x, x.1 ≠ d → z x ≤ y x :=
  protected_entry_on_path M hM d e z ((teamCore_subgame_iff M _ z).mpr ⟨hvalue,hcoal⟩)

end TriMarket.Gaps.PathEntry
#print axioms TriMarket.Gaps.PathEntry.protected_entry_on_path_coalitional
