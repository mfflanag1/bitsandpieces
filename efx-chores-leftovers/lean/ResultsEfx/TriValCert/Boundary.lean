/-
Obligation 4 of `efx2/results/CERTIFICATE_PLAN.md`: the boundary-continuity
lemma.

Chores-EFX at a fixed allocation is a finite conjunction of weak linear
inequalities in the ladder values, so the set of ladders at which a fixed
allocation is EFX is closed.  Since the certified allocation menu is finite,
the union over the menu of those closed sets is closed, and an interior
certificate on an open chamber therefore survives to every boundary point of
that chamber: this is exactly the "take a constant-allocation subsequence and
pass to the limit in weak inequalities" argument of
`TRIVAL_M7_M11_THEOREM.md`, with the subsequence replaced by the equivalent
closed-union statement.
-/
import ResultsEfx.TriValCert.Basic

namespace TriValCert

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

/--
Cost of a bundle when the ladder values are given by `p : Fin 3 → ℝ` and agent
`i` places chore `x` at level `lvl i x`.
-/
def ladderCost (lvl : Fin n → ι → Fin 3) (p : Fin 3 → ℝ) (i : Fin n) (S : Finset ι) : ℝ :=
  ∑ x ∈ S, p (lvl i x)

lemma continuous_ladderCost (lvl : Fin n → ι → Fin 3) (i : Fin n) (S : Finset ι) :
    Continuous fun p : Fin 3 → ℝ => ladderCost lvl p i S :=
  continuous_finsetSum _ fun x _ => continuous_apply (lvl i x)

/-- Chores-EFX of allocation `A` at the ladder `p`. -/
def IsEFXAt (lvl : Fin n → ι → Fin 3) (p : Fin 3 → ℝ) (A : ι → Fin n) : Prop :=
  ∀ i j : Fin n, ∀ g ∈ bundle A i,
    ladderCost lvl p i ((bundle A i).erase g) ≤ ladderCost lvl p i (bundle A j)

/-- The set of ladders at which a fixed allocation is EFX. -/
def efxLadders (lvl : Fin n → ι → Fin 3) (A : ι → Fin n) : Set (Fin 3 → ℝ) :=
  {p | IsEFXAt lvl p A}

/--
**Each EFX constraint is a weak inequality between continuous functions, so the
certified ladder set of a fixed allocation is closed.**
-/
theorem isClosed_efxLadders (lvl : Fin n → ι → Fin 3) (A : ι → Fin n) :
    IsClosed (efxLadders lvl A) := by
  have hrw : efxLadders lvl A =
      ⋂ i : Fin n, ⋂ j : Fin n, ⋂ g ∈ bundle A i,
        {p : Fin 3 → ℝ | ladderCost lvl p i ((bundle A i).erase g)
          ≤ ladderCost lvl p i (bundle A j)} := by
    ext p
    simp only [efxLadders, Set.mem_setOf_eq, Set.mem_iInter, IsEFXAt]
  rw [hrw]
  refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun g => ?_
  exact isClosed_iInter fun _ =>
    isClosed_le (continuous_ladderCost lvl i _) (continuous_ladderCost lvl i _)

/--
**Boundary continuity, single allocation.**  If one allocation is EFX at every
ladder of a set `T` — for instance throughout an open ratio chamber — then it is
still EFX at every limit ladder of `T`, where some of the weak EFX inequalities
may have become equalities.
-/
theorem isEFXAt_of_mem_closure {lvl : Fin n → ι → Fin 3} {A : ι → Fin n}
    {T : Set (Fin 3 → ℝ)} {p : Fin 3 → ℝ} (hT : ∀ q ∈ T, IsEFXAt lvl q A)
    (hp : p ∈ closure T) : IsEFXAt lvl p A :=
  (isClosed_efxLadders lvl A).closure_subset_iff.2 hT hp

/--
**Boundary continuity, finite menu.**  If every ladder of `T` is covered by some
allocation drawn from a fixed finite menu `M`, then every limit ladder of `T` is
covered by some allocation of `M` as well.

This is the form used by the headline theorem: `T` is an open ratio chamber,
`M` is the frozen 4,248-allocation menu, and `p` is a boundary ratio at which
one or more comparison lines vanish.
-/
theorem exists_isEFXAt_of_mem_closure {lvl : Fin n → ι → Fin 3}
    (M : Finset (ι → Fin n)) {T : Set (Fin 3 → ℝ)} {p : Fin 3 → ℝ}
    (hT : ∀ q ∈ T, ∃ A ∈ M, IsEFXAt lvl q A) (hp : p ∈ closure T) :
    ∃ A ∈ M, IsEFXAt lvl p A := by
  have hclosed : IsClosed (⋃ A ∈ M, efxLadders lvl A) :=
    M.finite_toSet.isClosed_biUnion fun A _ => isClosed_efxLadders lvl A
  have hsub : T ⊆ ⋃ A ∈ M, efxLadders lvl A := by
    intro q hq
    obtain ⟨A, hAM, hA⟩ := hT q hq
    exact Set.mem_biUnion hAM hA
  have := hclosed.closure_subset_iff.2 hsub hp
  simpa [efxLadders] using this

end TriValCert
