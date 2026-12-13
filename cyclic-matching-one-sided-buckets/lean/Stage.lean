import TopCycle

open Function
namespace CyclicBuckets
noncomputable section
variable {d : ℕ} {Agent : Type*} [Fintype Agent] [DecidableEq Agent]

/-- One stage of the cycle cut: a positive list of balanced tuples, disjoint
on every side, in which each nonclosing arc is a residual top choice. -/
structure Stage (rank : Fin (d+1) → Agent → Agent → ℕ)
    (active : Fin (d+1) → Finset Agent) where
  blocks : ℕ
  nonempty : 0 < blocks
  person : Fin blocks → Fin (d+1) → Agent
  in_active : ∀ b s, person b s ∈ active s
  injective_side : ∀ s, Function.Injective fun b => person b s
  top_nonclosing : ∀ b (s : Fin d) (y : Agent), y ∈ active s.succ →
    rank s.castSucc (person b s.castSucc) (person b s.succ) ≤ rank s.castSucc (person b s.castSucc) y
  first_comes_from_top_closer : ∀ b, ∃ a ∈ active (Fin.last d),
    ∀ y ∈ active (First d),
      rank (Fin.last d) a (person b (First d)) ≤ rank (Fin.last d) a y
  top_closing_if_one : blocks = 1 → ∀ b (y : Agent), y ∈ active (First d) →
    rank (Fin.last d) (person b (Fin.last d)) (person b (First d)) ≤
      rank (Fin.last d) (person b (Fin.last d)) y

omit [DecidableEq Agent] in
theorem cycle_starting_on_first_side (rank : Fin (d+1) → Agent → Agent → ℕ)
    (active : Fin (d+1) → Finset Agent) (h : ∀ s,(active s).Nonempty) :
    let f := bestSuccessor rank active h
    ∃ x : ResidualVertex active, x.val.1 = First d ∧ ∃ b : ℕ, 0 < b ∧
      Function.IsPeriodicPt f (b*(d+1)) x ∧
      Function.Injective (fun i : Fin (b*(d+1)) => (f^[i.val]) x) := by
  let f := bestSuccessor rank active h
  let start : ResidualVertex active := ⟨(First d,(h (First d)).choose),(h (First d)).choose_spec⟩
  obtain ⟨x,p,hp,hP⟩ := finite_map_has_positive_period f start
  have hx : x ∈ Function.periodicPts f := Function.mk_mem_periodicPts hp hP
  let s := x.val.1.val
  let x₀ := (f^[d+1-s]) x
  have hz : x₀.val.1 = First d := by
    apply Fin.ext
    have he := phase_iterate active f (bestSuccessor_next_side rank active h) x (d+1-s)
    change x₀.val.1.val = (s+(d+1-s))%(d+1) at he
    rw [he,Nat.add_sub_of_le x.val.1.isLt.le,Nat.mod_self]
    rfl
  let k := Function.minimalPeriod f x₀
  have hK : k = Function.minimalPeriod f x :=
    Function.minimalPeriod_apply_iterate hx _
  have hk : 0 < k := hK.symm ▸ hP.minimalPeriod_pos hp
  have hkP : Function.IsPeriodicPt f k x₀ := Function.isPeriodicPt_minimalPeriod _ _
  obtain ⟨b,hb⟩ := periodic_side_multiple active f (bestSuccessor_next_side rank active h) x₀ k hkP
  have hb' : k = b*(d+1) := by rw [hb,mul_comm]
  have hB : 0 < b := by
    by_contra! h
    rw [hb',show b=0 by omega,zero_mul] at hk
    exact (Nat.lt_irrefl _) hk
  refine ⟨x₀,hz,b,hB,hb' ▸ hkP,?_⟩
  intro i j hij
  apply Fin.ext
  exact Function.iterate_injOn_Iio_minimalPeriod
    (Set.mem_Iio.mpr (by simpa [← hb'] using i.isLt))
    (Set.mem_Iio.mpr (by simpa [← hb'] using j.isLt)) hij

theorem nextSide_eq_first_implies_last {d : ℕ} (s : Fin (d+1))
    (h : nextSide s = First d) : s = Fin.last d := by
  apply Fin.ext
  have he := congrArg Fin.val h
  change (s.val+1)%(d+1) = 0 at he
  have hL : s.val ≤ d := Nat.le_of_lt_succ s.isLt
  by_contra! hne
  have hlt : s.val+1 < d+1 := by
    change s.val ≠ d at hne
    omega
  rw [Nat.mod_eq_of_lt hlt] at he
  omega

omit [DecidableEq Agent] in
/-- Construct the tuples for one round from a residual top-choice cycle. The
block starts at side zero and cuts the last-side to first-side edge. -/
theorem exists_residual_stage (rank : Fin (d+1) → Agent → Agent → ℕ)
    (active : Fin (d+1) → Finset Agent) (h : ∀ s,(active s).Nonempty) :
    Nonempty (Stage rank active) := by
  let f := bestSuccessor rank active h
  obtain ⟨x,hSide,b,hb,hCycle,hInj⟩ := cycle_starting_on_first_side rank active h
  have hD : 0 < d+1 := Nat.zero_lt_succ _
  let orbit (j : Fin b) (s : Fin (d+1)) : ResidualVertex active :=
    (f^[j.val*(d+1)+s.val]) x
  have phase (j : Fin b) (s : Fin (d+1)) : (orbit j s).val.1 = s := by
    apply Fin.ext
    have he := phase_iterate active f (bestSuccessor_next_side rank active h)
      x (j.val*(d+1)+s.val)
    change (orbit j s).val.1.val = _ at he
    rw [he,hSide]
    change (0+(j.val*(d+1)+s.val))%(d+1) = s.val
    rw [zero_add,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt s.isLt]
  have hArc (j : Fin b) (s : Fin d) : f (orbit j s.castSucc) = orbit j s.succ := by
    unfold orbit
    exact (Function.iterate_succ_apply' f (j.val*(d+1)+s.val) x).symm
  have hBound (j : Fin b) (s : Fin (d+1)) : j.val*(d+1)+s.val < b*(d+1) := by
    have hj := Nat.mul_le_mul_right (d+1) (Nat.succ_le_of_lt j.isLt)
    rw [Nat.succ_mul] at hj
    have hs := s.isLt
    omega
  refine ⟨⟨b,hb,fun j s => (orbit j s).val.2,?_,?_,?_,?_,?_⟩⟩
  · intro j s
    simpa only [phase j s] using (orbit j s).property
  · intro s j j' hh
    have hOrb : orbit j s = orbit j' s := Subtype.ext (Prod.ext
      ((phase j s).trans (phase j' s).symm) hh)
    have hIdx := congrArg Fin.val ((@hInj ⟨j.val*(d+1)+s.val,hBound j s⟩ ⟨j'.val*(d+1)+s.val,hBound j' s⟩ hOrb))
    apply Fin.ext
    exact Nat.eq_of_mul_eq_mul_right hD (Nat.add_right_cancel hIdx)
  · intro j s y hy
    have hh := bestSuccessor_minimal rank active h (orbit j s.castSucc) y
    change _ → rank _ _ (f (orbit j s.castSucc)).val.2 ≤ _ at hh
    rw [phase j s.castSucc,hArc j s] at hh
    apply hh
    have hs : nextSide s.castSucc = s.succ := Fin.ext (Nat.mod_eq_of_lt s.succ.isLt)
    simpa only [hs] using hy
  · intro j
    let z := j.val*(d+1)
    let prev := if z=0 then b*(d+1)-1 else z-1
    let a := (f^[prev]) x
    have hPred : f a = orbit j (First d) := by
      unfold a orbit
      change f ((f^[prev]) x) = (f^[z]) x
      rw [← show (f^[prev+1]) x = f ((f^[prev]) x) from Function.iterate_succ_apply' f prev x]
      by_cases hz : z=0
      · have hh : 0 < b*(d+1) := Nat.mul_pos hb hD
        have he : prev+1 = b*(d+1) := by simp [prev,hz]; omega
        rw [he,hz]
        exact hCycle
      · have he : prev+1 = z := by simp [prev,hz]; omega
        rw [he]
    have hside : a.val.1 = Fin.last d := by
      have hNext : nextSide a.val.1 = First d := by
        rw [← bestSuccessor_next_side rank active h a]
        change (f a).val.1 = _
        rw [hPred,phase]
      exact nextSide_eq_first_implies_last _ hNext
    refine ⟨a.val.2, hside ▸ a.property,?_⟩
    intro y hy
    have hh := bestSuccessor_minimal rank active h a y
    change _ → rank _ _ (f a).val.2 ≤ _ at hh
    rw [hside,hPred] at hh
    apply hh
    simpa [nextSide,First] using hy
  · intro hb1 j y hy
    have hj : j.val = 0 := by have hh := j.isLt; omega
    have hArcLast : f (orbit j (Fin.last d)) = orbit j (First d) := by
      unfold orbit
      simp only [hj,zero_mul,zero_add]
      change f ((f^[d]) x) = (f^[0]) x
      calc
        _ = (f^[d+1]) x := (Function.iterate_succ_apply' f d x).symm
        _ = x := by
          change (f^[b*(d+1)]) x = x at hCycle
          rwa [hb1,one_mul] at hCycle
        _ = _ := rfl
    have hh := bestSuccessor_minimal rank active h (orbit j (Fin.last d)) y
    change _ → rank _ _ (f (orbit j (Fin.last d))).val.2 ≤ _ at hh
    rw [phase j (Fin.last d),hArcLast] at hh
    apply hh
    simpa [nextSide,First] using hy


def Stage.removed {rank : Fin (d+1) → Agent → Agent → ℕ}
    {active : Fin (d+1) → Finset Agent} (stage : Stage rank active) (s : Fin (d+1)) : Finset Agent :=
  Finset.univ.image fun b => stage.person b s

theorem Stage.removed_subset {rank : Fin (d+1) → Agent → Agent → ℕ}
    {active : Fin (d+1) → Finset Agent} (stage : Stage rank active) (s : Fin (d+1)) :
    stage.removed s ⊆ active s := by
  intro a ha
  obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp ha
  exact stage.in_active b s

theorem Stage.removed_card {rank : Fin (d+1) → Agent → Agent → ℕ}
    {active : Fin (d+1) → Finset Agent} (stage : Stage rank active) (s : Fin (d+1)) :
    (stage.removed s).card = stage.blocks := by
  unfold removed
  rw [Finset.card_image_of_injective _ (stage.injective_side s),Finset.card_univ,Fintype.card_fin]

theorem Stage.residual_card {rank : Fin (d+1) → Agent → Agent → ℕ}
    {active : Fin (d+1) → Finset Agent} (stage : Stage rank active) (s : Fin (d+1)) :
    (active s \ stage.removed s).card = (active s).card-stage.blocks := by
  rw [Finset.card_sdiff_of_subset (stage.removed_subset s),stage.removed_card]

omit [DecidableEq Agent] in
theorem Stage.earliest_bucket {rank : Fin (d+1) → Agent → Agent → ℕ}
    {active : Fin (d+1) → Finset Agent} (stage : Stage rank active)
    (bucket : Agent → ℕ)
    (hPriority : ∀ a b c, bucket b < bucket c → rank (Fin.last d) a b < rank (Fin.last d) a c)
    (b : Fin stage.blocks) (y : Agent) (hy : y ∈ active (First d)) :
    bucket (stage.person b (First d)) ≤ bucket y := by
  obtain ⟨a,_,h⟩ := stage.first_comes_from_top_closer b
  by_contra! hLater
  exact (not_lt_of_ge (h y hy)) (hPriority a y _ hLater)

end
end CyclicBuckets

#print axioms CyclicBuckets.cycle_starting_on_first_side
#print axioms CyclicBuckets.exists_residual_stage

#print axioms CyclicBuckets.Stage.residual_card
#print axioms CyclicBuckets.Stage.earliest_bucket
