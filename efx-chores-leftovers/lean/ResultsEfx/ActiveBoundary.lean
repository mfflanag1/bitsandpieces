import Std

/-! Integer counting step for an active EFX comparison.
    `source` is the own bundle after deleting one chore; `target` is its tight
    rival. The list contains the other n-2 bundles. All counts use one observer.
    Costs have been scaled from (1,p/q) to (q,p). -/
namespace EFXBoundary

structure Counts where
  cheap : Nat
  expensive : Nat

def size (s : Counts) := s.cheap + s.expensive
def cost (p q : Nat) (s : Counts) := q * s.cheap + p * s.expensive
def totalSize (rest : List Counts) := (rest.map size).sum

private theorem mass_of_tie {p q : Nat} {x y : Counts}
    (positive : 0 < p) (cop : Nat.Coprime p q)
    (tie : cost p q x = cost p q y) (slope : x.expensive < y.expensive) :
    p + q ≤ size x + size y ∧ p*q ≤ cost p q x := by
  have ltCheap : y.cheap < x.cheap := by
    apply Classical.byContradiction
    intro h
    have hc := Nat.mul_le_mul_left q (by omega : x.cheap ≤ y.cheap)
    have hg := Nat.mul_lt_mul_of_pos_left slope positive
    unfold cost at tie
    omega
  let a := x.cheap - y.cheap
  let b := y.expensive - x.expensive
  have ha : x.cheap = y.cheap + a := by dsimp [a]; omega
  have hb : y.expensive = x.expensive + b := by dsimp [b]; omega
  have eq : q*a = p*b := by
    unfold cost at tie
    rw [ha, hb, Nat.mul_add, Nat.mul_add] at tie
    omega
  have da : p ∣ a := cop.dvd_of_dvd_mul_left (by rw [eq]; exact Nat.dvd_mul_right _ _)
  have db : q ∣ b := cop.symm.dvd_of_dvd_mul_left (by rw [← eq]; exact Nat.dvd_mul_right _ _)
  have ap := Nat.le_of_dvd (by dsimp [a]; omega : 0 < a) da
  have bq := Nat.le_of_dvd (by dsimp [b]; omega : 0 < b) db
  constructor
  · unfold size
    omega
  · rw [tie]
    have h := Nat.mul_le_mul_left p (by omega : q ≤ y.expensive)
    unfold cost
    omega

private theorem bound_other {p q : Nat} {u : Counts}
    (positive : 0 < p) (order : q ≤ p) (h : p*q ≤ cost p q u) :
    q ≤ size u := by
  apply Nat.le_of_mul_le_mul_left (c := p) _ positive
  have hc := Nat.mul_le_mul_right u.cheap order
  unfold cost at h
  unfold size
  rw [Nat.mul_add]
  omega

private theorem bound_list (q : Nat) (z : List Counts) (h : ∀ u ∈ z, q ≤ size u) :
    z.length * q ≤ totalSize z := by
  induction z with
  | nil => simp [totalSize]
  | cons a z ih =>
    have head := h a (by simp)
    have tail := ih (by intro v hv; apply h; simp [hv])
    simp [totalSize] at tail ⊢
    rw [Nat.add_mul]
    omega

/-- A nonconstant tight comparison at a feasible reduced ratio forces
    1+p+(n-1)q ≤ m. The identity for m counts the removed chore exactly once. -/
theorem active_boundary_chore_count {p q m : Nat} (source target : Counts)
    (rest : List Counts) (positive : 0 < q) (order : q ≤ p) (cop : Nat.Coprime p q)
    (tie : cost p q source = cost p q target) (moves : source.expensive ≠ target.expensive)
    (efx : ∀ u ∈ rest, cost p q source ≤ cost p q u)
    (counted : m = 1 + size source + size target + totalSize rest) :
    1 + p + (rest.length + 1) * q ≤ m := by
  have hp : 0 < p := by omega
  have h : p+q ≤ size source + size target ∧ p*q ≤ cost p q source := by
    cases Nat.lt_or_gt_of_ne moves with
    | inl forward => exact mass_of_tie hp cop tie forward
    | inr reverse =>
      have back := mass_of_tie hp cop tie.symm reverse
      exact ⟨by omega, by omega⟩
  have tail := bound_list q rest (by
    intro u hu
    exact bound_other hp order (Nat.le_trans h.2 (efx u hu)))
  rw [Nat.add_mul, Nat.one_mul]
  omega

#print axioms active_boundary_chore_count
end EFXBoundary
