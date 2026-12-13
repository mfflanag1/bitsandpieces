import TreeCycle.Gaps.PathEntryPivot

open scoped BigOperators
namespace TriMarket.Gaps.PathEntry
open Finset
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {J : Type*} [Fintype J] [DecidableEq J] {m ℓ r : ℕ}

def pathWorth (B : Fin m → J → J → ℝ) (t : Fin (m+1) → J) : ℝ :=
  ∑ i : Fin m, B i (t i.castSucc) (t i.succ)

/-- Real oriented path market, with each undirected edge stored once. -/
def fromPath (B : Fin m → J → J → ℝ) : GMarket (Fin (m+1)) J where
  A u v a b := if h : u.val < m then
    if v.val = u.val + 1 then B ⟨u.val,h⟩ a b else 0
    else 0

theorem fromPath_worth (B : Fin m → J → J → ℝ) (t : Fin (m+1) → J) :
    (fromPath B).worth t = pathWorth B t := by
  classical
  unfold GMarket.worth pathWorth
  rw [Fin.sum_univ_castSucc]
  have hLast : (∑ v, (fromPath B).A (Fin.last m) v (t (Fin.last m)) (t v)) = 0 := by
    simp [fromPath]
  rw [hLast, add_zero]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i.succ]
  · simp [fromPath, i.isLt]
  · intro j _ hne
    have hval : j.val ≠ i.val + 1 := fun h => hne (Fin.ext h)
    simp [fromPath, i.isLt, hval]
  · simp

private theorem pathWorth_nonneg (B : Fin m → J → J → ℝ)
    (hB : ∀ i a b, 0 ≤ B i a b) (t : Fin (m+1) → J) :
    0 ≤ pathWorth B t := Finset.sum_nonneg (fun _ _ => hB _ _ _)

theorem path_endpoint_any_dimension (M : GMarket (Fin (m+1)) J)
    (B : Fin m → J → J → ℝ) (hB : ∀ i a b, 0 ≤ B i a b)
    (hW : ∀ t, M.worth t = pathWorth B t) :
    ProtectedEntryAt M (Fin.last m) := by
  classical
  cases m with
  | zero =>
    intro e z hz
    have hw (t) : M.worth t = 0 := by simp [hW, pathWorth]
    have hv (S : Finset (Fin 1 × J)) : M.v S = 0 := by
      unfold GMarket.v
      have heq (P : Finset (Fin 1 → J)) : (∑ t ∈ P, M.worth t) = 0 := Finset.sum_eq_zero (fun t _ => hw t)
      simp only [heq, Finset.sup'_const]
    refine ⟨0, (gm_mem_core_iff M 0).mpr ⟨by simp,?_,?_⟩,?_,?_⟩
    · intro t
      simp [hw, gpay]
    · simp [hv]
    · simp [hv]
    · intro x hx
      exfalso
      apply hx
      apply Fin.ext
      simp
  | succ k =>
    intro e z hz
    exact endpoint_entry M B hB hW e z hz

def leftSector (h : ℓ+r = m) : Fin (ℓ+1) ↪ Fin (m+1) where
  toFun i := ⟨i.val, by have := i.isLt; omega⟩
  inj' := fun i j h => Fin.ext (congrArg (fun x : Fin (m+1) => x.val) h)

def rightSector (h : ℓ+r = m) : Fin (r+1) ↪ Fin (m+1) where
  toFun i := ⟨m - i.val, by omega⟩
  inj' := by
    intro i j eq
    apply Fin.ext
    have he := congrArg Fin.val eq
    change m-i.val = m-j.val at he
    have := i.isLt
    have := j.isLt
    omega

def pathPivot (h : ℓ+r = m) (d : Fin (m+1)) (hd : d.val = ℓ) :
    PivotChart (Fin (m+1)) (Fin (ℓ+1)) (Fin (r+1)) where
  l := leftSector h
  r := rightSector h
  d := d
  dl := Fin.last ℓ
  dr := Fin.last r
  ld := Fin.ext hd.symm
  rd := Fin.ext (by change m-r = d.val; omega)
  cover := by
    intro v
    by_cases hv : v.val ≤ ℓ
    · exact Or.inl ⟨⟨v.val,Nat.lt_succ_of_le hv⟩, Fin.ext rfl⟩
    · refine Or.inr ⟨⟨m-v.val, by have := v.isLt; omega⟩, Fin.ext ?_⟩
      change m-(m-v.val)=v.val
      have := v.isLt
      omega
  overlap := by
    intro i j eq
    have hEq := congrArg Fin.val eq
    change i.val=m-j.val at hEq
    have := i.isLt
    have := j.isLt
    exact ⟨Fin.ext (by simp; omega),Fin.ext (by simp; omega)⟩

def leftEdge (h : ℓ+r = m) (i : Fin ℓ) : Fin m := (i.castAdd r).cast h

def rightEdge (h : ℓ+r = m) (i : Fin r) : Fin m := (Fin.natAdd ℓ i.rev).cast h

def leftWeights (h : ℓ+r = m) (B : Fin m → J → J → ℝ) (i : Fin ℓ) : J → J → ℝ :=
  B (leftEdge h i)

def rightWeights (h : ℓ+r = m) (B : Fin m → J → J → ℝ) (i : Fin r) (a b : J) : ℝ :=
  B (rightEdge h i) b a

theorem pathWorth_split (h : ℓ+r = m) (B : Fin m → J → J → ℝ) (t : Fin (m+1) → J) :
    pathWorth B t = pathWorth (leftWeights h B) (t ∘ leftSector h) +
      pathWorth (rightWeights h B) (t ∘ rightSector h) := by
  classical
  let f : Fin m → ℝ := fun i => B i (t i.castSucc) (t i.succ)
  change (∑ i, f i) = _
  rw [← Fin.sum_congr' f h, Fin.sum_univ_add]
  have hl : (∑ i : Fin ℓ, f (leftEdge h i)) = pathWorth (leftWeights h B) (t ∘ leftSector h) :=
    rfl
  change (∑ i, f (leftEdge h i)) + ∑ j : Fin r, f ((Fin.natAdd ℓ j).cast h) = _
  rw [hl, ← Equiv.sum_comp (Fin.revPerm (n := r)) (fun j => f ((Fin.natAdd ℓ j).cast h))]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have hm1 : (rightEdge h j).castSucc = rightSector h j.succ := by
    apply Fin.ext
    simp only [rightEdge, Fin.val_castSucc, Fin.val_cast, Fin.val_natAdd, Fin.val_rev]
    change ℓ+(r-(j.val+1))=m-(j.val+1)
    have := j.isLt
    omega
  have hm2 : (rightEdge h j).succ = rightSector h j.castSucc := by
    apply Fin.ext
    simp only [rightEdge, Fin.val_succ, Fin.val_cast, Fin.val_natAdd, Fin.val_rev]
    change ℓ+(r-(j.val+1))+1=m-j.val
    have := j.isLt
    omega
  change B (rightEdge h j) (t (rightEdge h j).castSucc) (t (rightEdge h j).succ) =
    B (rightEdge h j) (t (rightSector h j.succ)) (t (rightSector h j.castSucc))
  rw [hm1,hm2]

/-- Theorem (entry on a path) for every sector, including endpoints. The
original worth must be the sum of its arbitrary nonnegative adjacent pair
weights in path order. No genericity or cardinality restriction. -/
theorem path_entry_any_sector (M : GMarket (Fin (m+1)) J)
    (B : Fin m → J → J → ℝ) (hB : ∀ i a b, 0 ≤ B i a b)
    (hW : ∀ t, M.worth t = pathWorth B t) (d : Fin (m+1)) :
    ProtectedEntryAt M d := by
  let ℓ := d.val
  let r := m - ℓ
  have hm : ℓ+r=m := by dsimp [ℓ,r]; have := d.isLt; omega
  let C := pathPivot hm d rfl
  let bL := leftWeights hm B
  let bR := rightWeights hm B
  let ML := fromPath bL
  let MR := fromPath bR
  have hBL i a b : 0 ≤ bL i a b := hB _ _ _
  have hBR i a b : 0 ≤ bR i a b := hB _ _ _
  have hL (t : Fin (ℓ+1) → J) : 0 ≤ ML.worth t := by
    change 0 ≤ (fromPath bL).worth t
    rw [fromPath_worth]
    exact pathWorth_nonneg bL hBL t
  have hR (t : Fin (r+1) → J) : 0 ≤ MR.worth t := by
    change 0 ≤ (fromPath bR).worth t
    rw [fromPath_worth]
    exact pathWorth_nonneg bR hBR t
  have hsplit t : M.worth t = ML.worth (t ∘ C.l) + MR.worth (t ∘ C.r) := by
    rw [hW]
    change pathWorth B t = (fromPath bL).worth _ + (fromPath bR).worth _
    rw [fromPath_worth,fromPath_worth]
    exact pathWorth_split hm B t
  exact pivot_entry C M ML MR hL hR hsplit
    (path_endpoint_any_dimension ML bL hBL (fromPath_worth bL))
    (path_endpoint_any_dimension MR bR hBR (fromPath_worth bR))

end TriMarket.Gaps.PathEntry
#print axioms TriMarket.Gaps.PathEntry.path_entry_any_sector
