import TreeCycle.Gaps.PathEntryEndpointResidual

open scoped BigOperators
namespace TriMarket.Gaps.PathEntry
open Finset
set_option linter.unusedSectionVars false
variable {J : Type*} [Fintype J] [DecidableEq J] {k : ℕ}

/-- Worth in the paper's path order, with k+2 sectors. -/
def orderedWorth (B : Fin (k+1) → J → J → ℝ) (t : Fin (k+2) → J) : ℝ :=
  ∑ i : Fin (k+1), B i (t i.castSucc) (t i.succ)

def scoreMatrix (B : Fin (k+1) → J → J → ℝ) (x y : Fin (k+2) × J) : ℝ :=
  if h : x.1.val < k+1 then B ⟨x.1.val,h⟩ x.2 y.2 else 0

theorem orderedWorth_as_pathScore (B : Fin (k+1) → J → J → ℝ) (t : Fin (k+2) → J) :
    orderedWorth B t = pathScore (scoreMatrix B) 0 t := by
  unfold pathScore orderedWorth
  conv_rhs => rw [Fin.sum_univ_castSucc]
  simp only [Pi.zero_apply, zero_add]
  have hlast : ¬ (Fin.last (k+1)).val + 1 < k+2 := by simp
  rw [dif_neg hlast, add_zero]
  apply Finset.sum_congr rfl
  intro i _
  rw [dif_pos (show i.castSucc.val+1 < k+2 from Nat.succ_lt_succ i.isLt)]
  have hi : i.castSucc.val < k+1 := i.isLt
  simp only [scoreMatrix, dif_pos hi]
  rfl

/-- Endpoint proposition in actual GMarket.core and GMarket.v coordinates,
for arbitrary prescribed old core payoffs and nonnegative path pair weights.
No matching, residual bound, or nonempty old core is assumed except the
specified point of the old core. The old coalition is ability to omit i. -/
theorem endpoint_entry (M : GMarket (Fin (k+2)) J) (B : Fin (k+1) → J → J → ℝ)
    (hB : ∀ i a b, 0 ≤ B i a b) (hW : ∀ t, M.worth t = orderedWorth B t)
    (e : J) (z : Fin (k+2) × J → ℝ)
    (hz : TeamCore M (oldCoalition (Fin.last (k+1)) e) z) :
    ∃ y ∈ M.core,
      y (Fin.last (k+1),e) = M.v univ - M.v (oldCoalition (Fin.last (k+1)) e) ∧
      ∀ x, x.1 ≠ Fin.last (k+1) → z x ≤ y x := by
  classical
  let d := Fin.last (k+1)
  let c := (Fin.last k).castSucc
  have hcd : c ≠ d := by
    intro h
    have eq := congrArg Fin.val h
    change k = k+1 at eq
    omega
  let A := B (Fin.last k)
  let W := fun (t : Fin (k+2) → J) =>
    ∑ i : Fin k, B i.castSucc (t i.castSucc.castSucc) (t i.castSucc.succ)
  have hsep (t) : M.worth t = W t + A (t c) (t d) := by
    rw [hW]
    unfold orderedWorth
    rw [Fin.sum_univ_castSucc]
    rfl
  have hinv (t b) : W (replaceAt d t b) = W t := by
    apply Finset.sum_congr rfl
    intro i _
    have h1 : i.castSucc.castSucc ≠ d := by
      intro eq
      have h := congrArg Fin.val eq
      change i.val = k+1 at h
      have := i.isLt
      omega
    have h2 : i.castSucc.succ ≠ d := by
      intro eq
      have h := congrArg Fin.val eq
      change i.val+1 = k+1 at h
      have := i.isLt
      omega
    simp [replaceAt, h1, h2]
  have hpos (t) : 0 ≤ W t := Finset.sum_nonneg (fun i _ => hB _ _ _)
  obtain ⟨hb,ha⟩ := endpoint_residual M d c hcd e A W (hB _) hpos hsep hinv z hz
  let off := keepOutside d z
  have off0 (x) : 0 ≤ off x := by
    by_cases h : x.1 = d
    · simp [off, keepOutside,h]
    · have hm : x ∈ oldCoalition d e :=
        Finset.mem_erase.mpr ⟨fun eq => h (congrArg Prod.fst eq), Finset.mem_univ _⟩
      simpa [off, keepOutside,h] using hz.1 x hm
  obtain ⟨y,hym,hy,hyb⟩ := protected_entry_from_residual (by omega : 0 < k+2) M
    (scoreMatrix B) (fun t => (hW t).trans (orderedWorth_as_pathScore B t))
    (d,e) off off0 (if_pos rfl) _ (sub_nonneg.mpr (worth_monotone M (Finset.subset_univ _))) hb ha
  exact ⟨y,hym,hy,fun x hx => by simpa [off,keepOutside,d,hx] using hyb x⟩

end TriMarket.Gaps.PathEntry
#print axioms TriMarket.Gaps.PathEntry.endpoint_entry
