import EFXReserve.Constraints
import EFXReserve.Walk
import EFXReserve.Welfare

open scoped BigOperators
namespace BitsAndPieces.EFXReserve
open Finset
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2500000
variable {I G : Type*} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G] [Nonempty I]
variable (M : Market I G)

def activeSet (s : I → ℕ) : Finset I := Finset.univ.filter (fun j => 0 < s j)
def inactiveSet (s : I → ℕ) : Finset I := Finset.univ.filter (fun j => s j = 0)

noncomputable def init (s : I → ℕ) (i : I) : ℤ :=
  max (s i : ℤ) ((inactiveSet s).sup (zeroNeed M i) : ℕ)

/-- Literally n−1 simultaneous max-plus relaxations per phase. Every
integer result is nonnegative, so the passage back to natural stock is exact. -/
noncomputable def phase (s : I → ℕ) (i : I) : ℕ :=
  (close (edgeWeight M) (activeSet s) (init M s) i).toNat

theorem init_le_close (s : I → ℕ) (i : I) :
    init M s i ≤ close (edgeWeight M) (activeSet s) (init M s) i :=
  rounds_ge _ _ _ _ _

theorem phase_cast (s : I → ℕ) (i : I) :
    (phase M s i : ℤ) = close (edgeWeight M) (activeSet s) (init M s) i := by
  have h : (s i : ℤ) ≤ close (edgeWeight M) (activeSet s) (init M s) i :=
    (le_max_left _ _).trans (init_le_close M s i)
  unfold phase
  omega

theorem phase_increases (s : I → ℕ) (i : I) : s i ≤ phase M s i := by
  have h : (s i : ℤ) ≤ init M s i := le_max_left _ _
  have hclose := init_le_close M s i
  rw [← phase_cast] at hclose
  omega

/-- Every phase stays below every EFX vector it started below. In particular,
inactive pressures are valid lower bounds even if the comparison vector
already has a positive award there. -/
theorem phase_le_feasible (s p : I → ℕ) (hsp : ∀ i, s i ≤ p i)
    (hp : EFX M p) (i : I) : phase M s i ≤ p i := by
  have hneed := (efx_pressure_iff M p).mp hp
  have hconst (i j : I) : zeroNeed M i j ≤ p i := by
    have h := need_monotone M i j (Nat.zero_le (p j))
    rw [need, if_pos rfl] at h
    exact h.trans (hneed i j)
  have hinit (i) : init M s i ≤ (p i : ℤ) := by
    have hs : (inactiveSet s).sup (zeroNeed M i) ≤ p i :=
      Finset.sup_le (fun j _ => hconst i j)
    exact max_le (by exact_mod_cast hsp i) (by exact_mod_cast hs)
  have hedge (i j) (hj : j ∈ activeSet s) : (p j : ℤ) + edgeWeight M i j ≤ p i := by
    have hsj : 0 < s j := (Finset.mem_filter.mp hj).2
    have hpos := hsj.trans_le (hsp j)
    have h := hneed i j
    rw [need, if_neg (Nat.ne_of_gt hpos)] at h
    omega
  have h := rounds_upper (edgeWeight M) (activeSet s) (init M s) (fun i => (p i : ℤ))
    (Fintype.card I - 1) hinit hedge i
  change close (edgeWeight M) (activeSet s) (init M s) i ≤ (p i : ℤ) at h
  rw [← phase_cast] at h
  exact_mod_cast h

/-- If no new positive source appears, the phase completes all EFX
constraints, not only the signed active ones. -/
theorem phase_done_when_stable (s : I → ℕ)
    (hstable : activeSet (phase M s) = activeSet s) : EFX M (phase M s) := by
  apply (efx_pressure_iff M _).mpr
  intro i j
  by_cases h : phase M s j = 0
  · rw [need,if_pos h]
    have hzero : s j = 0 := by have := phase_increases M s j; omega
    have hh : j ∈ inactiveSet s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hzero⟩
    have hle : zeroNeed M i j ≤ (inactiveSet s).sup (zeroNeed M i) := Finset.le_sup hh
    have h2 : (zeroNeed M i j : ℤ) ≤ init M s i :=
      (show (zeroNeed M i j : ℤ) ≤ ((inactiveSet s).sup (zeroNeed M i) : ℕ) by exact_mod_cast hle).trans (le_max_right _ _)
    have h3 := h2.trans (init_le_close M s i)
    rw [← phase_cast] at h3
    exact_mod_cast h3
  · have hj : j ∈ activeSet s := by
      rw [← hstable]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero h⟩
    have he := close_edge (edgeWeight M) (base M) (edge_potential M)
      (activeSet s) (init M s) i j hj
    rw [← phase_cast,← phase_cast] at he
    rw [need,if_neg h]
    omega

theorem activeSet_mono (s p : I → ℕ) (hcp : ∀ i, s i ≤ p i) : activeSet s ⊆ activeSet p := by
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.trans_le (hcp i)⟩

theorem phase_fixes (s : I → ℕ) (hs : EFX M s) : phase M s = s := by
  funext i
  exact le_antisymm (phase_le_feasible M s s (fun _ => le_rfl) hs i) (phase_increases M s i)

noncomputable def phases : ℕ → I → ℕ
  | 0 => 0
  | n+1 => phase M (phases n)

theorem phases_le_feasible (n : ℕ) (p : I → ℕ) (hp : EFX M p) (i : I) :
    phases M n i ≤ p i := by
  induction n generalizing i with
  | zero => exact Nat.zero_le _
  | succ n ih => exact phase_le_feasible M (phases M n) p ih hp i

private theorem growing_unfinished (n : ℕ) (hn : ¬ EFX M (phases M n)) :
    n ≤ (activeSet (phases M n)).card := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have hn' : ¬ EFX M (phases M n) := by
      intro h
      apply hn
      simpa only [phases,phase_fixes M _ h] using h
    have hsub := activeSet_mono (phases M n) (phase M (phases M n)) (phase_increases M _)
    have hne : activeSet (phases M n) ≠ activeSet (phase M (phases M n)) := by
      intro he
      exact hn (phase_done_when_stable M _ he.symm)
    have hl := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,hne⟩)
    exact Nat.lt_of_le_of_lt (ih hn') hl

/-- At most n+1 phases, each defined with n−1 simultaneous relaxations.
The phase count does not depend on the magnitude of any stock or value. -/
theorem batch_is_least :
    EFX M (phases M (Fintype.card I + 1)) ∧
      ∀ p, EFX M p → ∀ i, phases M (Fintype.card I + 1) i ≤ p i := by
  refine ⟨?_ ,fun p hp i => phases_le_feasible M _ p hp i⟩
  by_contra h
  have h1 := growing_unfinished M _ h
  have h2 := Finset.card_le_univ (activeSet (phases M (Fintype.card I + 1)))
  omega

/-- The actual bounded batch output agrees with the unique least allocation
of the original normalized or unnormalized EFX theorem. -/
theorem batch_raw_stock_threshold (A : RawMarket I G) :
    let k := phases A.normalize (Fintype.card I + 1)
    RawEFX A k ∧ (∀ p, RawEFX A p → ∀ i, k i ≤ p i) ∧
      (∀ K : ℕ, (∃ p, RawEFX A p ∧ stock p = K) ↔ stock k ≤ K) ∧
      ∀ p, RawFractionallyPO A p := by
  let k := phases A.normalize (Fintype.card I + 1)
  obtain ⟨hk,hl⟩ := batch_is_least A.normalize
  obtain ⟨p,hp,hpl,ht,hpo⟩ := exact_raw_reserve A
  have h := (raw_efx_iff A k).mpr hk
  have he : p = k := funext (fun i => le_antisymm (hpl k h i) (hl p ((raw_efx_iff A p).mp hp) i))
  refine ⟨h,fun q hq i => hl q ((raw_efx_iff A q).mp hq) i, ?_, hpo⟩
  intro K
  change (∃ p, RawEFX A p ∧ stock p = K) ↔ stock k ≤ K
  rw [← he]
  exact ht K

end BitsAndPieces.EFXReserve
#print axioms BitsAndPieces.EFXReserve.batch_raw_stock_threshold
