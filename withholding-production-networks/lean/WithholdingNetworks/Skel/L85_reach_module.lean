import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.DefsDag

/-!
# Lemma L85: `reach_module`

Group: dagcuts. Difficulty guess: hard. Uses: none.
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

private def rmPos {k m R : ℕ} : DV k m R → ℕ
  | .inl j => j.val
  | .inr (i, _) => i.val

private def psiV {k m R : ℕ} (i : Fin k) : DV k m R → DV 1 m R
  | .inl j => .inl (if j.val = i.val then 0 else Fin.last 1)
  | .inr (_, v) => .inr ((0 : Fin 1), v)

private def liftV {k m R : ℕ} (i : Fin k) : DV 1 m R → DV k m R
  | .inl j => if j.val = 0 then .inl i.castSucc else .inl i.succ
  | .inr (_, v) => .inr (i, v)

private lemma rmPos_dtl {k m R : ℕ} (i : Fin k) (me : ME m R) :
    rmPos (dtl ((i, me) : DE k m R)) = i.val := by
  cases me <;> simp [dtl, rmPos]

private lemma rmEdge_mono {k m R : ℕ} (e : DE k m R) :
    rmPos (dtl e) ≤ rmPos (dhd e) := by
  obtain ⟨i, me⟩ := e
  cases me <;> simp [dtl, dhd, rmPos]

private lemma rmMono {k m R : ℕ} (C : Finset (DE k m R)) {x y : DV k m R}
    (h : ReachAvoid dtl dhd C x y) : rmPos x ≤ rmPos y := by
  unfold ReachAvoid at h
  induction h with
  | refl => exact le_refl _
  | @tail a b _ hbc ih =>
    obtain ⟨e, _, ht, hh⟩ := hbc
    refine le_trans ih ?_
    rw [← ht, ← hh]
    exact rmEdge_mono e

private lemma rm_mem {k m R : ℕ} (C : Finset (DE k m R)) (i : Fin k) (me : ME m R) :
    ((0 : Fin 1), me) ∈ modPart C i ↔ (i, me) ∈ C := by
  simp [modPart]

private lemma psi_edge {k m R : ℕ} (i : Fin k) (me : ME m R) :
    dtl (((0 : Fin 1), me) : DE 1 m R) = psiV i (dtl ((i, me) : DE k m R)) ∧
      dhd (((0 : Fin 1), me) : DE 1 m R) = psiV i (dhd ((i, me) : DE k m R)) := by
  cases me <;> simp [dtl, dhd, psiV, Fin.ext_iff]

private lemma lift_edge {k m R : ℕ} (i : Fin k) (me : ME m R) :
    dtl ((i, me) : DE k m R) = liftV i (dtl (((0 : Fin 1), me) : DE 1 m R)) ∧
      dhd ((i, me) : DE k m R) = liftV i (dhd (((0 : Fin 1), me) : DE 1 m R)) := by
  cases me <;> simp [dtl, dhd, liftV, Fin.ext_iff]

/-- Forward transport: a path from `s_i` staying at position `≤ i` maps to a path of the one-module network. -/
private lemma rm_fwd {k m R : ℕ} (C : Finset (DE k m R)) (i : Fin k) :
    ∀ y : DV k m R, ReachAvoid dtl dhd C (Sum.inl i.castSucc) y →
      rmPos y ≤ i.val →
      ReachAvoid (dtl (k := 1) (m := m) (R := R)) dhd (modPart C i) dsrc (psiV i y) := by
  intro y h
  unfold ReachAvoid at h ⊢
  induction h with
  | refl =>
    intro _
    have h0 : psiV i (Sum.inl i.castSucc : DV k m R) = dsrc := by
      simp [psiV, dsrc]
    rw [h0]
  | @tail a b hab hbc ih =>
    intro hb
    obtain ⟨⟨i', me⟩, hC, ht, hh⟩ := hbc
    have ha1 : rmPos (Sum.inl i.castSucc : DV k m R) ≤ rmPos a := rmMono C hab
    have ha2 : rmPos a ≤ rmPos b := by
      rw [← ht, ← hh]
      exact rmEdge_mono _
    have hcs : rmPos (Sum.inl i.castSucc : DV k m R) = i.val := by simp [rmPos]
    have hpa : rmPos a = i.val := by omega
    have hi' : i' = i := by
      have h1 := rmPos_dtl i' me
      rw [ht, hpa] at h1
      exact Fin.ext h1.symm
    rw [hi'] at ht hh hC
    by_cases hrs : ∃ τ, me = ME.rs τ
    · obtain ⟨τ, rfl⟩ := hrs
      rw [← hh] at hb
      simp only [dhd, rmPos, Fin.val_succ] at hb
      omega
    · obtain ⟨p1, p2⟩ := psi_edge i me
      rw [ht] at p1
      rw [hh] at p2
      exact Relation.ReflTransGen.tail (ih (le_of_eq hpa))
        ⟨((0 : Fin 1), me), fun hmem => hC ((rm_mem C i me).mp hmem), p1, p2⟩

/-- The last step into `s_{i+1}` comes from the rs-edge of module `i`. -/
private lemma rm_end {k m R : ℕ} (C : Finset (DE k m R)) (i : Fin k)
    (h : ReachAvoid dtl dhd C (Sum.inl i.castSucc) (Sum.inl i.succ)) :
    ReachAvoid (dtl (k := 1) (m := m) (R := R)) dhd (modPart C i) dsrc dsnk := by
  unfold ReachAvoid at h
  rcases Relation.ReflTransGen.cases_tail h with heq | ⟨a, hpath, ⟨⟨i', me⟩, hC, ht, hh⟩⟩
  · exfalso
    have := congrArg rmPos heq
    simp [rmPos] at this
  · rcases me with σ | ⟨σ, j⟩ | j | ⟨j, τ⟩ | τ
    · simp [dhd] at hh
    · simp [dhd] at hh
    · simp [dhd] at hh
    · simp [dhd] at hh
    have hii : i' = i := by simpa [dhd] using hh
    rw [hii] at ht hC
    have hpath' : ReachAvoid dtl dhd C (Sum.inl i.castSucc) a := hpath
    have hle : rmPos a ≤ i.val := le_of_eq (by rw [← ht, rmPos_dtl])
    have hpath'' := rm_fwd C i a hpath' hle
    obtain ⟨p1, p2⟩ := psi_edge i (ME.rs τ)
    rw [ht] at p1
    have p2' : dhd (((0 : Fin 1), ME.rs τ) : DE 1 m R) = dsnk := by
      rw [p2]
      simp [psiV, dhd, dsnk, Fin.ext_iff]
    exact Relation.ReflTransGen.tail hpath''
      ⟨((0 : Fin 1), ME.rs τ), fun hmem => hC ((rm_mem C i (ME.rs τ)).mp hmem), p1, p2'⟩

/-- Backward transport: a path of the one-module network lifts to a path from `s_i` in the chain. -/
private lemma rm_bwd {k m R : ℕ} (C : Finset (DE k m R)) (i : Fin k) :
    ∀ y : DV 1 m R, ReachAvoid (dtl (k := 1) (m := m) (R := R)) dhd (modPart C i) dsrc y →
      ReachAvoid dtl dhd C (Sum.inl i.castSucc) (liftV i y) := by
  intro y h
  unfold ReachAvoid at h ⊢
  induction h with
  | refl =>
    have h0 : liftV i (dsrc : DV 1 m R) = Sum.inl i.castSucc := by simp [liftV, dsrc]
    rw [h0]
  | @tail a b hab hbc ih =>
    obtain ⟨⟨j, me⟩, hC, ht, hh⟩ := hbc
    have hj : j = 0 := Subsingleton.elim _ _
    subst hj
    have hnC : (i, me) ∉ C := fun hmem => hC ((rm_mem C i me).mpr hmem)
    obtain ⟨l1, l2⟩ := lift_edge i me
    rw [ht] at l1
    rw [hh] at l2
    exact Relation.ReflTransGen.tail ih ⟨(i, me), hnC, l1, l2⟩

/-- A path from `s_i` to `s_{i+1}` uses only edges of module `i`; it corresponds to a path from `s_0` to `s_1` of the one-module network avoiding `modPart C i`.

**Proof hint.** Map vertices of module `i` (`inl i.castSucc`, `inr (i, v)`, `inl i.succ`) to the one-module network (`inl 0`, `inr (0, v)`, `inl 1`) and back. Show by induction on `ReflTransGen` that a path from `s_i` that reaches `s_{i+1}` stays among these vertices until it does (edges out of `inr (i, _)` stay in module `i` or go to `s_{i+1}`; edges out of `s_i` go to module `i`), and transport each step; `modPart` membership is `(i, e) ∈ C ↔ (0, e) ∈ modPart C i` (`mem_image`, `mem_filter`). -/
theorem reach_module {k m R : ℕ} (C : Finset (DE k m R)) (i : Fin k) :
    ReachAvoid dtl dhd C (Sum.inl i.castSucc) (Sum.inl i.succ) ↔
      ReachAvoid (dtl (k := 1) (m := m) (R := R)) dhd (modPart C i) dsrc dsnk := by
  constructor
  · intro h
    exact rm_end C i h
  · intro h
    have h1 := rm_bwd C i dsnk h
    have hl : liftV i (dsnk : DV 1 m R) = Sum.inl i.succ := by
      simp [liftV, dsnk]
    rw [hl] at h1
    exact h1

end Withholding.Skel
