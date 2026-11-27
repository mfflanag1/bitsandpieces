import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.DefsDag
import WithholdingNetworks.Skel.L65_dag_acyclic

/-!
# Lemma L84: `reach_chain`

Group: dagcuts. Difficulty guess: hard. Uses: `dag_acyclic` (L65_dag_acyclic).
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- Module position of a vertex: terminal `s_j` has position `j`, an internal vertex of module `i` has position `i`. -/
private def rcPos {k m R : ℕ} : DV k m R → ℕ
  | .inl j => j.val
  | .inr (i, _) => i.val

/-- An edge whose tail is at position `≤ i` and whose head is at position `≥ i+1` ends at `s_{i+1}`. -/
private lemma rc_cross {k m R : ℕ} (i : Fin k) (e : DE k m R)
    (h1 : rcPos (dtl e) ≤ i.val) (h2 : i.val + 1 ≤ rcPos (dhd e)) :
    dhd e = Sum.inl i.succ := by
  obtain ⟨i', me⟩ := e
  cases me <;> simp only [dtl, dhd, rcPos, Fin.coe_castSucc, Fin.val_succ] at h1 h2 ⊢ <;>
    first
    | (exfalso; omega)
    | (congr 1; apply Fin.ext; simp only [Fin.val_succ]; omega)

/-- An edge whose tail is at position `< j` and whose head is at position `≥ j` ends at `s_j`. -/
private lemma rc_step_term {k m R : ℕ} (e : DE k m R) (j : Fin (k+1))
    (h1 : rcPos (dtl e) < j.val) (h2 : j.val ≤ rcPos (dhd e)) :
    dhd e = Sum.inl j := by
  obtain ⟨i', me⟩ := e
  cases me <;> simp only [dtl, dhd, rcPos, Fin.coe_castSucc, Fin.val_succ] at h1 h2 ⊢ <;>
    first
    | (exfalso; omega)
    | (congr 1; apply Fin.ext; simp only [Fin.val_succ]; omega)

/-- Any path from a position `≤ i` to a position `≥ i+1` passes through `s_{i+1}`. -/
private lemma rc_pass {k m R : ℕ} (C : Finset (DE k m R)) (i : Fin k) (x : DV k m R)
    (hx : rcPos x ≤ i.val) :
    ∀ y : DV k m R, ReachAvoid dtl dhd C x y → i.val + 1 ≤ rcPos y →
      ReachAvoid dtl dhd C x (Sum.inl i.succ) := by
  intro y h
  unfold ReachAvoid at h ⊢
  induction h with
  | refl => intro hy; exfalso; omega
  | @tail a b hab hbc ih =>
    intro hy
    rcases hbc with ⟨e, he, ht, hh⟩
    by_cases hA : i.val + 1 ≤ rcPos a
    · exact ih hA
    · have h1 : rcPos (dtl e) ≤ i.val := by rw [ht]; omega
      have h2 : i.val + 1 ≤ rcPos (dhd e) := by rw [hh]; exact hy
      have hb : b = Sum.inl i.succ := by rw [← hh]; exact rc_cross i e h1 h2
      rw [← hb]
      exact Relation.ReflTransGen.tail hab ⟨e, he, ht, hh⟩

/-- Every vertex of position `≥ j` reached from the source is reached from `s_j`. -/
private lemma rc_from_start {k m R : ℕ} (C : Finset (DE k m R)) :
    ∀ y : DV k m R, ReachAvoid dtl dhd C dsrc y →
      ∀ j : Fin (k+1), j.val ≤ rcPos y → ReachAvoid dtl dhd C (Sum.inl j) y := by
  intro y h
  unfold ReachAvoid at h ⊢
  induction h with
  | refl =>
    intro j hj
    have hj0 : j = (0 : Fin (k+1)) := Fin.ext (by
      simp only [rcPos, dsrc, Fin.val_zero] at hj ⊢
      omega)
    subst hj0
    exact Relation.ReflTransGen.refl
  | @tail a b hab hbc ih =>
    intro j hj
    rcases hbc with ⟨e, he, ht, hh⟩
    by_cases hA : j.val ≤ rcPos a
    · exact Relation.ReflTransGen.tail (ih j hA) ⟨e, he, ht, hh⟩
    · have hb : b = Sum.inl j := by
        rw [← hh]
        exact rc_step_term e j (by rw [ht]; omega) (by rw [hh]; exact hj)
      subst hb
      exact Relation.ReflTransGen.refl

/-- Series composition: the sink is reachable from the source avoiding `C` iff every `s_{i+1}` is reachable from `s_i` avoiding `C`.

**Proof hint.** (←) chain the paths (`Relation.ReflTransGen.trans`, induction on `i`). (→) every path from a vertex of module index `≤ i` to `s_k` passes through `s_{i+1}`: define the position of a vertex (`inl i' ↦ i'`, `inr (i', _) ↦` module `i'`) and show along any edge the position increases by at most one step, entering module `i+1` only through `s_{i+1}`; then split the path at the first visit of `s_{i+1}` (induction on `ReflTransGen`). Paths from `s_i` to `s_{i+1}` are prefixes/segments of such a path. -/
theorem reach_chain {k m R : ℕ} (C : Finset (DE k m R)) :
    ReachAvoid dtl dhd C dsrc dsnk ↔
      ∀ i : Fin k, ReachAvoid dtl dhd C (Sum.inl i.castSucc) (Sum.inl i.succ) := by
  constructor
  · intro h i
    have hk : (i.castSucc : Fin (k+1)).val ≤ rcPos (dsnk : DV k m R) := by
      have := i.isLt
      simp only [rcPos, dsnk, Fin.coe_castSucc, Fin.val_last]
      omega
    have h1 := rc_from_start C dsnk h i.castSucc hk
    have hx : rcPos (Sum.inl i.castSucc : DV k m R) ≤ i.val := by
      simp [rcPos]
    have hy : i.val + 1 ≤ rcPos (dsnk : DV k m R) := by
      have := i.isLt
      simp only [rcPos, dsnk, Fin.val_last]
      omega
    exact rc_pass C i _ hx dsnk h1 hy
  · intro h
    have key : ∀ j : Fin (k+1), ReachAvoid dtl dhd C dsrc (Sum.inl j) := by
      intro j
      induction j using Fin.induction with
      | zero => exact Relation.ReflTransGen.refl
      | succ i ih => exact Relation.ReflTransGen.trans ih (h i)
    exact key (Fin.last k)

end Withholding.Skel
