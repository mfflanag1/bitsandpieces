import TreeCycle.Gaps.PathEntrySignedCover

open scoped BigOperators
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
namespace TriMarket.Gaps.PathEntry
open Finset
variable {U : Type*} [Fintype U] [DecidableEq U]

/-- The nodes of a cyclic layering used for the assignment reduction.
Layer 0 is the return-dummy layer; layers 1 through n are players. -/
structure Layered (U : Type*) (n : ℕ) where
  layer : U → ℕ
  bound : ∀ u, layer u ≤ n

variable {n : ℕ} (L : Layered U n)

def next (k : ℕ) : ℕ := if k = n then 0 else k + 1

def Layered.valid (u v : U) : Prop := u = v ∨ L.layer v = next (n := n) (L.layer u)

instance (u v : U) : Decidable (L.valid u v) := by unfold Layered.valid; infer_instance

abbrev Active (π : Equiv.Perm U) := {u : U // π u ≠ u}

variable (π : Equiv.Perm U) (hv : ∀ u, L.valid u (π u))

theorem moved_forward : ∀ u : U, π u ≠ u → π (π u) ≠ π u :=
  fun u h h' => h (π.injective h')

theorem moved_backward : ∀ u : U, π u ≠ u → π (π.symm u) ≠ π.symm u := by
  intro u h h'
  apply h
  rw [π.apply_symm_apply] at h'
  have hh := congrArg π h'
  rwa [π.apply_symm_apply] at hh

noncomputable def movedPerm : Equiv.Perm (Active π) where
  toFun u := ⟨π u, moved_forward π u u.property⟩
  invFun u := ⟨π.symm u, moved_backward π u u.property⟩
  left_inv u := Subtype.ext (π.symm_apply_apply u.val)
  right_inv u := Subtype.ext (π.apply_symm_apply u.val)

abbrev layerFiber (k : ℕ) := {u : Active π // L.layer u = k}

include hv

theorem moved_next (u : Active π) : L.layer ((movedPerm π u).val) =
    next (n := n) (L.layer u.val) :=
  (hv u.val).resolve_left (Ne.symm u.property)

theorem predecessor_layer (u : Active π) (h : 0 < L.layer u.val) :
    L.layer ((movedPerm π).symm u).val + 1 = L.layer u.val := by
  have hn := moved_next L π hv ((movedPerm π).symm u)
  rw [Equiv.apply_symm_apply] at hn
  unfold next at hn
  split at hn <;> omega

open Function in
/-- A moved dummy reaches layer k after k forward steps, as long as k ≤ n.
No hypothesis says that a permutation cycle has just one dummy. -/
theorem forward_layer (u : Active π) (hu : L.layer u.val = 0) (k : ℕ) (hk : k ≤ n) :
    L.layer (((movedPerm π)^[k] u).val) = k := by
  induction k with
  | zero => exact hu
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have he := ih (by omega)
    rw [moved_next L π hv, he]
    simp [next, (show k ≠ n by omega)]

open Function in
theorem backward_layer (u : Active π) (k : ℕ) (hk : k ≤ L.layer u.val) :
    L.layer ((((movedPerm π).symm)^[k] u).val) + k = L.layer u.val := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have he := ih (by omega)
    have hpos : 0 < L.layer ((((movedPerm π).symm)^[k] u).val) := by omega
    have hh := predecessor_layer L π hv (((movedPerm π).symm)^[k] u) hpos
    omega

open Function in
/-- Cut each active permutation orbit at every dummy, not at just a
single chosen vertex of the orbit. A moved vertex has a unique last
return dummy and a unique index in its ensuing segment. -/
noncomputable def moved_segments :
    (layerFiber L π 0 × Fin (n + 1)) ≃ Active π where
  toFun x := (movedPerm π)^[x.2.val] x.1.val
  invFun y :=
    let k := L.layer y.val
    (⟨((movedPerm π).symm)^[k] y, by
      have he := backward_layer L π hv y k (le_refl _)
      change _ = 0
      omega⟩, ⟨k, Nat.lt_succ_of_le (L.bound y.val)⟩)
  left_inv x := by
    rcases x with ⟨u, k⟩
    have hf := forward_layer L π hv u.val u.property k.val (Nat.le_of_lt_succ k.isLt)
    apply Prod.ext
    · apply Subtype.ext
      change ((movedPerm π).symm)^[L.layer (((movedPerm π)^[k.val] u.val).val)] _
        = u.val
      rw [hf]
      change (⇑((movedPerm π)⁻¹))^[k.val] ((movedPerm π)^[k.val] u.val) = _
      rw [← Equiv.Perm.coe_pow, ← Equiv.Perm.coe_pow, inv_pow]
      exact ((movedPerm π) ^ k.val).symm_apply_apply _
    · exact Fin.ext hf
  right_inv y := by
    change (movedPerm π)^[L.layer y.val] (((movedPerm π).symm)^[L.layer y.val] y) = y
    change (movedPerm π)^[L.layer y.val] ((⇑((movedPerm π)⁻¹))^[L.layer y.val] y) = y
    rw [← Equiv.Perm.coe_pow, ← Equiv.Perm.coe_pow, inv_pow]
    exact ((movedPerm π) ^ L.layer y.val).apply_symm_apply _

/-- More dummies than first-layer players force an idle dummy in every
valid permutation. Capacity is supplied by permutation injectivity. -/
theorem exists_idle_dummy (hn : 0 < n)
    (hsize : Fintype.card {u : U // L.layer u = 1} <
      Fintype.card {u : U // L.layer u = 0}) :
    ∃ e : U, L.layer e = 0 ∧ π e = e := by
  by_contra hb
  push Not at hb
  let f : {u : U // L.layer u = 0} → {u : U // L.layer u = 1} :=
    fun u => ⟨π u.val, by
      have hvalid := (hv u.val).resolve_left (Ne.symm (hb u.val u.property))
      simpa [next, u.property, Nat.ne_of_lt hn] using hvalid⟩
  have hi : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    exact π.injective (congrArg Subtype.val hab)
  exact (not_le.mpr hsize) (Fintype.card_le_of_injective f hi)

end TriMarket.Gaps.PathEntry
