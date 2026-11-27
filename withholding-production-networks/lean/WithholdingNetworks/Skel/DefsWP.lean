import WithholdingNetworks.Skel.DefsHier

/-!
# Definitions: the withholding-proof lower bound (Appendix B, `app:wp-lower`)

Manuscript l. 1489–1755 and the WP part of Theorem 3.1 (l. 524–540). The institution of
Lemma B.1: `r = n + 2 ≥ 2` resources, `n0` owners of each resource, each owner able to report
any amount in `[0,1]` of its own resource and nothing else; technology `F_r(C) = min_j C_j`
(this is `leoS` with `k = r`, `m = n0`).

* `WPAdm y κ`: nonnegative, covers every coalition, has factor `κ`, and is withholding-proof for
  every coalition (eq. `wp`, `s = ∞`): for every coalition `S`, profile `b` and withdrawals
  `0 ≤ δ ≤ b` supported on `S`, `y_S(b) ≥ y_S(b - δ) + F(δ_S)`. All conditions on the domain.
* `resPerm`: permutations of the owners that map the owners of each resource onto the owners
  of one resource (relabel owners within resources and permute resources).
* `binP c`: the binary profile in which the first `c j` owners of resource `j` report `1`.
-/

namespace Withholding.Skel

open Finset

/-- Owners `(j, o)`: owner `o` of resource `j`. -/
abbrev WOwner (n n0 : ℕ) := Fin (n + 2) × Fin n0

/-- The domain of unit intervals. -/
def InUnit {n n0 : ℕ} (b : WOwner n n0 → ℝ) : Prop := ∀ o, 0 ≤ b o ∧ b o ≤ 1

/-- Nonnegative, covering, factor `κ`, withholding-proof for every coalition, on unit intervals. -/
structure WPAdm {n n0 : ℕ} (y : (WOwner n n0 → ℝ) → WOwner n n0 → ℝ) (κ : ℝ) : Prop where
  nonneg : ∀ b, InUnit b → ∀ o, 0 ≤ y b o
  cover : ∀ b, InUnit b → ∀ S : Finset (WOwner n n0), leoS b S ≤ ∑ o ∈ S, y b o
  budget : ∀ b, InUnit b → ∑ o, y b o ≤ κ * leoS b univ
  wp : ∀ b, InUnit b → ∀ (S : Finset (WOwner n n0)) (δ : WOwner n n0 → ℝ),
    (∀ o, 0 ≤ δ o ∧ δ o ≤ b o) → (∀ o, o ∉ S → δ o = 0) →
    ∑ o ∈ S, y (b - δ) o + leoS δ S ≤ ∑ o ∈ S, y b o

/-- Owner permutations compatible with the resource partition. -/
def resPerm (n n0 : ℕ) : Subgroup (Equiv.Perm (WOwner n n0)) where
  carrier := {g | ∃ σ : Equiv.Perm (Fin (n + 2)), ∀ o, (g o).1 = σ o.1}
  mul_mem' := by
    rintro g h ⟨σ, hσ⟩ ⟨τ, hτ⟩
    exact ⟨σ * τ, fun o => by simp [Equiv.Perm.mul_apply, hσ, hτ]⟩
  one_mem' := ⟨1, fun o => rfl⟩
  inv_mem' := by
    rintro g ⟨σ, hσ⟩
    refine ⟨σ⁻¹, fun o => ?_⟩
    have h := hσ (g⁻¹ o)
    have e1 : g (g⁻¹ o) = o := by simp
    rw [e1] at h
    rw [h]; simp

noncomputable instance (n n0 : ℕ) : Fintype (resPerm n n0) := Fintype.ofFinite _

/-- Relabelled profile `(g · b)(o) = b(g⁻¹ o)`. -/
def actP {n n0 : ℕ} (g : Equiv.Perm (WOwner n n0)) (b : WOwner n n0 → ℝ) : WOwner n n0 → ℝ :=
  fun o => b (g⁻¹ o)

/-- The rule averaged over `resPerm`. -/
noncomputable def symAvg {n n0 : ℕ} (y : (WOwner n n0 → ℝ) → WOwner n n0 → ℝ) :
    (WOwner n n0 → ℝ) → WOwner n n0 → ℝ :=
  fun b o => (Fintype.card (resPerm n n0) : ℝ)⁻¹ *
    ∑ g : resPerm n n0, y (actP (g : Equiv.Perm (WOwner n n0)) b) ((g : Equiv.Perm _) o)

/-- Invariance under `resPerm`. -/
def IsSym {n n0 : ℕ} (y : (WOwner n n0 → ℝ) → WOwner n n0 → ℝ) : Prop :=
  ∀ g ∈ resPerm n n0, ∀ b o, y (actP g b) (g o) = y b o

/-- Binary profile: owner `(j, o)` reports `1` iff `o < c j`. -/
def binP {n n0 : ℕ} (c : Fin (n + 2) → ℕ) : WOwner n n0 → ℝ :=
  fun o => if o.2.val < c o.1 then 1 else 0

/-- Count vector `(A, B, M, …, M)`: resource `0` (long) has `A`, resource `1` (short) has `B`,
the `n` extra resources have `M`. -/
def cvec {n : ℕ} (A B M : ℕ) : Fin (n + 2) → ℕ := fun j => if j = 0 then A else if j = 1 then B else M

/-- Total payment to the reporting owners of resource `j` at the binary profile `binP c`. -/
noncomputable def tot {n n0 : ℕ} (y : (WOwner n n0 → ℝ) → WOwner n n0 → ℝ) (c : Fin (n + 2) → ℕ)
    (j : Fin (n + 2)) : ℝ :=
  ∑ o ∈ univ.filter (fun o : Fin n0 => o.val < c j), y (binP c) (j, o)

/-- `h(x) = x (2 - e^{-1/x})`; the constant `c` of Theorem 3.1 solves `h(c) = 1`. -/
noncomputable def hW (x : ℝ) : ℝ := x * (2 - Real.exp (-1 / x))

end Withholding.Skel
