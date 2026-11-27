import CarrierThreshold.CarrierSkel.DefsCommon
import CarrierThreshold.CarrierSkel.DefsReduced

/-!
# Quotient maps for the six-player classification (note.md Lemma 6)

For a certificate with residual support `suppOf lam = {T : lam T ≠ 0}`, a linear map
`π : ℝ^6 → ℝ^3` with integer coefficients `coef` sends each column `1_T` to
`π(1_T)_r = ∑_{j ∈ T} coef r j`, which is the reduced vector `vec (idx T)`.

* `coef33 p`, `idx33 p` (`3+3` split, outside players `p 0, p 1, p 2`):
  `π(x) = (x_{p 0}, x_{p 1}, x_{p 2})`, reduced vectors `vec33`.
* `coef42 z₁ z₂ p₁ p₂`, `idx42 …` (`4+2` split, zero-floor players `z₁, z₂`, outside players
  `p₁, p₂`): `π(x) = (x_{z₁} - x_{z₂}, x_{p₁}, x_{p₂})`, reduced vectors `vec42`.
  With `z₁ = z₂` the first coordinate is `0` (used when only one target floor is zero).
* `KerProp S wt coef`: `π(x) = 0` forces `x` into `span{1_S, e_q : q ∈ S, wt q ≠ 0}`,
  i.e. `x = 0` off `S` and `x` is constant on the zero-floor players.
* `VecProp vec idx coef`: `vec (idx T) = π(1_T)` for every coalition `T`.
* `selOf idx lam`: the reduced support `idx '' suppOf lam`; `zetaOf idx lam β a` is the
  normalized weight `∑_{T ∈ supp, idx T = a} lam T / β`; `Jof idx lam j` is the set of
  reduced columns whose coalition contains player `j` (so `∑_{a ∈ Jof j} ζ_a` is the
  normalized height of row `j`).

Definitions only; no proofs.
-/

namespace CarrierSkel

open Finset

/-- Coefficients of `π(x) = (x_{p 0}, x_{p 1}, x_{p 2})`. -/
def coef33 (p : Fin 3 → Fin 6) (r : Fin 3) (j : Fin 6) : ℤ := if j = p r then 1 else 0

/-- Index of the outside trace of `T` in `vec33`. -/
def idx33 (p : Fin 3 → Fin 6) (T : Finset (Fin 6)) : Fin 8 :=
  ⟨(if p 0 ∈ T then 1 else 0) + 2 * (if p 1 ∈ T then 1 else 0) +
    4 * (if p 2 ∈ T then 1 else 0), by split_ifs <;> omega⟩

/-- Coefficients of `π(x) = (x_{z₁} - x_{z₂}, x_{p₁}, x_{p₂})`. -/
def coef42 (z₁ z₂ p₁ p₂ : Fin 6) (r : Fin 3) (j : Fin 6) : ℤ :=
  ![(if j = z₁ then 1 else 0) - (if j = z₂ then 1 else 0),
    if j = p₁ then 1 else 0, if j = p₂ then 1 else 0] r

/-- Index of the quotient column of `T` in `vec42`. -/
def idx42 (z₁ z₂ p₁ p₂ : Fin 6) (T : Finset (Fin 6)) : Fin 12 :=
  ⟨4 * ((if z₁ ∈ T then 1 else 0) + 1 - (if z₂ ∈ T then 1 else 0)) +
    (if p₁ ∈ T then 1 else 0) + 2 * (if p₂ ∈ T then 1 else 0), by split_ifs <;> omega⟩

variable {n L : ℕ}

/-- Kernel condition for the quotient map with coefficients `coef`. -/
def KerProp (S : Finset (Fin n)) (wt : Fin n → ℝ) (coef : Fin 3 → Fin n → ℤ) : Prop :=
  ∀ x : Fin n → ℝ, (∀ r, ∑ j, (coef r j : ℝ) * x j = 0) →
    ∃ a : ℝ, ∀ j, (j ∉ S → x j = 0) ∧ (j ∈ S → wt j = 0 → x j = a)

/-- `vec (idx T)` is the image `π(1_T)` of the column `1_T`. -/
def VecProp (vec : Fin L → Fin 3 → ℤ) (idx : Finset (Fin n) → Fin L)
    (coef : Fin 3 → Fin n → ℤ) : Prop :=
  ∀ (T : Finset (Fin n)) (r : Fin 3), (vec (idx T) r : ℝ) = ∑ j ∈ T, (coef r j : ℝ)

/-- Residual support of a certificate. -/
noncomputable def suppOf (lam : Finset (Fin n) → ℝ) : Finset (Finset (Fin n)) :=
  univ.filter fun T => lam T ≠ 0

/-- Reduced support. -/
noncomputable def selOf (idx : Finset (Fin n) → Fin L) (lam : Finset (Fin n) → ℝ) : Finset (Fin L) :=
  (suppOf lam).image idx

/-- Normalized reduced weights. -/
noncomputable def zetaOf (idx : Finset (Fin n) → Fin L) (lam : Finset (Fin n) → ℝ) (β : ℝ)
    (a : Fin L) : ℝ :=
  ∑ T ∈ (suppOf lam).filter (fun T => idx T = a), lam T / β

/-- Reduced columns whose coalition contains player `j`. -/
noncomputable def Jof (idx : Finset (Fin n) → Fin L) (lam : Finset (Fin n) → ℝ) (j : Fin n) :
    Finset (Fin L) :=
  ((suppOf lam).filter (fun T => j ∈ T)).image idx

end CarrierSkel
