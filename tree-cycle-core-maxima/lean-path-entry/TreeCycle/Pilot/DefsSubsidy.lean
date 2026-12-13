import TreeCycle.Pilot.DefsCommon

/-!
# Pilot: definitions for the subsidy family `M^ℓ`, all `ℓ` (no proofs)

Section 6.4 of the tree–cycle paper (`eq:family`, `prop:family`, `eq:colorwitness`).
Labels `J = {0, …, 2ℓ} = Fin (2ℓ+1)`; sectors `0, 1, 2` here are sectors `1, 2, 3`.

This file is FROZEN: the check script compares its hash.
-/

namespace TriMarket.Pilot

open Finset TriMarket

/-- Third label of the special team `e_s`: `2ℓ` for `s = 0`, `s - 1` otherwise. -/
def e3 (ℓ s : ℕ) : ℕ := if s = 0 then 2 * ℓ else s - 1

lemma e3_lt (ℓ s : ℕ) (hs : s < ℓ) : e3 ℓ s < 2 * ℓ + 1 := by
  unfold e3; split <;> omega

/-- The special teams (`eq:family`): `e_0 = (0, ℓ, 2ℓ)`, `e_s = (s, ℓ+s, s-1)`,
`1 ≤ s ≤ ℓ-1`. -/
def spec (ℓ : ℕ) (s : Fin ℓ) : Team (Fin (2 * ℓ + 1)) :=
  (⟨s.val, by omega⟩, ⟨ℓ + s.val, by omega⟩, ⟨e3 ℓ s.val, e3_lt ℓ s.val s.isLt⟩)

/-- `A`: identity, plus `A(j₁,j₂) = 2` for every special team `(j₁,j₂,j₃)`. -/
def subA (ℓ : ℕ) (i j : Fin (2 * ℓ + 1)) : ℚ :=
  if i = j then 1 else if ∃ s : Fin ℓ, (spec ℓ s).1 = i ∧ (spec ℓ s).2.1 = j then 2 else 0

/-- `B`: identity, plus `B(j₁,j₃) = 1` for every special team. -/
def subB (ℓ : ℕ) (i k : Fin (2 * ℓ + 1)) : ℚ :=
  if i = k then 1 else if ∃ s : Fin ℓ, (spec ℓ s).1 = i ∧ (spec ℓ s).2.2 = k then 1 else 0

/-- `C`: identity, plus `C(j₂,j₃) = 2` for every special team. -/
def subC (ℓ : ℕ) (j k : Fin (2 * ℓ + 1)) : ℚ :=
  if j = k then 1 else if ∃ s : Fin ℓ, (spec ℓ s).2.1 = j ∧ (spec ℓ s).2.2 = k then 2 else 0

/-- The market `M^ℓ` (`eq:family`). -/
def Msub (ℓ : ℕ) : Market (Fin (2 * ℓ + 1)) := ⟨subA ℓ, subB ℓ, subC ℓ⟩

/-- The matching `P` formed by the `ℓ` special teams. -/
def Psp (ℓ : ℕ) : Finset (Team (Fin (2 * ℓ + 1))) := univ.image (spec ℓ)

/-- The protected allocation of least total in the proof of `prop:family`: `1` to every
player and a further `2` to the sector-1 player of each special team. -/
def ystar (ℓ : ℕ) : Player (Fin (2 * ℓ + 1)) → ℚ := fun i =>
  1 + if i.1 = 0 ∧ ∃ s : Fin ℓ, (spec ℓ s).1 = i.2 then 2 else 0

/-- A colouring `κ` of the labels by sectors is good if in every special team at least two
of the three labels are coloured by their own sector (proof of `prop:family`). -/
def GoodColouring (ℓ : ℕ) (κ : Fin (2 * ℓ + 1) → Fin 3) : Prop :=
  ∀ s : Fin ℓ,
    (κ (spec ℓ s).1 = 0 ∧ κ (spec ℓ s).2.1 = 1) ∨ (κ (spec ℓ s).1 = 0 ∧ κ (spec ℓ s).2.2 = 2) ∨
      (κ (spec ℓ s).2.1 = 1 ∧ κ (spec ℓ s).2.2 = 2)

/-- The colouring witness (`eq:colorwitness`): `x_(a,j) = 1{a = a₀} + 2·1{κ(j) = a}`. -/
def colWit (ℓ : ℕ) (κ : Fin (2 * ℓ + 1) → Fin 3) (a₀ : Fin 3) :
    Player (Fin (2 * ℓ + 1)) → ℚ := fun i =>
  (if i.1 = a₀ then 1 else 0) + 2 * (if κ i.2 = i.1 then 1 else 0)

/-- An explicit threshold colouring with cut `c` (used only as a proof device):
labels `ℓ, …, 2ℓ-1` get colour `1`, label `2ℓ` gets `2`, labels `j < ℓ` get `0` if
`c ≤ j` and `2` if `j < c`. -/
def thrCol (ℓ c : ℕ) (j : Fin (2 * ℓ + 1)) : Fin 3 :=
  if ℓ ≤ j.val ∧ j.val < 2 * ℓ then 1 else if j.val = 2 * ℓ then 2 else if c ≤ j.val then 0 else 2

/-- Labels whose colour may be changed in `thrCol ℓ c` without breaking goodness. -/
def FreeLabel (ℓ c : ℕ) (r : Fin (2 * ℓ + 1)) : Prop :=
  (1 ≤ c ∧ r.val + 1 = c) ∨ (c < ℓ ∧ r.val = ℓ + c) ∨ (c = 0 ∧ r.val = 2 * ℓ)

end TriMarket.Pilot

