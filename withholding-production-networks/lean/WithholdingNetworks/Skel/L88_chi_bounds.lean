import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.DefsDag
import WithholdingNetworks.Skel.L82_numCuts_le
import WithholdingNetworks.Skel.L83_numCuts_pos

/-!
# Lemma L88: `chi_bounds`

Group: dagcuts. Difficulty guess: easy. Uses: `numCuts_le` (L82_numCuts_le), `numCuts_pos` (L83_numCuts_pos).
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

private def mvSum (m R : ℕ) : MV m R → Fin R ⊕ (Fin m ⊕ (Fin m ⊕ Fin R))
  | .l σ => .inl σ
  | .u j => .inr (.inl j)
  | .v j => .inr (.inr (.inl j))
  | .r τ => .inr (.inr (.inr τ))

private def mvSumInv (m R : ℕ) : Fin R ⊕ (Fin m ⊕ (Fin m ⊕ Fin R)) → MV m R
  | .inl σ => .l σ
  | .inr (.inl j) => .u j
  | .inr (.inr (.inl j)) => .v j
  | .inr (.inr (.inr τ)) => .r τ

private lemma card_MV (m R : ℕ) : Fintype.card (MV m R) = R + (m + (m + R)) := by
  have e : MV m R ≃ Fin R ⊕ (Fin m ⊕ (Fin m ⊕ Fin R)) :=
    ⟨mvSum m R, mvSumInv m R, fun x => by cases x <;> rfl,
      fun x => by rcases x with σ | j | j | τ <;> rfl⟩
  rw [Fintype.card_congr e]
  simp only [Fintype.card_sum, Fintype.card_fin]

private lemma card_DV1 (m R : ℕ) : Fintype.card (DV 1 m R) = 2 + (2 * R + 2 * m) := by
  rw [show Fintype.card (DV 1 m R) = Fintype.card (Fin (1 + 1)) + Fintype.card (Fin 1 × MV m R)
    from Fintype.card_sum, Fintype.card_prod, card_MV]
  simp only [Fintype.card_fin]
  omega

/-- `1 ≤ χ_{m,R} ≤ 2^{2R+2m}` (paper l. 2130).

**Proof hint.** `numCuts_pos` and `numCuts_le` for the one-module network (`dsrc ≠ dsnk` as `0 ≠ 1` in `Fin 2`), with `Fintype.card (DV 1 m R) = 2 + (2R + 2m)` (`Fintype.card_sum`, `Fintype.card_prod`, card of `MV` via its `Fintype` instance: `R + m + m + R`). -/
theorem chi_bounds {m R : ℕ} :
    1 ≤ numCuts (dtl (k := 1) (m := m) (R := R)) dhd dsrc dsnk ∧
      numCuts (dtl (k := 1) (m := m) (R := R)) dhd dsrc dsnk ≤ 2 ^ (2 * R + 2 * m) := by
  have hst : (dsrc : DV 1 m R) ≠ dsnk := by
    simp [dsrc, dsnk, Fin.ext_iff]
  have hpos := numCuts_pos (dtl (k := 1) (m := m) (R := R)) dhd dsrc dsnk hst
  have hle := numCuts_le (dtl (k := 1) (m := m) (R := R)) dhd dsrc dsnk hst
  rw [card_DV1, show 2 + (2 * R + 2 * m) - 2 = 2 * R + 2 * m by omega] at hle
  exact ⟨hpos, hle⟩

end Withholding.Skel
