import CarrierThreshold.CarrierSkel.DefsCommon
import CarrierThreshold.CarrierSkel.DefsPad
import CarrierThreshold.CarrierSkel.DefsCases
import CarrierThreshold.CarrierSkel.L26_ci_codim_one
import CarrierThreshold.CarrierSkel.L27_ci_pair
import CarrierThreshold.CarrierSkel.L60_ci_six_hard
import CarrierThreshold.CarrierSkel.L69_ci_five

/-!
# Lemma L70: `ci_le_six`

Group: final. Difficulty guess: medium. Uses: `ci_codim_one` (L26_ci_codim_one), `ci_pair` (L27_ci_pair), `ci_six_hard` (L60_ci_six_hard), `ci_five` (L69_ci_five).
-/

namespace CarrierSkel

open Finset
open Carrier (Core Exact slack carrierDiffs etaSet)

/-- Theorem 1 (note.md l. 31; Assembly l. 108–112): (CI) for every exact game with at most six
players.

**Proof hint.** `S.card + Sᶜ.card = n` (`Finset.card_compl`, `Fintype.card_fin`, `Finset.card_le_univ`) and `1 ≤
Sᶜ.card` (`S ≠ univ`: `Finset.compl_eq_empty_iff`/`Finset.nonempty_iff_ne_empty`). If `S.card =
2`: `ci_pair`. If `Sᶜ.card = 1`: `ci_codim_one`. Otherwise `S.card ≥ 3`, `Sᶜ.card ≥ 2`, so `n ∈
{5, 6}`: `interval_cases n`; for `n = 5`, `S.card = 3` and `ci_five`; for `n = 6`, `S.card ∈ {3,
4}` and `ci_six_hard`. -/
theorem ci_le_six {n : ℕ} (hn : n ≤ 6) {w : Finset (Fin n) → ℝ} (hw : Exact w) {ψ : Fin n → ℝ}
    (hψ : ψ ∈ Core w) {S : Finset (Fin n)} (hSu : S ≠ univ) (hS2 : 2 ≤ S.card) : CI w ψ S := by
  have hle := Finset.card_le_univ S
  rw [Fintype.card_fin] at hle
  have hsum : S.card + Sᶜ.card = n := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  have hcompl : 0 < Sᶜ.card := by
    rw [Finset.card_pos, Finset.nonempty_iff_ne_empty, Ne, Finset.compl_eq_empty_iff]
    exact hSu
  by_cases h2 : S.card = 2
  · exact ci_pair hw hψ h2 hSu
  by_cases h1 : Sᶜ.card = 1
  · exact ci_codim_one hw hψ hS2 h1
  rcases (show n = 5 ∨ n = 6 by omega) with rfl | rfl
  · exact ci_five hw hψ (by omega)
  · exact ci_six_hard hw hψ (by omega)

end CarrierSkel
