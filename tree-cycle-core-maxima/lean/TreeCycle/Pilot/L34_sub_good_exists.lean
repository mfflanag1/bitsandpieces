import TreeCycle.Pilot.DefsSubsidy
import TreeCycle.Pilot.L33_sub_thrCol_good

/-!
# Pilot lemma L34: `sub_good_exists`

Group: subsidy. Difficulty guess: easy. Uses: `sub_thrCol_good` (L33_sub_thrCol_good).

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L34_sub_good_exists.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Pilot

open Finset TriMarket LexCore TriMarket.Pilot.Net

/-- Proof of `prop:family`, 'Core allocations': for every label `r` and sector `a₀` there is a good colouring with `κ(r) = a₀` (the paper roots the incidence tree at `r`).

**Proof hint.** Take `κ = fun j => if j = r then a₀ else thrCol ℓ c j` (so `κ r = a₀` by `if_pos rfl`) with
`c = r + 1` if `r < ℓ`; `c = r - ℓ` if `ℓ ≤ r < 2ℓ`; `c = 0` if `r = 2ℓ`. In each case
`c ≤ ℓ` and `FreeLabel ℓ c r` hold (`unfold FreeLabel; omega`, using `r.isLt`); apply
`sub_thrCol_good`. -/
theorem sub_good_exists (ℓ : ℕ) (a₀ : Fin 3) (r : Fin (2 * ℓ + 1)) :
    ∃ κ : Fin (2 * ℓ + 1) → Fin 3, GoodColouring ℓ κ ∧ κ r = a₀ := by
  by_cases h1 : r.val < ℓ
  · refine ⟨fun j => if j = r then a₀ else thrCol ℓ (r.val + 1) j, ?_, by simp⟩
    exact sub_thrCol_good (c := r.val + 1) (by omega) (by unfold FreeLabel; omega) a₀
  · by_cases h2 : r.val < 2 * ℓ
    · refine ⟨fun j => if j = r then a₀ else thrCol ℓ (r.val - ℓ) j, ?_, by simp⟩
      exact sub_thrCol_good (c := r.val - ℓ) (by omega) (by unfold FreeLabel; omega) a₀
    · refine ⟨fun j => if j = r then a₀ else thrCol ℓ 0 j, ?_, by simp⟩
      exact sub_thrCol_good (c := 0) (by omega) (by unfold FreeLabel; omega) a₀

end TriMarket.Pilot
