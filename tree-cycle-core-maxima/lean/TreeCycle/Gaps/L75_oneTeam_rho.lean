import TreeCycle.Gaps.DefsGraph
import TreeCycle.Gaps.DefsSimplex
import TreeCycle.Pilot.Main
import TreeCycle.Gaps.L73_oneTeam_core

/-!
# Gaps lemma L75: `oneTeam_rho`

Group: oneteam. Difficulty guess: easy. Uses: `oneTeam_core` (L73_oneTeam_core).

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `GAPS/check_lemma.sh` compares it with `GAPS/frozen/L75_oneTeam_rho.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Gaps

open Finset TriMarket TriMarket.Pilot

/-- thm:class(c) (paper l. 977–979): `ρ = 1/K` in the one-team market.

**Proof hint.** Uniform vector: `∑_(V × Unit) 1/K = (K · 1) · (1/K) = 1` (`Finset.sum_const`, `Finset.card_univ`, `Fintype.card_prod`, `Fintype.card_unit`, `K > 0` from `u₀`); `oneTeam_core`. Protection is `1/K * 1 ≤ 1/K`. Bound: `θ · K = ∑ θ · 1 ≤ ∑ p = 1` (`Finset.sum_le_sum`), so `θ ≤ 1/K` (`le_div_iff₀`). -/
theorem oneTeam_rho {V : Type*} [Fintype V] [DecidableEq V] {u₀ v₀ : V} (hne : u₀ ≠ v₀) :
    (fun _ : V × Unit => 1 / (Fintype.card V : ℝ)) ∈ (oneTeam u₀ v₀).core ∧
      ProtectedR (fun _ : V × Unit => 1) (1 / (Fintype.card V : ℝ))
        (fun _ : V × Unit => 1 / (Fintype.card V : ℝ)) ∧
      ∀ (θ : ℝ) (p : V × Unit → ℝ), p ∈ (oneTeam u₀ v₀).core →
        ProtectedR (fun _ : V × Unit => 1) θ p →
        θ ≤ 1 / (Fintype.card V : ℝ) := by
  haveI : Nonempty V := ⟨u₀⟩
  have hpos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hsumc : ∑ _i : V × Unit, (1 / (Fintype.card V : ℝ)) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_unit, nsmul_eq_mul]
    field_simp
    simp
  have hmemiff := oneTeam_core hne
  refine ⟨(hmemiff _).2 ⟨fun _ => by positivity, hsumc⟩, fun i => by simp, ?_⟩
  intro θ p hp hprot
  obtain ⟨_, hs⟩ := (hmemiff p).1 hp
  have h1 : ∑ _i : V × Unit, θ ≤ ∑ i, p i :=
    Finset.sum_le_sum fun i _ => by simpa using hprot i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_unit,
    nsmul_eq_mul, mul_one, Nat.cast_mul, Nat.cast_one, hs] at h1
  rw [le_div_iff₀ hpos]
  linarith

end TriMarket.Gaps
