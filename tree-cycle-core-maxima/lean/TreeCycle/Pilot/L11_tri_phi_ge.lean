import TreeCycle.Pilot.DefsTriangle

/-!
# Pilot lemma L11: `tri_phi_ge`

Group: triangle. Difficulty guess: medium. Uses: none.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L11_tri_phi_ge.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Pilot

open Finset TriMarket LexCore TriMarket.Pilot.Net

/-- Lemma `lem:triangle`: every coordinate of `φ` is at least `τ = 1/(3(q+1))`.

**Proof hint.** Paper: the smallest sector-2 coordinate at `L_s` is `1-(3s+2)τ ≥ τ` iff `(3s+3)τ ≤ 1` iff
`s ≤ q`; the sector-3 coordinate at `O_s` is `(3s-2)τ ≥ τ` (`s ≥ 1`); `1-2τ ≥ τ`;
`4-(3s-1)τ ≥ 3+4τ` (since `s ≤ q`). Case on `i`, `simp [phi]`, then with `hq : (s:ℚ) ≤ q`
(from `s.isLt`, `Nat.cast_le`) and `tau q * (3*(q+1)) = 1` (`unfold tau; field_simp`) finish with
`nlinarith`/`linarith`. `tau q > 0` by `positivity`. -/
theorem tri_phi_ge (q : ℕ) (i : Player (Lab q)) : tau q ≤ phi q i := by
  have hτ : tau q * (3 * ((q : ℚ) + 1)) = 1 := by
    unfold tau; field_simp
  have hτpos : 0 < tau q := by unfold tau; positivity
  have hq0 : (0 : ℚ) ≤ q := Nat.cast_nonneg _
  obtain ⟨a, t⟩ := i
  rcases t with s | k | k
  · have hs : (s.val : ℚ) ≤ q := by exact_mod_cast Nat.lt_succ_iff.mp s.isLt
    have hs0 : (0 : ℚ) ≤ s.val := Nat.cast_nonneg _
    fin_cases a <;> simp [phi] <;>
      nlinarith [mul_nonneg (sub_nonneg.2 hs) hτpos.le, mul_nonneg hs0 hτpos.le]
  · have hk : (k.val : ℚ) + 1 ≤ q := by exact_mod_cast Nat.succ_le_of_lt k.isLt
    have hk0 : (0 : ℚ) ≤ k.val := Nat.cast_nonneg _
    fin_cases a <;> simp [phi] <;>
      nlinarith [mul_nonneg (sub_nonneg.2 hk) hτpos.le, mul_nonneg hk0 hτpos.le]
  · fin_cases a <;> simp [phi] <;>
      nlinarith [mul_nonneg hq0 hτpos.le, mul_nonneg (Nat.cast_nonneg k.val) hτpos.le]

end TriMarket.Pilot
