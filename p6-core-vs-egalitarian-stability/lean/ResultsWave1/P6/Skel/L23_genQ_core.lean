import ResultsWave1.P6.Skel.Defs

/-!
# Skeleton lemma L23: `genQ_core`

Group: lemma. Difficulty guess: medium. Uses: none.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L23_genQ_core.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace P6.Skel

open Finset P6

/-- **Lemma 3** (l. 275–289), general finite `Q`: `v(∅) = 0`, `v(N) = τ`, `Q ⊆ Core(v)`, and `v` is exact.

**Proof hint.** `genQ Q hQ S = Q.inf' hQ (fun q => xs q S)`. (∅) every `xs q ∅ = 0`, so `Finset.inf'_const` after `simp [xs]` (or `le_antisymm` with `Finset.inf'_le` and `Finset.le_inf'`). (N) `le_antisymm (Finset.inf'_le _ hq0 |>.trans_eq (hτ _ hq0)) (Finset.le_inf' _ _ fun q hq => (hτ q hq).ge)` with `hq0` from `hQ`. (core) `⟨fun S => Finset.inf'_le _ hq, by rw [hτ q hq, (N)]⟩`. (exact) for `S`, `Finset.exists_mem_eq_inf'` gives `q ∈ Q` with `inf' = xs q S`; use that `q`. -/
theorem genQ_core {n : ℕ} (Q : Finset (Fin n → ℝ)) (hQ : Q.Nonempty) {τ : ℝ}
    (hτ : ∀ q ∈ Q, xs q univ = τ) :
    genQ Q hQ ∅ = 0 ∧ genQ Q hQ univ = τ ∧ (∀ q ∈ Q, q ∈ Core (genQ Q hQ)) ∧
      IsExact (genQ Q hQ) := by
  have hS0 : genQ Q hQ ∅ = 0 := by
    simp [genQ, xs]
  have hU : genQ Q hQ univ = τ := by
    obtain ⟨q0, hq0⟩ := hQ
    apply le_antisymm
    · exact (Finset.inf'_le (fun q => xs q univ) hq0).trans_eq (hτ _ hq0)
    · exact Finset.le_inf' ⟨q0, hq0⟩ _ (fun q hq => (hτ q hq).ge)
  have hcore : ∀ q ∈ Q, q ∈ Core (genQ Q hQ) := by
    intro q hq
    refine ⟨fun S => Finset.inf'_le (fun q => xs q S) hq, ?_⟩
    rw [hτ q hq, hU]
  refine ⟨hS0, hU, hcore, ?_⟩
  intro S
  obtain ⟨q, hq, hqeq⟩ := Finset.exists_mem_eq_inf' hQ (fun q => xs q S)
  exact ⟨q, hcore q hq, hqeq.symm⟩

end P6.Skel
