import ResultsWave1.P6.Skel.Defs
import ResultsWave1.P6.Skel.L13_round_eq

/-! # Lemma L14: `piece_terminal` -/

namespace P6.Skel

open Finset P6

/-- On a checked piece, the last certified round is the terminal round `k̄` of `v_t`.

**Proof hint.** `simp only [pieceOK, terminalOK, Bool.and_eq_true, decide_eq_true_eq] at hp`; take `roundsOK p = true` and the three terminal facts. `refine ⟨h1, ?_, fun j hj1 hjk => ?_⟩`; rewrite `round (vt t) j` with `round_eq hR ht j (by omega)`; `(evalSt st t).P = st.P` is `rfl`. -/
theorem piece_terminal {p : Piece} {t : ℝ} (hp : pieceOK p = true) (ht : p.I.Mem t) :
    IsTerminal (vt t) p.certs.length := by
  simp only [pieceOK, terminalOK, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hp
  obtain ⟨hR, h1, hL, hmin, -, -⟩ := hp
  refine ⟨h1, ?_, fun j hj1 hjk => ?_⟩
  · rw [round_eq hR ht _ le_rfl]
    exact hL
  · rw [round_eq hR ht j (by omega)]
    exact hmin j hjk hj1

end P6.Skel
