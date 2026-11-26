import ResultsWave1.P6.Skel.Defs
import ResultsWave1.P6.Skel.L13_round_eq
import ResultsWave1.P6.Skel.L15_itv_meets

/-!
# Skeleton lemma L18: `piece_groups`

Group: ray. Difficulty guess: medium. Uses: `round_eq` (L13_round_eq), `itv_meets` (L15_itv_meets).

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L18_piece_groups.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace P6.Skel

open Finset P6

private lemma or_not_elim {b x : Bool} (h : (!b || x) = true) (hb : b = true) :
    x = true := by
  rw [hb] at h
  simpa using h

/-- Proposition 3, proof (l. 513–515): the round groups `56|13|24`, `56|1|234`, `15|36|24` on the three open ranges, on one checked piece.

**Proof hint.** `simp only [pieceOK, groupsOK, groupsAre, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hp`. For `0 < t < 2/3`: `itv_meets` gives `p.I.meetsGt 0 = true` and `p.I.meetsLt (2/3) = true`, so the first disjunct is excluded and `groupsAre` holds: `k = 3`, `(before p.sts 1).P = {4,5}`, `(before p.sts 2).P = {0,2,4,5}`. Then `round_eq hR ht 1 (by omega)` and `round_eq hR ht 2 (by omega)`, and `(evalSt st t).P = st.P` (`rfl`). -/
theorem piece_groups {p : Piece} {t : ℝ} (hp : pieceOK p = true) (ht : p.I.Mem t) :
    (0 < t → t < 2/3 → p.certs.length = 3 ∧ (round (vt t) 1).P = {4, 5} ∧
      (round (vt t) 2).P = {0, 2, 4, 5}) ∧
    (2/3 < t → t < 1 → p.certs.length = 3 ∧ (round (vt t) 1).P = {4, 5} ∧
      (round (vt t) 2).P = {0, 4, 5}) ∧
    (1 < t → p.certs.length = 3 ∧ (round (vt t) 1).P = {0, 4} ∧
      (round (vt t) 2).P = {0, 2, 4, 5}) := by
  simp only [pieceOK, Bool.and_eq_true] at hp
  obtain ⟨⟨⟨hR, -⟩, -⟩, hG⟩ := hp
  unfold groupsOK at hG
  rw [Bool.and_eq_true, Bool.and_eq_true] at hG
  obtain ⟨⟨hA, hB⟩, hC⟩ := hG
  have gA : ∀ P1 P2 : Finset (Fin 6), groupsAre p P1 P2 = true →
      p.certs.length = 3 ∧ (round (vt t) 1).P = P1 ∧ (round (vt t) 2).P = P2 := by
    intro P1 P2 h
    simp only [groupsAre, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hL, h1⟩, h2⟩ := h
    refine ⟨hL, ?_, ?_⟩
    · rw [round_eq hR ht 1 (by omega)]
      exact h1
    · rw [round_eq hR ht 2 (by omega)]
      exact h2
  refine ⟨fun h0 h23 => ?_, fun h23 h1 => ?_, fun h1 => ?_⟩
  · have m1 : p.I.meetsGt 0 = true := (itv_meets p.I 0 ht).2.2.2 (by push_cast; exact h0)
    have m2 : p.I.meetsLt (2/3) = true := (itv_meets p.I (2/3) ht).2.2.1 (by push_cast; exact h23)
    exact gA _ _ (or_not_elim hA (by simp [m1, m2]))
  · have m1 : p.I.meetsGt (2/3) = true := (itv_meets p.I (2/3) ht).2.2.2 (by push_cast; exact h23)
    have m2 : p.I.meetsLt 1 = true := (itv_meets p.I 1 ht).2.2.1 (by push_cast; exact h1)
    exact gA _ _ (or_not_elim hB (by simp [m1, m2]))
  · have m : p.I.meetsGt 1 = true := (itv_meets p.I 1 ht).2.2.2 (by push_cast; exact h1)
    exact gA _ _ (or_not_elim hC m)

end P6.Skel
