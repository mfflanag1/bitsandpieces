import ResultsWave1.P6.Skel.Defs
import ResultsWave1.P6.Skel.L13_round_eq
import ResultsWave1.P6.Skel.L07_eqOn_sound
import ResultsWave1.P6.Skel.L15_itv_meets
import ResultsWave1.P6.Skel.L16_rayF_eval

/-!
# Skeleton lemma L17: `piece_claims`

Group: ray. Difficulty guess: medium. Uses: `round_eq` (L13_round_eq), `eqOn_sound` (L07_eqOn_sound), `itv_meets` (L15_itv_meets), `rayF_eval` (L16_rayF_eval).

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L17_piece_claims.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace P6.Skel

open Finset P6

private lemma or_not_elim {b x : Bool} (h : (!b || x) = true) (hb : b = true) :
    x = true := by
  rw [hb] at h
  simpa using h

/-- Proposition 3, claims formula, on one checked piece.

**Proof hint.** `simp only [pieceOK, specOK, eqVecOn, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hp`. `claims (vt t) k i = (round (vt t) k).γ i`, rewrite with `round_eq hR ht k le_rfl`, so it is `Aff.eval ((before p.sts k).γ i) t`. For the first range: `t ≤ 2/3` gives `p.I.meetsLe (2/3) = true` by `(itv_meets p.I (2/3) ht).1` (cast: `((2/3 : ℚ) : ℝ) = 2/3` by `norm_num`), so the disjunction yields `∀ i, eqOn p.I (g i) (F1a i) = true`; then `eqOn_sound` and `(rayF_eval t i).1`. Same for the other two ranges (`meetsGe` and `meetsLe`). -/
theorem piece_claims {p : Piece} {t : ℝ} (hp : pieceOK p = true) (ht : p.I.Mem t) :
    (t ≤ 2/3 → ∀ i, claims (vt t) p.certs.length i = rayF1 t i) ∧
    (2/3 ≤ t → t ≤ 1 → ∀ i, claims (vt t) p.certs.length i = rayF2 t i) ∧
    (1 ≤ t → ∀ i, claims (vt t) p.certs.length i = rayF3 t i) := by
  simp only [pieceOK, Bool.and_eq_true] at hp
  obtain ⟨⟨⟨hR, -⟩, hS⟩, -⟩ := hp
  unfold specOK at hS
  rw [Bool.and_eq_true, Bool.and_eq_true] at hS
  obtain ⟨⟨hA, hB⟩, hC⟩ := hS
  have key : ∀ (F : Fin 6 → Aff) (Rv : Fin 6 → ℝ),
      eqVecOn p.I (before p.sts p.certs.length).γ F = true →
      (∀ i, Aff.eval (F i) t = Rv i) → ∀ i, claims (vt t) p.certs.length i = Rv i := by
    intro F Rv hE hRv i
    have hE' := of_decide_eq_true (by unfold eqVecOn at hE; exact hE)
    have e := eqOn_sound (hE' i) ht
    show (round (vt t) p.certs.length).γ i = Rv i
    rw [round_eq hR ht p.certs.length le_rfl]
    exact e.trans (hRv i)
  refine ⟨fun h23 => ?_, fun h23 h1 => ?_, fun h1 => ?_⟩
  · exact key F1a (rayF1 t)
      (or_not_elim hA ((itv_meets p.I (2/3) ht).1 (by push_cast; exact h23)))
      (fun i => (rayF_eval t i).1)
  · have m2 := (itv_meets p.I (2/3) ht).2.1 (by push_cast; exact h23)
    have m3 := (itv_meets p.I 1 ht).1 (by push_cast; exact h1)
    exact key F2a (rayF2 t) (or_not_elim hB (by simp [m2, m3])) (fun i => (rayF_eval t i).2.1)
  · exact key F3a (rayF3 t)
      (or_not_elim hC ((itv_meets p.I 1 ht).2.1 (by push_cast; exact h1)))
      (fun i => (rayF_eval t i).2.2)

end P6.Skel
