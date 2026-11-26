import ResultsWave1.P6.Skel.RayData

/-!
# P6 skeleton: sanity checks (fully proved, not for the swarm; FROZEN)

* The symbolic game `vAff` and the symbolic traces of the certificate agree with the
  already certified rational computations `vtq`, `round (vtq q)` of `Translations.lean`
  at the seven spot-check points of the old `ray_*` theorems, and the formula vectors
  agree with the old `claimsFormula`.
* The checker is not vacuous: moving a piece to an interval where its trace is wrong makes
  `pieceOK` false; restricting a piece to an interior point keeps it true.
* The cited hypotheses of Part B are consistent with what is certified (Dietzenbacher's
  theorem applied to `v` gives `¬ LargeCore v`, also proved directly as `v_not_largeCore`),
  and their conclusions hold on a one-player game (their premises are satisfiable).
* `genQ` specializes to the certified two-generator game `v`.
-/

namespace P6.Skel.Sanity

open Finset P6 P6.Skel

set_option maxRecDepth 200000

/-- `vAff` agrees with the certified rational game `vtq` at the seven spot-check points. -/
theorem vAff_vtq : ∀ q ∈ ([0, 1/3, 2/3, 4/5, 1, 3/2, 3] : List ℚ), ∀ S : Finset (Fin 6),
    Aff.at (vAff S) q = vtq q S := by
  decide +kernel

/-- Piece number `k` of the certificate. -/
def pieceAt (k : ℕ) : Piece := allPieces.getD k ⟨.pt 0, [], []⟩

/-- The six pieces: `{0}, (0,2/3), {2/3}, (2/3,1), {1}, (1,∞)`. -/
theorem pieces_intervals : allPieces.map Piece.I =
    [.pt 0, .opn 0 (2/3), .pt (2/3), .opn (2/3) 1, .pt 1, .ray 1] := by
  decide +kernel

/-- The symbolic trace of piece `k`, evaluated at the rational point `q`, is the certified
rational computation `round (vtq q) j` for every round `j`. -/
def traceAgrees (k : ℕ) (q : ℚ) : Bool :=
  decide (∀ j ≤ (pieceAt k).certs.length,
    (round (vtq q) j).P = (before (pieceAt k).sts j).P ∧
      ∀ i, (round (vtq q) j).γ i = Aff.at ((before (pieceAt k).sts j).γ i) q)

theorem trace_agrees :
    (traceAgrees 0 0 && traceAgrees 1 (1/3) && traceAgrees 2 (2/3) && traceAgrees 3 (4/5) &&
      traceAgrees 4 1 && traceAgrees 5 (3/2) && traceAgrees 5 3) = true := by
  decide +kernel

/-- The formula vectors agree with the old `claimsFormula` at the spot-check points. -/
theorem formula_agrees :
    (∀ q ∈ ([0, 1/3, 2/3] : List ℚ), ∀ i, Aff.at (F1a i) q = claimsFormula q i) ∧
    (∀ q ∈ ([2/3, 4/5, 1] : List ℚ), ∀ i, Aff.at (F2a i) q = claimsFormula q i) ∧
    (∀ q ∈ ([1, 3/2, 3] : List ℚ), ∀ i, Aff.at (F3a i) q = claimsFormula q i) := by
  decide +kernel

/-- The checker rejects pieces moved to intervals where their trace is wrong, and accepts a
piece restricted to an interior point. -/
theorem checker_not_vacuous :
    pieceOK { pieceAt 1 with I := .opn 0 1 } = false ∧
    pieceOK { pieceAt 3 with I := .ray (2/3) } = false ∧
    pieceOK { pieceAt 0 with I := .pt (1/2) } = false ∧
    pieceOK { pieceAt 1 with I := .pt (1/2) } = true := by
  decide +kernel

/-- Consistency of the cited Dietzenbacher (2021) hypothesis with the certified results: it
implies `¬ LargeCore v`, which `v_not_largeCore` proves directly. -/
theorem cited_D_consistent (hD : CitedDietzenbacher2021) : ¬ LargeCore v := fun hL =>
  v_not_egalitarianStable
    (hD.egalitarianStable_of_large 6 (by norm_num) v (by simp [v, gen2, xs]) hL)

/-- The zero game on one player. -/
def g1 : Finset (Fin 1) → ℝ := fun _ => 0

lemma zero_mem_core_g1 : (0 : Fin 1 → ℝ) ∈ Core g1 :=
  ⟨fun S => by simp [g1, xs], by simp [g1, xs]⟩

/-- The premises and conclusions of the three cited theorems hold together on `g1`. -/
theorem g1_facts : g1 ∅ = 0 ∧ HasStableCore g1 ∧ LargeCore g1 ∧ IsExact g1 ∧
    EgalitarianStable g1 := by
  refine ⟨rfl, ⟨⟨0, zero_mem_core_g1⟩, ?_⟩, ?_, ?_, ?_⟩
  · intro y hy hyc
    exact absurd ⟨fun S => Finset.sum_nonneg (fun i _ => by simpa [g1] using hy.2 i), hy.1⟩ hyc
  · intro y hy
    refine ⟨0, zero_mem_core_g1, fun i => ?_⟩
    have := hy {i}
    simpa [g1, xs] using this
  · intro S
    exact ⟨0, zero_mem_core_g1, by simp [g1, xs]⟩
  · exact stable_of_nonpos (by norm_num) g1 (fun _ => le_refl 0) rfl

/-- `genQ` with `Q = {A, B}` is the certified game `v`. -/
theorem genQ_pair : genQ {Ar, Br} (Finset.insert_nonempty _ _) = v := by
  funext S
  simp [genQ, v, gen2]

end P6.Skel.Sanity
