import TreeCycle.Gaps.DefsGraph
import TreeCycle.Gaps.DefsSimplex

/-!
# Gaps: sanity checks (fully proved, not for the swarm)

* The hypotheses of the main theorems are satisfiable: the triangle `⊤` on `Fin 3` is not
  acyclic, an explicit injective cycle exists in it, and `⊤` on `Fin 2` is connected.
* The cycle market `M_(G,q)` encodes the paper's construction: on the 4-cycle `0-1-2-3`
  (`n = 1`, one subdivision), the cycle edges carry `A`, `C`, `diag D`, `B` and the
  chords `0-2`, `1-3` carry zero; `D` is the column maximum of `B`.
* The simplex coordinates of `prop:simplex` on the paper's allocations for `q = 1`: `φ` and
  `p*` (Table `tab:small-protection`) are in the standard simplex and are recovered.
-/

namespace TriMarket.Gaps.Sanity

open Finset TriMarket TriMarket.Pilot TriMarket.Gaps

/-- `thm:class`(a) applies to the triangle: `⊤` on three sectors contains a cycle. -/
theorem top3_not_acyclic : ¬ (⊤ : SimpleGraph (Fin 3)).IsAcyclic := by
  intro h
  refine h (SimpleGraph.Walk.cons (v := 1) (by decide)
    (SimpleGraph.Walk.cons (v := 2) (by decide) (SimpleGraph.Walk.cons (v := 0) (by decide) .nil))) ?_
  rw [SimpleGraph.Walk.cons_isCycle_iff]
  exact ⟨by rw [SimpleGraph.Walk.isPath_def]; decide, by decide⟩

/-- The cycle hypotheses `hc`, `hadj` of the cycle lemmas are satisfiable. -/
theorem cycle_hyps : Function.Injective (id : Fin 3 → Fin 3) ∧
    ∀ k : Fin 3, (⊤ : SimpleGraph (Fin 3)).Adj (id k) (id (finRotate 3 k)) :=
  ⟨Function.injective_id, by decide⟩

/-- The 4-cycle `0-1-2-3-0` (`cycleGraph`-like hypotheses). -/
theorem cycle4_hyps : Function.Injective (id : Fin 4 → Fin 4) ∧
    ∀ k : Fin 4, (⊤ : SimpleGraph (Fin 4)).Adj (id k) (id (finRotate 4 k)) :=
  ⟨Function.injective_id, by decide⟩

/-- `thm:class`(c) example: `⊤` on two sectors is connected with `K = 2`. -/
theorem top2_connected : (⊤ : SimpleGraph (Fin 2)).Connected ∧ 2 ≤ Fintype.card (Fin 2) :=
  ⟨SimpleGraph.connected_top, by simp⟩

/-! ## The encoding of `M_(G,q)` on the 4-cycle, `q = 1`, `n = 1` -/

theorem mcyc_edge01 : (Mcyc 1 1 (id : Fin 4 → Fin 4)).A 0 1 = fun i j => (triA i j : ℝ) := by
  funext i j; simp [Mcyc, cycE, Fin.sum_univ_four]

theorem mcyc_edge12 : (Mcyc 1 1 (id : Fin 4 → Fin 4)).A 1 2 = fun i j => (triC i j : ℝ) := by
  funext i j; simp [Mcyc, cycE, Fin.sum_univ_four]

theorem mcyc_edge23 :
    (Mcyc 1 1 (id : Fin 4 → Fin 4)).A 2 3 = fun i j => if i = j then Dcol i else 0 := by
  funext i j; simp [Mcyc, cycE, Fin.sum_univ_four]

theorem mcyc_edge30 : (Mcyc 1 1 (id : Fin 4 → Fin 4)).A 3 0 = fun i j => (triB j i : ℝ) := by
  funext i j; simp [Mcyc, cycE, Fin.sum_univ_four]

theorem mcyc_reverse_and_chords :
    (Mcyc 1 1 (id : Fin 4 → Fin 4)).A 1 0 = 0 ∧ (Mcyc 1 1 (id : Fin 4 → Fin 4)).A 0 3 = 0 ∧
      (Mcyc 1 1 (id : Fin 4 → Fin 4)).A 0 2 = 0 ∧ (Mcyc 1 1 (id : Fin 4 → Fin 4)).A 1 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext i j <;> simp [Mcyc, Fin.sum_univ_four]

/-- `D` is the column maximum of `B` for `q = 1` (labels `L₀, L₁, O₁, R₁`): `B ≤ D` and
`D_j = 2` exactly on `O₁, L₁`, the sector-3 labels of `P_1`. -/
theorem dcol_colmax : ∀ i j : Lab 1, (triB i j : ℚ) ≤ 2 ∧ (triB i j = 0 ∨ triB i j = 2) := by
  decide +kernel

theorem dcol_values :
    Dcol (Lab.L (0 : Fin 2)) = 0 ∧ Dcol (Lab.L (1 : Fin 2)) = 2 ∧
      Dcol (Lab.O (0 : Fin 1)) = 2 ∧ Dcol (Lab.R (0 : Fin 1)) = 0 := by
  simp [Dcol]

theorem pq1 : Pq 1 = {(Lab.O 0, Lab.R 0, Lab.L 1), (Lab.L 0, Lab.L 0, Lab.O 0)} := by
  decide +kernel

/-! ## Simplex coordinates on the paper's allocations, `q = 1` -/

theorem phi1_coords : coordsOf 1 (toParams 1 (phi 1)) ∈ stdSimplex ℚ (SIdx 1) := by
  unfold stdSimplex; decide +kernel

theorem phi1_recovered :
    ∀ i, alloc 1 (paramsOf 1 (coordsOf 1 (toParams 1 (phi 1)))) i = phi 1 i := by
  decide +kernel

theorem pstar1_coords : coordsOf 1 (toParams 1 (pstar 1)) ∈ stdSimplex ℚ (SIdx 1) := by
  unfold stdSimplex; decide +kernel

theorem pstar1_recovered :
    ∀ i, alloc 1 (paramsOf 1 (coordsOf 1 (toParams 1 (pstar 1)))) i = pstar 1 i := by
  decide +kernel

/-- `p*` for `q = 1` has the parameters of the proof of `prop:rho-triangle`
(`α = 1/10`, `l₀ = h = d = r = 1/5`, `e = f = 0`). -/
theorem pstar1_coords_values :
    coordsOf 1 (toParams 1 (pstar 1)) (Sum.inl ()) = 1 / 5 ∧
      coordsOf 1 (toParams 1 (pstar 1)) (Sum.inr (Sum.inl ())) = 1 / 5 ∧
      coordsOf 1 (toParams 1 (pstar 1)) (Sum.inr (Sum.inr (Sum.inr ()))) = 1 / 5 := by
  decide +kernel

end TriMarket.Gaps.Sanity
