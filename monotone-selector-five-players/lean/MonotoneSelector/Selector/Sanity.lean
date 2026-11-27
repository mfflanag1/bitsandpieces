import MonotoneSelector.Selector.Defs

/-!
# Sanity checks (fully proved)

1. The hypotheses of Theorem B are satisfiable on every topology, with unequal grand worths:
   sources `v = c 1_N` with `c = 1`, sinks with `c = 2` (each `c 1_N`, `c ≥ 0`, is exact).
2. The checker accepts a genuine certificate and rejects tampered data (changed multiplier,
   out-of-range label, missing certificate, extra certificate), by `decide +kernel`.
3. The table data: twenty topologies with nonempty blocks, union `N`, empty intersection;
   `i* = 0` is certified for every orbit; the undominated table of orbit 0 equals the one
   printed by the Python generator.
-/

namespace Selector.Sanity

open Finset PaddingHC Selector

/-! ## 1. Satisfiable hypotheses -/

/-- The game `c · 1_N`: worth `c` on `N`, `0` elsewhere. -/
noncomputable def gN (c : ℝ) (S : Finset (Fin 5)) : ℝ := if S = univ then c else 0

theorem gN_exact (c : ℝ) (hc : 0 ≤ c) : Exact (gN c) := by
  intro T
  have hi : ∃ i : Fin 5, T ≠ univ → i ∉ T := by
    by_cases hT : T = univ
    · exact ⟨0, fun h => absurd hT h⟩
    · obtain ⟨i, hi⟩ := not_forall.mp (fun h => hT (eq_univ_of_forall h))
      exact ⟨i, fun _ => hi⟩
  obtain ⟨i, hi⟩ := hi
  have hsum : ∀ S : Finset (Fin 5), ∑ p ∈ S, (Pi.single i c : Fin 5 → ℝ) p =
      if i ∈ S then c else 0 := fun S => by
    simp [Finset.sum_pi_single']
  refine ⟨Pi.single i c, ⟨?_, fun S => ?_⟩, ?_⟩
  · rw [hsum]; simp [gN]
  · rw [hsum]; unfold gN
    split_ifs with h1 h2 <;> simp_all
  · rw [hsum]; unfold gN
    by_cases hT : T = univ
    · simp [hT]
    · simp [hT, hi hT]

/-- Sources `1_N`, sinks `2 · 1_N`. -/
noncomputable def sampleFam (a : Fin 5) : Finset (Fin 5) → ℝ := gN (if a.val < 2 then 1 else 2)

theorem sample_hyps (Bl : Fin 2 → Fin 3 → Finset (Fin 5)) :
    (∀ a, Exact (sampleFam a)) ∧ (k23 sampleFam Bl).P1 ∧ (k23 sampleFam Bl).P2 ∧
      sampleFam 0 univ < sampleFam 2 univ := by
  refine ⟨fun a => gN_exact _ (by split_ifs <;> norm_num), ?_, ?_, ?_⟩
  · intro e U _
    obtain ⟨j, k⟩ := e
    have hj : j.val < 2 := j.isLt
    have hk : ¬ (2 + k.val < 2) := by omega
    simp only [k23, sampleFam, gN, r, q, hj, hk, if_true, if_false]
    split_ifs <;> norm_num
  · intro e U hU
    obtain ⟨j, k⟩ := e
    have hne : U ≠ univ := fun h => hU (h ▸ subset_univ _)
    simp [k23, sampleFam, gN, hne]
  · simp [sampleFam, gN]

/-- The hypotheses of `CStarVertices` hold for a family on each of the twenty topologies. -/
theorem theoremB_hyps_satisfiable (t : Fin 20) :
    (∀ a, Exact (sampleFam a)) ∧ (k23 sampleFam (topo t)).P1 ∧ (k23 sampleFam (topo t)).P2 :=
  ⟨(sample_hyps (topo t)).1, (sample_hyps (topo t)).2.1, (sample_hyps (topo t)).2.2.1⟩

/-! ## 2. The checker on a genuine and on tampered certificates

Orbit 0, `i* = 0`, `j = 0`, vertex 3 (`λ = 1` on `{2}` and on `{0,1,3,4}`): one required case,
choice `(r_0, q_2)`; certificate `D = 1`, rows `E1 4 27`, `E2 4 27` (`-1`), `W 4 27 4`,
`P2 0 1 4` (`-1`), `P2 1 1 4`, `P2 1 2 4` (`-1`). -/

theorem vertex3 : vertexData.getD 3 [] = [(4, 1, 1), (27, 1, 1)] := by decide +kernel

theorem genuine :
    checkRange vertexData [1, 7, 11, 7, 2, 19] 0 0 3 4
      [[1, 132832, 198369, 141026, 204868, 139340, 204940]] = true := by decide +kernel

/-- First multiplier changed from `1` to `2`. -/
theorem tampered_multiplier :
    checkRange vertexData [1, 7, 11, 7, 2, 19] 0 0 3 4
      [[1, 263904, 198369, 141026, 204868, 139340, 204940]] = false := by decide +kernel

/-- Label `E1 4 27` changed to the out-of-range `E1 5 27`. -/
theorem tampered_label :
    checkRange vertexData [1, 7, 11, 7, 2, 19] 0 0 3 4
      [[1, 132840, 198369, 141026, 204868, 139340, 204940]] = false := by decide +kernel

theorem missing_certificate :
    checkRange vertexData [1, 7, 11, 7, 2, 19] 0 0 3 4 [] = false := by decide +kernel

theorem extra_certificate :
    checkRange vertexData [1, 7, 11, 7, 2, 19] 0 0 3 4
      [[1, 132832, 198369, 141026, 204868, 139340, 204940],
       [1, 132832, 198369, 141026, 204868, 139340, 204940]] = false := by decide +kernel

/-! ## 3. Table data -/

/-- Twenty topologies, six blocks each, nonempty, with union `N` and empty intersection
(part of the definition of the sharp class, Section 3.4). -/
theorem orbit_masks_shape :
    orbitMasks.length = 20 ∧
    orbitMasks.all (fun Bm => Bm.length == 6 && Bm.all (fun m => 0 < m && m < 31) &&
      Bm.foldl (· ||| ·) 0 == 31 && Bm.foldl (· &&& ·) 31 == 0) = true := by decide +kernel

/-- `i* = 0` is certified in every orbit (Table `tab:orbits`). -/
theorem istar0_certified : ∀ t : Fin 20, (0 : Fin 5) ∈ certifiedIstar.getD t [] := by decide

/-- The Lean undominated table for orbit 0, `i* = 0`, `j = 0` equals the generator's. -/
theorem undom_orbit0 :
    undomTable [1, 7, 11, 7, 2, 19] 0 0 =
      [[0], [0], [0], [0], [0], [0], [0], [0, 2, 3], [0], [0], [0], [0], [0], [0], [0],
       [0, 1, 2, 3], [0], [0], [0], [0], [0], [0], [0], [0, 2, 3], [0], [0], [0], [0, 4], [0],
       [0], [0], [0, 1, 2, 3, 4]] := by decide +kernel

end Selector.Sanity
