import MonotoneSelector.Selector.Classes
import MonotoneSelector.Selector.Sanity
import MonotoneSelector.Selector.L42_gmin_le
import MonotoneSelector.Selector.L43_balanced_empty
import MonotoneSelector.Selector.L44_exact_balanced
import MonotoneSelector.Selector.L45_P1_grand
import MonotoneSelector.Selector.L46_shift_mem_core
import MonotoneSelector.Selector.L47_envStar_ge
import MonotoneSelector.Selector.L48_envW_ge
import MonotoneSelector.Selector.L49_shift_arcs

/-!
# Theorems B, C, C* of the five-player selector note, assembled

Every theorem below is proved from the lemma files `L01`–`L49` and, for Theorem B, from the
kernel-checked certificate data (`Data/*.lean`, `decide +kernel`) through `Classes.lean`. See
`STATEMENTS.md` for the map to the paper and the list of what is and is not formalized.
-/

namespace Selector.Main

open Finset PaddingHC Selector

/-! ## Theorems C and C* (Section 3.3), any number of players, any finite digraph -/

/-- **Theorem `thm:C`.** A block family of balanced games satisfying (P1) whose envelope game
`W` (`W(S) = max_k v^k(S)`, `W(N) = min_k G_k`) is balanced is safe. No exactness, (P2) or
condition on the blocks or grand worths is needed. (`0 < n`: the proof picks a player.) -/
theorem theoremC {n : ℕ} {ι E : Type*} [Fintype ι] [Nonempty ι] (F : BlockFamily n ι E)
    (hn : 0 < n) (hbal : ∀ k, Balanced (F.v k)) (hP1 : F.P1) (hW : Balanced F.envW) :
    F.Safe := by
  obtain ⟨y, hy⟩ := hW
  exact ⟨fun k => shiftPt y ⟨0, hn⟩ (F.G k - F.gmin),
    fun k => shift_mem_core F _ ⟨0, hn⟩ k y hy (by simp [BlockFamily.envW])
      (balanced_empty _ (hbal k)) (fun S h1 h2 => envW_ge F ⟨0, hn⟩ k S h1 h2),
    fun e i _ => shift_arcs F hP1 y ⟨0, hn⟩ e i⟩

/-- **Theorem `thm:Cstar`.** A block family of balanced games satisfying (P1) whose shifted
envelope `W_{i*}` is balanced (condition `(c*_{i*})`) is safe. -/
theorem theoremCstar {n : ℕ} {ι E : Type*} [Fintype ι] [Nonempty ι] (F : BlockFamily n ι E)
    (hbal : ∀ k, Balanced (F.v k)) (hP1 : F.P1) (istar : Fin n)
    (hW : Balanced (F.envStar istar)) : F.Safe := by
  obtain ⟨y, hy⟩ := hW
  exact ⟨fun k => shiftPt y istar (F.G k - F.gmin),
    fun k => shift_mem_core F _ istar k y hy (by simp [BlockFamily.envStar])
      (balanced_empty _ (hbal k)) (fun S h1 h2 => envStar_ge F istar k S h1 h2),
    fun e i _ => shift_arcs F hP1 y istar e i⟩

/-! ## Theorem B (Section 4), the twenty sharp `K_{2,3}` classes -/

/-- **Theorem `thm:B`, certificate part.** For each of the twenty topologies of Table
`tab:orbits` and each certified `i*` (always including `i* = 0`), every family of five exact
games satisfying (P1) and (P2) on every arc, with arbitrary grand worths, has a shifted
envelope `W_{i*}` satisfying `Σ_S λ_S W_{i*}(S) ≤ W_{i*}(N)` at each of the 1,291 listed
vertices `λ` of `Λ`. -/
theorem theoremB_vertices (t : Fin 20) (istar : Fin 5) (h : istar ∈ certifiedIstar.getD t []) :
    CStarVertices (topo t) istar := by
  fin_cases t
  exacts [Classes.orbit_00 istar h,
      Classes.orbit_01 istar h,
      Classes.orbit_02 istar h,
      Classes.orbit_03 istar h,
      Classes.orbit_04 istar h,
      Classes.orbit_05 istar h,
      Classes.orbit_06 istar h,
      Classes.orbit_07 istar h,
      Classes.orbit_08 istar h,
      Classes.orbit_09 istar h,
      Classes.orbit_10 istar h,
      Classes.orbit_11 istar h,
      Classes.orbit_12 istar h,
      Classes.orbit_13 istar h,
      Classes.orbit_14 istar h,
      Classes.orbit_15 istar h,
      Classes.orbit_16 istar h,
      Classes.orbit_17 istar h,
      Classes.orbit_18 istar h,
      Classes.orbit_19 istar h]

/-- Theorem `thm:B` at `i* = 0`, for all twenty classes. -/
theorem theoremB_istar0 (t : Fin 20) : CStarVertices (topo t) 0 :=
  theoremB_vertices t 0 (by fin_cases t <;> decide)

/-- **Theorem `thm:B`.** With the Bondareva–Shapley theorem and the vertex reduction (both cited
by the paper, not formalized here) as hypotheses: condition `(c*_{i*})` holds, i.e. `W_{i*}` is
balanced, and consequently (Theorem `thm:Cstar`) every such family is safe. -/
theorem theoremB (hBS : BondarevaShapley5) (hVR : VertexReduction) (t : Fin 20) (istar : Fin 5)
    (h : istar ∈ certifiedIstar.getD t []) (v : Fin 5 → Finset (Fin 5) → ℝ)
    (hex : ∀ a, Exact (v a)) (hP1 : (k23 v (topo t)).P1) (hP2 : (k23 v (topo t)).P2) :
    Balanced ((k23 v (topo t)).envStar istar) ∧ (k23 v (topo t)).Safe := by
  have hW : Balanced ((k23 v (topo t)).envStar istar) := by
    refine hBS _ ?_ (hVR _ (theoremB_vertices t istar h v hex hP1 hP2))
    unfold BlockFamily.envStar
    rw [if_neg (by decide), if_pos rfl]
  exact ⟨hW, theoremCstar _ (fun a => exact_balanced _ (hex a)) hP1 istar hW⟩

end Selector.Main
