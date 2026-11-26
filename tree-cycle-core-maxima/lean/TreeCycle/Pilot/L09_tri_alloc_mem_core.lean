import TreeCycle.Pilot.DefsTriangle
import TreeCycle.Pilot.L01_diag_facts
import TreeCycle.Pilot.L05_tri_alloc_nonneg
import TreeCycle.Pilot.L06_tri_cover_weak
import TreeCycle.Pilot.L07_tri_cover_strong
import TreeCycle.Pilot.L08_tri_diag

/-!
# Pilot lemma L09: `tri_alloc_mem_core`

Group: triangle. Difficulty guess: easy. Uses: `diag_facts` (L01_diag_facts), `tri_alloc_nonneg` (L05_tri_alloc_nonneg), `tri_cover_weak` (L06_tri_cover_weak), `tri_cover_strong` (L07_tri_cover_strong), `tri_diag` (L08_tri_diag).

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L09_tri_alloc_mem_core.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Pilot

open Finset TriMarket LexCore TriMarket.Pilot.Net

/-- Lemma `lem:triangle` (`T = 6q+1`, the diagonal matching is optimal) and the direction 'solutions of (`eq:simplex`) give core allocations' of `prop:simplex`.

**Proof hint.** For feasible `π`: `Covers` = nonnegativity (`tri_alloc_nonneg`) and coverage of every team
`t = (t₁,u,v)`: `rcases t₁` into `L`/`O`/`R` and use `tri_cover_weak`/`tri_cover_strong`.
Total: `diag_facts` (1) and `tri_diag` give `∑ i, alloc q π i = 6q+1`; the diagonal matching has
worth `6q+1` (`diag_facts` (3) + `tri_diag`). Then `v_univ_eq_of_cover` (from `TriMarket`) with any
feasible π (e.g. `psiParams`-like: take `⟨0,0,0,0,0,0⟩`, feasibility by `simp [Params.Feasible]`)
gives `T`, and `mem_core_of_cover` gives membership. -/
theorem tri_alloc_mem_core (q : ℕ) :
    (Mq q).v univ = 6 * (q : ℚ) + 1 ∧ ∀ π : Params, π.Feasible q → alloc q π ∈ (Mq q).core := by
  obtain ⟨_, hmatch, hdf3⟩ := diag_facts (Mq q) (fun _ => (0 : ℚ))
  have hW : ∑ t ∈ diag (Lab q), (Mq q).worth t = 6 * (q : ℚ) + 1 := by
    rw [hdf3]
    exact (tri_diag q).2
  have key : ∀ π : Params, π.Feasible q →
      (Mq q).v univ = 6 * (q : ℚ) + 1 ∧ alloc q π ∈ (Mq q).core := by
    intro π hπ
    have hcov : (Mq q).Covers (alloc q π) := by
      unfold Market.Covers
      refine ⟨fun i => tri_alloc_nonneg hπ i, ?_⟩
      rintro ⟨a, u, v⟩
      rcases a with s | k | k
      · exact (tri_cover_weak hπ).1 s u v
      · exact tri_cover_strong hπ k u v
      · exact (tri_cover_weak hπ).2 k u v
    have hsum : ∑ i, alloc q π i = 6 * (q : ℚ) + 1 := by
      rw [(diag_facts (Mq q) (alloc q π)).1]
      simp only [(tri_diag q).1 π]
      exact (tri_diag q).2
    exact v_univ_eq_of_cover (Mq q) hcov hmatch hsum hW
  have hf0 : (psiParams).Feasible q := by
    simp [Params.Feasible, psiParams]
  exact ⟨(key _ hf0).1, fun π hπ => (key π hπ).2⟩

end TriMarket.Pilot
