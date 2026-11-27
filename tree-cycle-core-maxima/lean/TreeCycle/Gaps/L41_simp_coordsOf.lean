import TreeCycle.Gaps.DefsGraph
import TreeCycle.Gaps.DefsSimplex
import TreeCycle.Pilot.Main

/-! # Lemma L41: `simp_coordsOf` -/

namespace TriMarket.Gaps

open Finset TriMarket TriMarket.Pilot

/-- `prop:simplex` (paper l. 593–595): after replacing `α` by `(q+1)α`, the coordinates of a solution of (`eq:simplex`) form a point of the standard simplex with `4q+3` vertices.

**Proof hint.** Nonnegativity: `mul_nonneg`, the four entries for `k.val < q` from `hπ`, and `h = 1 - (…) ≥ 0` from the feasibility inequality. Sum `= 1`: as in `simp_paramsOf_feasible` (`Fintype.sum_sum_type`, `Fintype.sum_prod_type`, `Fin.sum_univ_four`, `Matrix.cons_val_*`, `Fin.sum_univ_eq_sum_range`); `ring`. Agreement: `simp [paramsOf, coordsOf, hk]`, `field_simp` for `α`. -/
theorem simp_coordsOf {q : ℕ} {π : Params} (hπ : π.Feasible q) :
    coordsOf q π ∈ stdSimplex ℚ (SIdx q) ∧ (paramsOf q (coordsOf q π)).Agree q π := by
  obtain ⟨hα, hl0, hdr, hsum⟩ := hπ
  have hq : ((q : ℚ) + 1) ≠ 0 := by positivity
  refine ⟨⟨?_, ?_⟩, ?_, ?_, fun k hk => ?_⟩
  · rintro (_ | _ | ⟨k, i⟩ | _)
    · exact mul_nonneg (by positivity) hα
    · exact hl0
    · obtain ⟨h1, h2, h3, h4⟩ := hdr k.val k.isLt
      fin_cases i <;> simp [coordsOf, h1, h2, h3, h4]
    · simp only [coordsOf]
      linarith
  · simp [coordsOf, SIdx, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_four]
    rw [Fin.sum_univ_eq_sum_range (fun k => π.d k + π.r k + π.e k + π.f k) q]
    ring
  · simp [paramsOf, coordsOf]
    field_simp
  · simp [paramsOf, coordsOf]
  · simp [paramsOf, coordsOf, hk]

end TriMarket.Gaps
