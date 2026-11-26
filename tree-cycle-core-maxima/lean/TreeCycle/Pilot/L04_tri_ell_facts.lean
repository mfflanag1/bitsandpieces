import TreeCycle.Pilot.DefsTriangle

/-!
# Pilot lemma L04: `tri_ell_facts`

Group: triangle. Difficulty guess: easy. Uses: none.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L04_tri_ell_facts.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Pilot

open Finset TriMarket LexCore TriMarket.Pilot.Net

/-- The recursion (`eq:recursion`) for `l_s` and the bounds `0 ≤ l_s ≤ 1 - α` (paper: `l_q = 1 - α - h ≤ 1 - α`, `l_s` nondecreasing).

**Proof hint.** (1) `unfold Params.ell; rw [Finset.sum_range_succ]; ring`.
(2) `ell s = l0 + Σ_(k<s)(α+d+r+e+f) ≥ 0` by `Finset.sum_nonneg` (each term ≥ 0 for `k < s ≤ q`).
For the upper bound, `ell s ≤ ell q = l0 + q·α + Σ_(k<q)(d+r+e+f)` (`Finset.sum_add_distrib`,
`Finset.sum_const`, `Finset.card_range`) and the feasibility inequality
`(q+1)α + l0 + Σ(d+r+e+f) ≤ 1`.
(3) `Finset.sum_le_sum_of_subset_of_nonneg` with `Finset.range_mono`; terms with `k < t ≤ q` are ≥ 0. -/
theorem tri_ell_facts {q : ℕ} {π : Params} (hπ : π.Feasible q) :
    (∀ k, π.ell (k + 1) = π.ell k + (π.α + π.d k + π.r k + π.e k + π.f k)) ∧
      (∀ s ≤ q, 0 ≤ π.ell s ∧ π.ell s ≤ 1 - π.α) ∧
        ∀ s t, s ≤ t → t ≤ q → π.ell s ≤ π.ell t := by
  obtain ⟨hα, hl0, hdr, hsum⟩ := hπ
  have hterm : ∀ k < q, 0 ≤ π.α + π.d k + π.r k + π.e k + π.f k := by
    intro k hk
    obtain ⟨h1, h2, h3, h4⟩ := hdr k hk
    linarith
  have hmono : ∀ s t, s ≤ t → t ≤ q → π.ell s ≤ π.ell t := by
    intro s t hst htq
    unfold Params.ell
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun k => π.α + π.d k + π.r k + π.e k + π.f k) (Finset.range_mono hst)
      (fun i hi _ => hterm i (lt_of_lt_of_le (Finset.mem_range.mp hi) htq))
    linarith
  have hq : π.ell q ≤ 1 - π.α := by
    unfold Params.ell
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      smul_eq_mul] at hsum ⊢
    linarith
  refine ⟨fun k => ?_, fun s hs => ⟨?_, ?_⟩, hmono⟩
  · unfold Params.ell
    rw [Finset.sum_range_succ]
    ring
  · unfold Params.ell
    exact add_nonneg hl0 (Finset.sum_nonneg fun k hk => hterm k (lt_of_lt_of_le (Finset.mem_range.mp hk) hs))
  · exact le_trans (hmono s q hs le_rfl) hq

end TriMarket.Pilot
