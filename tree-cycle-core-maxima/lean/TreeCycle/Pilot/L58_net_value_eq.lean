import TreeCycle.Pilot.DefsNetwork
import TreeCycle.Pilot.DefsCommon
import TreeCycle.Pilot.L48_net_total_le
import TreeCycle.Pilot.L50_net_total_eq
import TreeCycle.Pilot.L51_net_teamsOf_matching
import TreeCycle.Pilot.L52_net_trades_in
import TreeCycle.Pilot.L55_net_eq_biUnion
import TreeCycle.Pilot.L56_net_sum_biUnion
import TreeCycle.Pilot.L57_net_allowed_biUnion

/-!
# Pilot lemma L58: `net_value_eq`

Group: network. Difficulty guess: medium. Uses: `net_total_le` (L48_net_total_le), `net_total_eq` (L50_net_total_eq), `net_teamsOf_matching` (L51_net_teamsOf_matching), `net_trades_in` (L52_net_trades_in), `net_eq_biUnion` (L55_net_eq_biUnion), `net_sum_biUnion` (L56_net_sum_biUnion), `net_allowed_biUnion` (L57_net_allowed_biUnion).

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L58_net_value_eq.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Pilot

open Finset TriMarket LexCore TriMarket.Pilot.Net

/-- Lemma `lem:network`(b), second sentence: for every coalition `C`, the largest total value of a set of trades among players of `C` equals `v(C)`.

**Proof hint.** `le_antisymm`. (≤) `Finset.sup'_le`: for `Ψ ⊆ tradesIn C`, if some player is not allowed the value is
`≤ W - P < 0 ≤ v C` (`net_total_le`; `v C ≥ 0` via the empty matching, `Finset.le_sup'`); else
value `= Σ_(x∈Ψ) value = Σ_(t ∈ teamsOf Ψ) worth t` (`net_total_eq`, `net_eq_biUnion`,
`net_sum_biUnion`, `net_teamsOf_matching`) `≤ v C` (`Finset.le_sup'` with `teamsOf Ψ ∈ pmatchingsIn C`
by `net_teamsOf_matching`, `net_trades_in`). (≥) `Finset.sup'_le` on `PathMarket.v`: for a matching
`Q` inside `C`, `Ψ = Q.biUnion teamTrades ⊆ tradesIn C` (`net_trades_in`), all allowed
(`net_allowed_biUnion`), value `= Σ worth` (`net_total_eq`, `net_sum_biUnion`); `Finset.le_sup'`. -/
theorem net_value_eq {n : ℕ} {J : Type*} [Fintype J] [DecidableEq J] (M : PathMarket n J) {P : ℚ}
    (hP : M.W < P) (C : Finset (PPlayer n J)) :
    (tradesIn C).powerset.sup' ⟨∅, empty_mem_powerset _⟩ (M.totalValue P) = M.v C := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro Ψ hΨ
    by_cases h : ∀ p, Allowed Ψ p
    · have hm : PIsMatching (teamsOf Ψ) := net_teamsOf_matching h
      have hsub := (net_trades_in C).1 Ψ (Finset.mem_powerset.1 hΨ)
      have hmem : teamsOf Ψ ∈ pmatchingsIn C := by
        simp only [pmatchingsIn, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
        exact ⟨hm, hsub⟩
      calc M.totalValue P Ψ = ∑ x ∈ Ψ, M.value x := net_total_eq M P h
        _ = ∑ x ∈ (teamsOf Ψ).biUnion teamTrades, M.value x := by rw [← net_eq_biUnion h]
        _ = ∑ t ∈ teamsOf Ψ, M.worth t := net_sum_biUnion M hm
        _ ≤ M.v C := Finset.le_sup' (fun Q => ∑ t ∈ Q, M.worth t) hmem
    · push_neg at h
      have h0 : (0 : ℚ) ≤ M.v C := by
        have h1 : ∑ t ∈ (∅ : Finset (PTeam n J)), M.worth t = 0 := Finset.sum_empty
        rw [← h1]
        exact Finset.le_sup' (fun Q => ∑ t ∈ Q, M.worth t) (empty_mem_pmatchingsIn C)
      linarith [net_total_le M hP Ψ h]
  · unfold PathMarket.v
    apply Finset.sup'_le
    intro Q hQ
    simp only [pmatchingsIn, Finset.mem_filter] at hQ
    obtain ⟨_, hQm, hQc⟩ := hQ
    have hsub : Q.biUnion teamTrades ⊆ tradesIn C :=
      Finset.biUnion_subset.2 fun t ht => (net_trades_in C).2 t (hQc t ht)
    calc ∑ t ∈ Q, M.worth t = ∑ x ∈ Q.biUnion teamTrades, M.value x :=
          (net_sum_biUnion M hQm).symm
      _ = M.totalValue P (Q.biUnion teamTrades) := (net_total_eq M P (net_allowed_biUnion hQm)).symm
      _ ≤ _ := Finset.le_sup' (M.totalValue P) (Finset.mem_powerset.2 hsub)

end TriMarket.Pilot
