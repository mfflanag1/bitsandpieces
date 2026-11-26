import TreeCycle.Pilot.DefsCommon
import TreeCycle.Pilot.L01_diag_facts

/-!
# Pilot lemma L02: `diag_tight`

Group: common. Difficulty guess: medium. Uses: `diag_facts` (L01_diag_facts).

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L02_diag_tight.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Pilot

open Finset TriMarket LexCore TriMarket.Pilot.Net

/-- Lemma `lem:core`, second part: if the diagonal matching has worth `T`, every diagonal team is tight at every core allocation.

**Proof hint.** From `(mem_core_iff M p).mp hp` get `Covers` (so `worth t ≤ pay p t` for all `t`) and
`∑ i, p i = M.v univ`. By `diag_facts`, `∑ j, pay p (j,j,j) = ∑ i, p i = ∑ j, worth (j,j,j)`.
A sum of nonnegative differences that is zero has every term zero: use
`Finset.sum_eq_sum_iff_of_le` (with `fun j _ => hcov (j,j,j)`), then specialise at `j`. -/
theorem diag_tight {J : Type*} [Fintype J] [DecidableEq J] (M : Market J)
    (hT : M.v univ = ∑ j, M.worth (j, j, j)) {p : Player J → ℚ} (hp : p ∈ M.core)
    (j : J) : pay p (j, j, j) = M.worth (j, j, j) := by
  obtain ⟨hc, htot⟩ := (mem_core_iff M p).mp hp
  have hdf := (diag_facts M p).1
  have hsum : ∑ k, M.worth (k, k, k) = ∑ k, pay p (k, k, k) := by linarith
  have hnn : ∀ k ∈ (univ : Finset J), 0 ≤ pay p (k, k, k) - M.worth (k, k, k) :=
    fun k _ => sub_nonneg.mpr (hc.2 _)
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp (by rw [Finset.sum_sub_distrib]; linarith)
  have := hzero j (mem_univ j)
  linarith

end TriMarket.Pilot
