import TreeCycle.Gaps.DefsGraph
import TreeCycle.Gaps.DefsSimplex
import TreeCycle.Pilot.Main
import TreeCycle.Gaps.L21_mem_coreR_iff
import TreeCycle.Gaps.L23_tri_core_diagR

/-!
# Gaps lemma L24: `tri_weak_equalR`

Group: realtri. Difficulty guess: medium. Uses: `mem_coreR_iff` (L21_mem_coreR_iff), `tri_core_diagR` (L23_tri_core_diagR).

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `GAPS/check_lemma.sh` compares it with `GAPS/frozen/L24_tri_weak_equalR.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Gaps

open Finset TriMarket TriMarket.Pilot

/-- All weak players of sector 1 receive a common payoff `α` (paper l. 523–527), over `ℝ`.

**Proof hint.** Copy the proof of `tri_weak_equal` (L14) with `((mem_coreR_iff _ p).mp hp).2.1` for coverage and `tri_core_diagR`; worths are cast (`simp [Market.worth, Mq, triA, triB, triC]` then `push_cast`). -/
theorem tri_weak_equalR {q : ℕ} {p : Player (Lab q) → ℝ} (hp : p ∈ (Mq q).coreR) :
    (∀ s, p (0, Lab.L s) = p (0, Lab.L 0)) ∧ ∀ k, p (0, Lab.R k) = p (0, Lab.L 0) := by
  have hdiag := tri_core_diagR hp
  have hcov : ∀ t' t : Lab q, ((Mq q).worth (t', t, t) : ℝ) ≤ payR p (t', t, t) :=
    fun t' t => ((mem_coreR_iff _ p).mp hp).2.1 _
  have hw : ∀ t' t : Lab q, (∀ k : Fin q, t' ≠ Lab.O k) → (∀ k : Fin q, t ≠ Lab.O k) →
      (Mq q).worth (t', t, t) = 1 := by
    intro t' t h' h
    rcases t' with s | k | k
    · rcases t with s' | k' | k'
      · simp [Market.worth, Mq, triA, triB, triC]
      · exact absurd rfl (h k')
      · simp [Market.worth, Mq, triA, triB, triC]
    · exact absurd rfl (h' k)
    · rcases t with s' | k' | k'
      · simp [Market.worth, Mq, triA, triB, triC]
      · exact absurd rfl (h k')
      · simp [Market.worth, Mq, triA, triB, triC]
  have hd : ∀ t : Lab q, (∀ k : Fin q, t ≠ Lab.O k) →
      p (0, t) + p (1, t) + p (2, t) = 1 := by
    intro t h
    rcases t with s | k | k
    · exact hdiag.1 s
    · exact absurd rfl (h k)
    · exact hdiag.2.1 k
  have key : ∀ t' t : Lab q, (∀ k : Fin q, t' ≠ Lab.O k) → (∀ k : Fin q, t ≠ Lab.O k) →
      p (0, t) ≤ p (0, t') := by
    intro t' t h' h
    have h1 := hcov t' t
    rw [hw t' t h' h, Rat.cast_one] at h1
    have h2 : payR p (t', t, t) = p (0, t') + p (1, t) + p (2, t) := rfl
    have h3 := hd t h
    linarith
  have hL : ∀ s : Fin (q + 1), ∀ k : Fin q, (Lab.L s : Lab q) ≠ Lab.O k := fun _ k h => by cases h
  have hR : ∀ k : Fin q, ∀ k' : Fin q, (Lab.R k : Lab q) ≠ Lab.O k' := fun k k' h => by cases h
  refine ⟨fun s => ?_, fun k => ?_⟩
  · exact le_antisymm (key (Lab.L 0) (Lab.L s) (hL 0) (hL s)) (key (Lab.L s) (Lab.L 0) (hL s) (hL 0))
  · exact le_antisymm (key (Lab.L 0) (Lab.R k) (hL 0) (hR k)) (key (Lab.R k) (Lab.L 0) (hR k) (hL 0))

end TriMarket.Gaps
