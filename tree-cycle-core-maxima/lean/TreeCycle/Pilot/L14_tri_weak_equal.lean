import TreeCycle.Pilot.DefsTriangle
import TreeCycle.Pilot.L13_tri_core_diag

/-!
# Pilot lemma L14: `tri_weak_equal`

Group: triangle. Difficulty guess: medium. Uses: `tri_core_diag` (L13_tri_core_diag).

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `PILOT/check_lemma.sh` compares it with `PILOT/frozen/L14_tri_weak_equal.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Pilot

open Finset TriMarket LexCore TriMarket.Pilot.Net

/-- Section 'The entire core': all weak players of sector 1 receive a common payoff `α`.

**Proof hint.** For weak labels `t, t'`, the team `(t', t, t)` has worth `C(t,t) = 1` (rows of `A`, `B` at weak
`t'` vanish). Coverage (`((mem_core_iff _ p).mp hp).1.2 (t', t, t)`) gives
`p(0,t') + p(1,t) + p(2,t) ≥ 1 = p(0,t) + p(1,t) + p(2,t)` (diagonal tightness,
`tri_core_diag`), so `p(0,t') ≥ p(0,t)`. Apply with `(t,t') = (L s, L 0)` and `(L 0, L s)`,
and with `(R k, L 0)` and `(L 0, R k)`; `le_antisymm`. -/
theorem tri_weak_equal {q : ℕ} {p : Player (Lab q) → ℚ} (hp : p ∈ (Mq q).core) :
    (∀ s, p (0, Lab.L s) = p (0, Lab.L 0)) ∧ ∀ k, p (0, Lab.R k) = p (0, Lab.L 0) := by
  have hdiag := tri_core_diag hp
  have hcov : ∀ t' t : Lab q, (Mq q).worth (t', t, t) ≤ pay p (t', t, t) :=
    fun t' t => ((mem_core_iff (Mq q) p).mp hp).1.2 _
  -- the team (t', t, t) with weak t' has worth C(t, t) = 1 for weak t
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
    rw [hw t' t h' h] at h1
    have h2 : pay p (t', t, t) = p (0, t') + p (1, t) + p (2, t) := rfl
    have h3 := hd t h
    linarith
  have hL : ∀ s : Fin (q + 1), ∀ k : Fin q, (Lab.L s : Lab q) ≠ Lab.O k := fun _ k h => by cases h
  have hR : ∀ k : Fin q, ∀ k' : Fin q, (Lab.R k : Lab q) ≠ Lab.O k' := fun k k' h => by cases h
  refine ⟨fun s => ?_, fun k => ?_⟩
  · exact le_antisymm (key (Lab.L 0) (Lab.L s) (hL 0) (hL s)) (key (Lab.L s) (Lab.L 0) (hL s) (hL 0))
  · exact le_antisymm (key (Lab.L 0) (Lab.R k) (hL 0) (hR k)) (key (Lab.R k) (Lab.L 0) (hR k) (hL 0))

end TriMarket.Pilot
