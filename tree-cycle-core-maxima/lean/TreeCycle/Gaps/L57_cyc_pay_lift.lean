import TreeCycle.Gaps.DefsGraph
import TreeCycle.Gaps.DefsSimplex
import TreeCycle.Pilot.Main

/-!
# Gaps lemma L57: `cyc_pay_lift`

Group: cycle. Difficulty guess: medium. Uses: none.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `GAPS/check_lemma.sh` compares it with `GAPS/frozen/L57_cyc_pay_lift.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Gaps

open Finset TriMarket TriMarket.Pilot

/-- Payoff of a team under the lift `(z, D, …, D, 0, …, 0)`.

**Proof hint.** `gpay`, `cycLift`: `∑ u ∑ k ite = ∑ k ∑ u ite` (`Finset.sum_comm`) and `Finset.sum_ite_eq'` give `∑ k : Fin (n+3), (if h : k.val < 3 then z (⟨k.val,h⟩, t (c k)) else Dcol (t (c k)))`. Split off `k = 0, 1, 2` (`Fin.sum_univ_succ` three times); the remaining indices `m+3` give `Dcol`. `simp`, `Fin.ext`, `omega`. -/
theorem cyc_pay_lift {V : Type*} [Fintype V] [DecidableEq V] (q n : ℕ) (c : Fin (n + 3) → V) (z : Player (Lab q) → ℝ) (t : V → Lab q) :
    gpay (cycLift q n c z) t =
      z (0, t (c 0)) + z (1, t (c 1)) + z (2, t (c 2)) +
        ∑ k : Fin n, Dcol (t (c ⟨k.val + 3, by omega⟩)) := by
  show (∑ u, ∑ k : Fin (n + 3), if u = c k then (if h : k.val < 3 then z (⟨k.val, h⟩, t u)
      else Dcol (t u)) else 0) = _
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have hmid : ∀ i : Fin n, (if h : (Fin.succ (Fin.succ (Fin.succ i)) : Fin (n + 3)).val < 3
      then z (⟨(Fin.succ (Fin.succ (Fin.succ i)) : Fin (n + 3)).val, h⟩,
        t (c (Fin.succ (Fin.succ (Fin.succ i)))))
      else Dcol (t (c (Fin.succ (Fin.succ (Fin.succ i)))))) =
      Dcol (t (c ⟨i.val + 3, by omega⟩)) := by
    intro i
    have e : (Fin.succ (Fin.succ (Fin.succ i)) : Fin (n + 3)) = ⟨i.val + 3, by omega⟩ :=
      Fin.ext (by simp)
    have hn : ¬ (i.val + 3 < 3) := by omega
    rw [e, dif_neg hn]
  simp only [hmid]
  have e2 : (Fin.succ (Fin.succ (0 : Fin (n + 1))) : Fin (n + 3)) = 2 := Fin.ext (by simp)
  have h2v : ((2 : Fin (n + 3)) : ℕ) = 2 := by simp
  have h2lt : ((2 : Fin (n + 3)) : ℕ) < 3 := by rw [h2v]; omega
  have e3 : (⟨((2 : Fin (n + 3)) : ℕ), h2lt⟩ : Fin 3) = 2 := Fin.ext (by simp [h2v])
  rw [e2, dif_pos h2lt, e3]
  simp [Fin.succ_zero_eq_one]
  ring

end TriMarket.Gaps
