import TreeCycle.Gaps.DefsGraph
import TreeCycle.Gaps.DefsSimplex
import TreeCycle.Pilot.Main

/-!
# Gaps lemma L56: `cyc_worth`

Group: cycle. Difficulty guess: medium. Uses: none.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `GAPS/check_lemma.sh` compares it with `GAPS/frozen/L56_cyc_worth.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Gaps

open Finset TriMarket TriMarket.Pilot

/-- Worth of a team in `M_(G,q)`: `A + C + B` on the triangle part plus `D` on every subdivision edge where the labels agree (`eq:newworth`, paper l. 680–685, iterated).

**Proof hint.** `GMarket.worth`, `Mcyc`: `∑ u ∑ v ∑ k ite = ∑ k ∑ u ∑ v ite` (`Finset.sum_comm`) and `Finset.sum_ite_eq'` twice (via `ite_and` / `Finset.sum_ite`) give `∑ k : Fin (n+3), cycE q n k (t (c k)) (t (c (finRotate _ k)))`. Split the sum over `Fin (n+3)`: `Fin.sum_univ_succ` twice for `k = 0, 1`, then `Fin.sum_univ_castSucc` for the last index `n+2`; the middle indices `m+2`, `m < n`, give `if i = j then Dcol i else 0`. Evaluate `finRotate` with `finRotate_apply`/`Fin.ext`/`Fin.val_add`, `Nat.mod_eq_of_lt`; `cycE` with `simp [cycE]` and `omega`. -/
theorem cyc_worth {V : Type*} [Fintype V] [DecidableEq V] (q n : ℕ) (c : Fin (n + 3) → V) (t : V → Lab q) :
    (Mcyc q n c).worth t =
      (triA (t (c 0)) (t (c 1)) : ℝ) + (triC (t (c 1)) (t (c 2)) : ℝ) +
        (triB (t (c 0)) (t (c (Fin.last (n + 2)))) : ℝ) +
          ∑ k : Fin n, (if t (c ⟨k.val + 2, by omega⟩) = t (c ⟨k.val + 3, by omega⟩)
            then Dcol (t (c ⟨k.val + 2, by omega⟩)) else 0) := by
  have hswap : ∀ F : V → V → Fin (n + 3) → ℝ,
      (∑ u, ∑ v, ∑ k, F u v k) = ∑ k, ∑ u, ∑ v, F u v k := fun F =>
    calc (∑ u, ∑ v, ∑ k, F u v k) = ∑ u, ∑ k, ∑ v, F u v k :=
          Finset.sum_congr rfl fun u _ => Finset.sum_comm
      _ = ∑ k, ∑ u, ∑ v, F u v k := Finset.sum_comm
  have hk : ∀ k : Fin (n + 3), (∑ u, ∑ v, if u = c k ∧ v = c (finRotate (n + 3) k)
      then cycE q n k (t u) (t v) else 0) = cycE q n k (t (c k)) (t (c (finRotate (n + 3) k))) := by
    intro k
    simp [ite_and, Finset.sum_ite_eq']
  have hval : ∀ k : Fin (n + 3), (finRotate (n + 3) k).val = if k.val = n + 2 then 0 else k.val + 1 := by
    intro k
    rw [coe_finRotate]
    by_cases h : k = Fin.last (n + 2)
    · subst h; simp
    · have h' : k.val ≠ n + 2 := fun e => h (Fin.ext (by simpa using e))
      simp [h, h']
  have hmid : ∀ i : Fin n, cycE q n (Fin.succ (Fin.succ (Fin.castSucc i)))
      (t (c (Fin.succ (Fin.succ (Fin.castSucc i)))))
      (t (c (finRotate (n + 3) (Fin.succ (Fin.succ (Fin.castSucc i)))))) =
      (if t (c ⟨i.val + 2, by omega⟩) = t (c ⟨i.val + 3, by omega⟩)
        then Dcol (t (c ⟨i.val + 2, by omega⟩)) else 0) := by
    intro i
    have hi := i.isLt
    have e1 : (Fin.succ (Fin.succ (Fin.castSucc i)) : Fin (n + 3)) = ⟨i.val + 2, by omega⟩ :=
      Fin.ext (by simp)
    have e2 : finRotate (n + 3) (⟨i.val + 2, by omega⟩ : Fin (n + 3)) = ⟨i.val + 3, by omega⟩ := by
      apply Fin.ext
      rw [hval]
      show (if i.val + 2 = n + 2 then 0 else i.val + 2 + 1) = i.val + 3
      split_ifs with h <;> omega
    rw [e1, e2]
    have a1 : i.val + 2 ≠ 0 := by omega
    have a2 : i.val + 2 ≠ 1 := by omega
    have a3 : i.val + 2 ≠ n + 2 := by omega
    simp only [cycE, a1, a2, a3, if_false]
  have hz0 : finRotate (n + 3) 0 = 1 := by
    apply Fin.ext
    rw [hval]
    simp
  show (∑ u, ∑ v, ∑ k, (if u = c k ∧ v = c (finRotate (n + 3) k)
      then cycE q n k (t u) (t v) else 0)) = _
  rw [hswap (fun u v k => if u = c k ∧ v = c (finRotate (n + 3) k)
      then cycE q n k (t u) (t v) else 0)]
  simp only [hk]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp only [hmid, hz0]
  have h12 : (1 : Fin (n + 3)) + 1 = 2 := by
    apply Fin.ext
    have h1 : ((1 : Fin (n + 3)) : ℕ) = 1 := by simp
    have h2 : ((2 : Fin (n + 3)) : ℕ) = 2 := by simp
    rw [Fin.val_add, h1, h2, Nat.mod_eq_of_lt (show 1 + 1 < n + 3 by omega)]
  simp [cycE, Fin.succ_zero_eq_one, h12]
  ring

end TriMarket.Gaps
