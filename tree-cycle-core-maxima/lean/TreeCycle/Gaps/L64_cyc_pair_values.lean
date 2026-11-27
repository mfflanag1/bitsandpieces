import TreeCycle.Gaps.DefsGraph
import TreeCycle.Gaps.DefsSimplex
import TreeCycle.Pilot.Main

/-!
# Gaps lemma L64: `cyc_pair_values`

Group: cycle. Difficulty guess: hard. Uses: none.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `GAPS/check_lemma.sh` compares it with `GAPS/frozen/L64_cyc_pair_values.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Gaps

open Finset TriMarket TriMarket.Pilot

/-- All pair values of `M_(G,q)` are in `{0, 1, 2}` (thm:class(a), paper l. 361–363, 748): the edge `uv` carries `A u v + (A v u)ᵀ`, and at most one of the two is nonzero.

**Proof hint.** By `hc`, `u = c k` for at most one `k`, so `A u v i j` is `cycE q n k i j` if `u = c k ∧ v = c (k+1)` and `0` otherwise (`Finset.sum_eq_single`). If both `(u,v) = (c k, c (k+1))` and `(v,u) = (c k', c (k'+1))`, then `k' = k+1` and `k = k'+1` mod `n+3` (`hc`, `finRotate_apply`), i.e. `2 ≡ 0 mod (n+3)`, impossible (`Fin.ext_iff`, `Fin.val_add`, `omega`). Finally `cycE q n k i j ∈ {0,1,2}`: `triA ∈ {0,2}`, `triC ∈ {0,1}`, `triB ∈ {0,2}`, `Dcol ∈ {0,2}` (cases on labels, `simp [cycE, triA, triB, triC, Dcol]`, `split_ifs`, `norm_num`). -/
theorem cyc_pair_values {V : Type*} [Fintype V] [DecidableEq V] {q n : ℕ} {c : Fin (n + 3) → V} (hc : Function.Injective c)
    (u v : V) (i j : Lab q) :
    (Mcyc q n c).A u v i j + (Mcyc q n c).A v u j i ∈ ({0, 1, 2} : Set ℝ) := by
  classical
  have hrot : ∀ k : Fin (n + 3), finRotate (n + 3) (finRotate (n + 3) k) ≠ k := by
    intro k h
    rw [finRotate_apply, finRotate_apply] at h
    have h2 : (1 + 1 : Fin (n + 3)) = 0 := by
      rw [add_assoc] at h
      exact (add_eq_left.mp h)
    have h3 := congrArg Fin.val h2
    rw [Fin.val_add, Fin.val_one', Fin.val_zero] at h3
    rw [Nat.mod_eq_of_lt (by omega : 1 < n + 3)] at h3
    rw [Nat.mod_eq_of_lt (by omega : 2 < n + 3)] at h3
    omega
  have tA : ∀ i j : Lab q, triA i j = 0 ∨ triA i j = 2 := by
    intro i j
    rcases i with s | k | k <;> rcases j with s' | k' | k' <;> simp only [triA] <;>
      (try split_ifs) <;> norm_num
  have tB : ∀ i j : Lab q, triB i j = 0 ∨ triB i j = 2 := by
    intro i j
    rcases i with s | k | k <;> rcases j with s' | k' | k' <;> simp only [triB] <;>
      (try split_ifs) <;> norm_num
  have tC : ∀ i j : Lab q, triC i j = 0 ∨ triC i j = 1 := by
    intro i j
    rcases i with s | k | k <;> rcases j with s' | k' | k' <;> simp only [triC] <;>
      (try split_ifs) <;> norm_num
  have tD : ∀ j : Lab q, Dcol j = 0 ∨ Dcol j = 2 := by
    intro j
    rcases j with s | k | k <;> simp only [Dcol] <;> (try split_ifs) <;> norm_num
  have hval : ∀ (k : Fin (n + 3)) (i j : Lab q), cycE q n k i j = 0 ∨ cycE q n k i j = 1 ∨
      cycE q n k i j = 2 := by
    intro k i j
    unfold cycE
    split_ifs <;> first
      | (rcases tA i j with h | h <;> rw [h] <;> norm_num)
      | (rcases tC i j with h | h <;> rw [h] <;> norm_num)
      | (rcases tB j i with h | h <;> rw [h] <;> norm_num)
      | (rcases tD i with h | h <;> rw [h] <;> norm_num)
      | norm_num
  have hAdef : ∀ a b x y, (Mcyc q n c).A a b x y =
      ∑ k : Fin (n + 3), if a = c k ∧ b = c (finRotate (n + 3) k) then cycE q n k x y else 0 :=
    fun _ _ _ _ => rfl
  have hone : ∀ a b (x y : Lab q) (k0 : Fin (n + 3)), a = c k0 → b = c (finRotate (n + 3) k0) →
      (Mcyc q n c).A a b x y = cycE q n k0 x y := by
    intro a b x y k0 ha hb
    rw [hAdef, Finset.sum_eq_single k0]
    · rw [if_pos ⟨ha, hb⟩]
    · intro k _ hk
      rw [if_neg]
      rintro ⟨h1, _⟩
      exact hk (hc (h1.symm.trans ha))
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hzero : ∀ a b (x y : Lab q), (∀ k, ¬ (a = c k ∧ b = c (finRotate (n + 3) k))) →
      (Mcyc q n c).A a b x y = 0 := by
    intro a b x y h
    rw [hAdef]
    exact Finset.sum_eq_zero fun k _ => if_neg (h k)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  by_cases h1 : ∃ k : Fin (n + 3), u = c k ∧ v = c (finRotate (n + 3) k)
  · obtain ⟨k0, hu, hv⟩ := h1
    have h2 : ∀ k, ¬ (v = c k ∧ u = c (finRotate (n + 3) k)) := by
      rintro k ⟨hvk, huk⟩
      have hk : k = finRotate (n + 3) k0 := hc (hvk.symm.trans hv)
      have hk' : finRotate (n + 3) k = k0 := hc (huk.symm.trans hu)
      rw [hk] at hk'
      exact hrot k0 hk'
    rw [hone u v i j k0 hu hv, hzero v u j i h2, add_zero]
    exact hval k0 i j
  · have hA1 := hzero u v i j (fun k hk => h1 ⟨k, hk⟩)
    by_cases h2 : ∃ k : Fin (n + 3), v = c k ∧ u = c (finRotate (n + 3) k)
    · obtain ⟨k0, hv, hu⟩ := h2
      rw [hA1, hone v u j i k0 hv hu, zero_add]
      exact hval k0 j i
    · rw [hA1, hzero v u j i (fun k hk => h2 ⟨k, hk⟩), add_zero]
      norm_num

end TriMarket.Gaps
