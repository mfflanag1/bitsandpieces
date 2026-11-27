import TreeCycle.Gaps.DefsGraph
import TreeCycle.Gaps.DefsSimplex
import TreeCycle.Pilot.Main
import TreeCycle.Gaps.L56_cyc_worth
import TreeCycle.Gaps.L57_cyc_pay_lift
import TreeCycle.Gaps.L59_chain_ineq

/-!
# Gaps lemma L60: `cyc_lift_covers`

Group: cycle. Difficulty guess: hard. Uses: `cyc_worth` (L56_cyc_worth), `cyc_pay_lift` (L57_cyc_pay_lift), `chain_ineq` (L59_chain_ineq).

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `GAPS/check_lemma.sh` compares it with `GAPS/frozen/L60_cyc_lift_covers.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Gaps

open Finset TriMarket TriMarket.Pilot

/-- `lem:transfer`(a), iterated (paper l. 704–712, 738–748): the lift of a nonnegative cover of `M_q` is a nonnegative cover of `M_(G,q)`.

**Proof hint.** Nonnegativity: every summand of `cycLift` is `z _ ≥ 0`, `Dcol _ ≥ 0` (cases) or `0`. Cover: by `cyc_worth` and `cyc_pay_lift` it suffices that `triB (t c₀) (t c_(n+2)) + Σ_k chain ≤ triB (t c₀) (t c₂) + Σ_k Dcol (t c_(k+3))` and `(Mq q).worth (t c₀, t c₁, t c₂) ≤ payR z (t c₀, t c₁, t c₂)` (`hz`, `Market.worth`, `Mq`, `push_cast`). The first is `chain_ineq` with `b j := (triB (t (c 0)) j : ℝ)`, `D := Dcol`, `s m := if h : m + 2 < n + 3 then t (c ⟨m + 2, h⟩) else t (c 2)`; facts `0 ≤ triB i j ≤ Dcol j` by cases (`rcases i, j`, `simp [triB, Dcol]`, `split_ifs`). Convert `∑ k ∈ range n` to `∑ k : Fin n` (`Fin.sum_univ_eq_sum_range`) and simplify `s` with `dif_pos`. -/
theorem cyc_lift_covers {V : Type*} [Fintype V] [DecidableEq V] (q n : ℕ) (c : Fin (n + 3) → V) {z : Player (Lab q) → ℝ}
    (hz0 : ∀ i, 0 ≤ z i) (hz : ∀ t, ((Mq q).worth t : ℝ) ≤ payR z t) :
    (∀ i, 0 ≤ cycLift q n c z i) ∧ ∀ t, (Mcyc q n c).worth t ≤ gpay (cycLift q n c z) t := by
  have hD : ∀ j : Lab q, 0 ≤ Dcol j := by
    intro j
    rcases j with j | j | j <;> simp only [Dcol] <;> (try split_ifs) <;> norm_num
  have hB : ∀ a j : Lab q, (0 : ℚ) ≤ triB a j := by
    intro a j
    rcases a with a | a | a <;> rcases j with j | j | j <;> simp only [triB] <;> (try split_ifs) <;> norm_num
  have hBD : ∀ a j : Lab q, (triB a j : ℝ) ≤ Dcol j := by
    intro a j
    rcases a with a | a | a <;> rcases j with j | j | j <;> simp only [triB, Dcol] <;> (try split_ifs) <;>
      (try norm_num) <;> simp_all [Fin.ext_iff]
  refine ⟨fun i => ?_, fun t => ?_⟩
  · simp only [cycLift]
    refine Finset.sum_nonneg fun k _ => ?_
    split_ifs
    · exact hz0 _
    · exact hD _
    · exact le_refl _
  · rw [cyc_worth, cyc_pay_lift]
    obtain ⟨s, hs⟩ : ∃ s : ℕ → Lab q, ∀ k, s k = t (c ⟨min (k + 2) (n + 2), by omega⟩) :=
      ⟨_, fun k => rfl⟩
    have h1 : (triA (t (c 0)) (t (c 1)) : ℝ) + (triB (t (c 0)) (t (c 2)) : ℝ)
        + (triC (t (c 1)) (t (c 2)) : ℝ) ≤ z (0, t (c 0)) + z (1, t (c 1)) + z (2, t (c 2)) := by
      have := hz (t (c 0), t (c 1), t (c 2))
      simp only [Market.worth, Mq, payR] at this
      push_cast at this
      linarith
    have hsn : s n = t (c (Fin.last (n + 2))) := by
      rw [hs]; congr 2; apply Fin.ext; simp
    have hs0 : s 0 = t (c 2) := by
      rw [hs]; congr 2
    have hsk : ∀ k : Fin n, s k = t (c ⟨k.val + 2, by omega⟩) := by
      intro k
      rw [hs]; congr 2; apply Fin.ext
      have := k.isLt
      show min (k.val + 2) (n + 2) = k.val + 2
      omega
    have hsk1 : ∀ k : Fin n, s (k.val + 1) = t (c ⟨k.val + 3, by omega⟩) := by
      intro k
      rw [hs]; congr 2; apply Fin.ext
      have := k.isLt
      show min (k.val + 1 + 2) (n + 2) = k.val + 3
      omega
    have hsumA : ∑ k : Fin n, (if t (c ⟨k.val + 2, by omega⟩) = t (c ⟨k.val + 3, by omega⟩)
        then Dcol (t (c ⟨k.val + 2, by omega⟩)) else 0) =
        ∑ k ∈ Finset.range n, (if s k = s (k + 1) then Dcol (s k) else 0) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hsk k, hsk1 k]
    have hsumD : ∑ k : Fin n, Dcol (t (c ⟨k.val + 3, by omega⟩)) =
        ∑ k ∈ Finset.range n, Dcol (s (k + 1)) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hsk1 k]
    have h2 := chain_ineq (fun j => (triB (t (c 0)) j : ℝ)) (fun j => Dcol j) (fun j => by
      exact_mod_cast hB (t (c 0)) j) (fun j => hBD (t (c 0)) j) s n
    try dsimp only at h2
    rw [hsn, hs0] at h2
    rw [hsumA, hsumD]
    linarith

end TriMarket.Gaps
