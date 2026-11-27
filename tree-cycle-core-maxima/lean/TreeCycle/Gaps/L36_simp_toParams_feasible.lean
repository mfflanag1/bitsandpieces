import TreeCycle.Gaps.DefsGraph
import TreeCycle.Gaps.DefsSimplex
import TreeCycle.Pilot.Main
import TreeCycle.Gaps.L35_simp_toParams_ell

/-!
# Gaps lemma L36: `simp_toParams_feasible`

Group: simplex. Difficulty guess: medium. Uses: `simp_toParams_ell` (L35_simp_toParams_ell).

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `GAPS/check_lemma.sh` compares it with `GAPS/frozen/L36_simp_toParams_feasible.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Gaps

open Finset TriMarket TriMarket.Pilot

/-- `prop:simplex` (paper l. 523–550): every core allocation yields a solution of (`eq:simplex`).

**Proof hint.** Nonnegativity of `α, l0, d, r` from `((mem_core_iff _ p).mp hp).1.1`; `e_k ≥ 0` and `f_k ≥ 0` from `tri_step hp ⟨k, hk⟩` (and `tri_weak_equal` is not needed: `f` uses `p(0, L 0)` directly). Sum: by definition of `ell`, `(q+1)α + l0 + Σ_(k<q)(d+r+e+f) = α + ell q` (`Params.ell`, `Finset.sum_add_distrib`, `Finset.sum_const`, `card_range`), `ell q = p(2, L q)` (`simp_toParams_ell`), and `p(0, L q) + p(1, L q) + p(2, L q) = 1` (`tri_core_diag`), `p(0, L q) = α` (`tri_weak_equal`), `p(1, L q) ≥ 0`. -/
theorem simp_toParams_feasible {q : ℕ} {p : Player (Lab q) → ℚ} (hp : p ∈ (Mq q).core) :
    (toParams q p).Feasible q := by
  have hnn := ((mem_core_iff (Mq q) p).mp hp).1.1
  have hdiag := tri_core_diag hp
  have hw := tri_weak_equal hp
  have key : ∀ n (hn : n ≤ q),
      ∑ k ∈ range n, ((toParams q p).d k + (toParams q p).r k + (toParams q p).e k +
        (toParams q p).f k) =
        p (2, Lab.L ⟨n, by omega⟩) - p (2, Lab.L 0) - (n : ℚ) * p (0, Lab.L 0) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hm' : m < q := by omega
      rw [Finset.sum_range_succ, ih (by omega)]
      simp only [toParams, hm', ↓reduceDIte]
      push_cast
      ring
  unfold Params.Feasible
  refine ⟨hnn _, hnn _, ?_, ?_⟩
  · intro k hk
    have h1 := (tri_step hp ⟨k, hk⟩).1
    have h2 := (tri_step hp ⟨k, hk⟩).2
    simp only [Fin.castSucc_mk, Fin.succ_mk] at h1 h2
    simp only [toParams, hk, ↓reduceDIte]
    refine ⟨hnn _, hnn _, ?_, ?_⟩
    · linarith
    · linarith
  · rw [key q le_rfl]
    simp only [toParams]
    linarith [hdiag.1 ⟨q, by omega⟩, hw.1 ⟨q, by omega⟩, hnn (1, Lab.L ⟨q, by omega⟩)]

end TriMarket.Gaps
