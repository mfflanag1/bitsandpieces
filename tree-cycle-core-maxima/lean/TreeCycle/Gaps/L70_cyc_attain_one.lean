import TreeCycle.Gaps.DefsGraph
import TreeCycle.Gaps.DefsSimplex
import TreeCycle.Pilot.Main
import TreeCycle.Gaps.L19_coreR_of_core
import TreeCycle.Gaps.L58_cyc_lift_apply
import TreeCycle.Gaps.L62_cyc_T

/-!
# Gaps lemma L70: `cyc_attain_one`

Group: cycle. Difficulty guess: easy. Uses: `coreR_of_core` (L19_coreR_of_core), `cyc_lift_apply` (L58_cyc_lift_apply), `cyc_T` (L62_cyc_T).

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `GAPS/check_lemma.sh` compares it with `GAPS/frozen/L70_cyc_attain_one.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Gaps

open Finset TriMarket TriMarket.Pilot

/-- `lem:transfer`(d) (paper l. 714–716, 769–771): the players of `U_q` in sectors 2 and 3 have core maximum at least one in `M_(G,q)`.

**Proof hint.** For a triangle player `i` with `H q i = 1`, `(tri_core_max q i).1` gives `p ∈ (Mq q).core` with `p i = 1`; `cycLift q n c (castR p)` is in the core (`cyc_T`, `coreR_of_core`) and pays `p i` at the corresponding player (`cyc_lift_apply` with `k = 1` or `2`). `H q (1, L last) = H q (1, O k) = H q (2, R k) = 1` by `simp [H]`. -/
theorem cyc_attain_one {V : Type*} [Fintype V] [DecidableEq V] {q n : ℕ} {c : Fin (n + 3) → V} (hc : Function.Injective c) :
    (∃ p ∈ (Mcyc q n c).core, p (c 1, Lab.L (Fin.last q)) = 1) ∧
      ∀ k : Fin q, (∃ p ∈ (Mcyc q n c).core, p (c 1, Lab.O k) = 1) ∧
        ∃ p ∈ (Mcyc q n c).core, p (c 2, Lab.R k) = 1 := by
  classical
  -- a triangle player of core maximum one gives a core point of M_(G,q) with value one there
  have hmain : ∀ (k : Fin (n + 3)) (a : Fin 3) (j : Lab q), k.val < 3 → k.val = a.val →
      H q (a, j) = 1 → ∃ p ∈ (Mcyc q n c).core, p (c k, j) = 1 := by
    intro k a j hk hka hH
    obtain ⟨⟨p, hp, hpi⟩, _⟩ := Pilot.Main.triangle_core_max q (a, j)
    refine ⟨cycLift q n c (castR p), (cyc_T q n c).2 _ (coreR_of_core (Mq q) hp), ?_⟩
    have hfa : (⟨k.val, hk⟩ : Fin 3) = a := Fin.ext hka
    rw [(cyc_lift_apply hc _).1 k j, dif_pos hk, hfa]
    unfold castR
    rw [hpi, hH]
    norm_num
  have h1lt : (1 : Fin (n + 3)).val < 3 := by
    change 1 % (n + 3) < 3
    rw [Nat.mod_eq_of_lt (by omega : 1 < n + 3)]
    norm_num
  have h2lt : (2 : Fin (n + 3)).val < 3 := by
    change 2 % (n + 3) < 3
    rw [Nat.mod_eq_of_lt (by omega : 2 < n + 3)]
    norm_num
  have h1eq : (1 : Fin (n + 3)).val = (1 : Fin 3).val := by
    change 1 % (n + 3) = 1 % 3
    rw [Nat.mod_eq_of_lt (by omega : 1 < n + 3)]
  have h2eq : (2 : Fin (n + 3)).val = (2 : Fin 3).val := by
    change 2 % (n + 3) = 2 % 3
    rw [Nat.mod_eq_of_lt (by omega : 2 < n + 3)]
  refine ⟨hmain 1 1 (Lab.L (Fin.last q)) h1lt h1eq (by simp [H]), fun k =>
    ⟨hmain 1 1 (Lab.O k) h1lt h1eq (by simp [H]), hmain 2 2 (Lab.R k) h2lt h2eq (by simp [H])⟩⟩

end TriMarket.Gaps
