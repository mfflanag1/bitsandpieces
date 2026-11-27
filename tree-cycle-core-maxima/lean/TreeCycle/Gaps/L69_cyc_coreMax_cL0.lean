import TreeCycle.Gaps.DefsGraph
import TreeCycle.Gaps.DefsSimplex
import TreeCycle.Pilot.Main
import TreeCycle.Gaps.L19_coreR_of_core
import TreeCycle.Gaps.L47_gm_mem_core_iff
import TreeCycle.Gaps.L50_gm_diag_tight
import TreeCycle.Gaps.L58_cyc_lift_apply
import TreeCycle.Gaps.L61_cyc_diag
import TreeCycle.Gaps.L62_cyc_T

/-!
# Gaps lemma L69: `cyc_coreMax_cL0`

Group: cycle. Difficulty guess: medium. Uses: `coreR_of_core` (L19_coreR_of_core), `gm_mem_core_iff` (L47_gm_mem_core_iff), `gm_diag_tight` (L50_gm_diag_tight), `cyc_lift_apply` (L58_cyc_lift_apply), `cyc_diag` (L61_cyc_diag), `cyc_T` (L62_cyc_T).

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `GAPS/check_lemma.sh` compares it with `GAPS/frozen/L69_cyc_coreMax_cL0.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Gaps

open Finset TriMarket TriMarket.Pilot

/-- thm:class(a) (paper l. 766–769, via `lem:transfer`(d)): `c_(L_0)` has core maximum 1 in `M_(G,q)`.

**Proof hint.** Upper bound: the diagonal team at `L 0` has worth `1 + n·0 = 1` (`cyc_diag`, `Dcol (L 0) = 0`, `(Mq q).worth (L0,L0,L0) = 1`) and is tight (`gm_diag_tight` with `hT` from `cyc_T` and `cyc_diag`), and all other players of that team are paid `≥ 0` (`gm_mem_core_iff`), so `p (c 2, L 0) ≤ gpay p (fun _ => L 0) = 1` (`Finset.single_le_sum`). Attainment: `cycLift q n c (castR (psi q))` is in the core (`cyc_T`, `coreR_of_core`, `Pilot.Main.triangle_psi_mem`) and pays `psi q (2, L 0) = 1` (`cyc_lift_apply`, `simp [psi, castR]`). -/
theorem cyc_coreMax_cL0 {V : Type*} [Fintype V] [DecidableEq V] {q n : ℕ} {c : Fin (n + 3) → V} (hc : Function.Injective c) :
    IsCoreMaxIn (Mcyc q n c).core (c 2, Lab.L 0) 1 := by
  classical
  have hT : (Mcyc q n c).v univ = ∑ j : Lab q, (Mcyc q n c).worth (fun _ => j) := by
    rw [(cyc_T q n c).1, (cyc_diag q n c).2.2]
  have hdiag : (Mcyc q n c).worth (fun _ => Lab.L 0) = 1 := by
    rw [(cyc_diag q n c).1 (Lab.L 0)]
    have h1 : ((Mq q).worth (Lab.L 0, Lab.L 0, Lab.L 0) : ℝ) = 1 := by
      simp [Market.worth, Mq, triA, triB, triC]
    have h2 : Dcol (Lab.L 0 : Lab q) = 0 := by simp [Dcol]
    rw [h1, h2]
    ring
  have hpsi : cycLift q n c (castR (psi q)) ∈ (Mcyc q n c).core :=
    (cyc_T q n c).2 _ (coreR_of_core (Mq q) (Pilot.Main.triangle_psi_mem q))
  have hval : cycLift q n c (castR (psi q)) (c 2, Lab.L 0) = 1 := by
    have hlt : (2 : Fin (n + 3)).val < 3 := by
      change 2 % (n + 3) < 3
      rw [Nat.mod_eq_of_lt (by omega : 2 < n + 3)]
      norm_num
    have hk : (⟨(2 : Fin (n + 3)).val, hlt⟩ : Fin 3) = 2 :=
      Fin.ext (by change 2 % (n + 3) = 2 % 3; rw [Nat.mod_eq_of_lt (by omega : 2 < n + 3)])
    rw [(cyc_lift_apply hc _).1 2 (Lab.L 0), dif_pos hlt, hk]
    simp [castR, psi]
  refine ⟨⟨_, hpsi, hval⟩, fun p hp => ?_⟩
  obtain ⟨hnn, _, _⟩ := (gm_mem_core_iff _ _).1 hp
  have hd := gm_diag_tight (Mcyc q n c) hT hp (Lab.L 0)
  have h1 : p (c 2, Lab.L 0) ≤ gpay p (fun _ => Lab.L 0) :=
    Finset.single_le_sum (f := fun u => p (u, Lab.L 0)) (fun u _ => hnn (u, Lab.L 0))
      (Finset.mem_univ (c 2))
  rw [hd, hdiag] at h1
  exact h1

end TriMarket.Gaps
