import TreeCycle.Gaps.DefsGraph
import TreeCycle.Gaps.DefsSimplex
import TreeCycle.Pilot.Main
import TreeCycle.Gaps.L19_coreR_of_core
import TreeCycle.Gaps.L21_mem_coreR_iff
import TreeCycle.Gaps.L48_gm_v_univ_eq_of_cover
import TreeCycle.Gaps.L60_cyc_lift_covers
import TreeCycle.Gaps.L61_cyc_diag

/-!
# Gaps lemma L62: `cyc_T`

Group: cycle. Difficulty guess: medium. Uses: `coreR_of_core` (L19_coreR_of_core), `mem_coreR_iff` (L21_mem_coreR_iff), `gm_v_univ_eq_of_cover` (L48_gm_v_univ_eq_of_cover), `cyc_lift_covers` (L60_cyc_lift_covers), `cyc_diag` (L61_cyc_diag).

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `GAPS/check_lemma.sh` compares it with `GAPS/frozen/L62_cyc_T.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Gaps

open Finset TriMarket TriMarket.Pilot

/-- `lem:transfer`(a), iterated: `T' = 6q+1+4qn`, the diagonal matching is optimal, and the lift of every core allocation of `M_q` is in `core(M_(G,q))`.

**Proof hint.** Let `z ∈ (Mq q).coreR` (`mem_coreR_iff`: `z ≥ 0`, covers, `∑ z = 6q+1` using `Pilot.Main.triangle_T_eq`). `cyc_lift_covers` gives a nonnegative cover. Its total: `∑_i cycLift z i = ∑_j gpay (cycLift z) (fun _ => j)` (`Fintype.sum_prod_type`, `Finset.sum_comm`, `gpay`) `= ∑_j payR z (j,j,j) + 4qn` (`cyc_diag`) `= ∑ z + 4qn` (`Fintype.sum_prod_type`, `Fin.sum_univ_three`). The diagonal matching `univ.image (fun j => fun _ : V => j)` is a `GIsMatching` with worth `∑_j worth (fun _ => j)` (`Finset.sum_image`; injective since `V` is nonempty: `c 0`), equal to the same number (`cyc_diag`). `gm_v_univ_eq_of_cover`. For the `T` part apply this with `z = castR (phi q)` (`coreR_of_core`/`Pilot.Main.triangle_phi_mem`), or with any element of `(Mq q).coreR`. -/
theorem cyc_T {V : Type*} [Fintype V] [DecidableEq V] (q n : ℕ) (c : Fin (n + 3) → V) :
    (Mcyc q n c).v univ = 6 * (q : ℝ) + 1 + 4 * q * n ∧
      ∀ z ∈ (Mq q).coreR, cycLift q n c z ∈ (Mcyc q n c).core := by
  classical
  haveI : Nonempty V := ⟨c 0⟩
  set W : ℝ := 6 * (q : ℝ) + 1 + 4 * q * n with hWdef
  -- diagonal matching
  have hP : GIsMatching (univ.image fun j : Lab q => fun _ : V => j) := by
    intro t ht t' ht' hne u
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at ht ht'
    obtain ⟨a, rfl⟩ := ht
    obtain ⟨b, rfl⟩ := ht'
    intro h
    apply hne
    have hab : a = b := h
    rw [hab]
  have hPW : ∑ t ∈ univ.image (fun j : Lab q => fun _ : V => j), (Mcyc q n c).worth t = W := by
    rw [Finset.sum_image (fun a _ b _ h => congrFun h (c 0))]
    exact (cyc_diag q n c).2.2
  -- the key computation for every nonnegative allocation with total 6q+1
  have key : ∀ z : Player (Lab q) → ℝ, (∀ i, 0 ≤ z i) → (∀ t, ((Mq q).worth t : ℝ) ≤ payR z t) →
      ∑ i, z i = 6 * (q : ℝ) + 1 →
      (Mcyc q n c).v univ = W ∧ cycLift q n c z ∈ (Mcyc q n c).core := by
    intro z h0 hcov hs
    obtain ⟨hn, hcv⟩ := cyc_lift_covers q n c h0 hcov
    have hsum : ∑ i, cycLift q n c z i = ∑ j : Lab q, gpay (cycLift q n c z) (fun _ => j) := by
      simp only [gpay]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hpay : ∑ j : Lab q, payR z (j, j, j) = ∑ i, z i := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp [payR, Fin.sum_univ_three]
    have hD : ∑ j : Lab q, Dcol j = 4 * (q : ℝ) := by
      simp [Fintype.sum_sum_type, Fin.sum_univ_succ, Dcol]
      ring
    have hpW : ∑ i, cycLift q n c z i = W := by
      rw [hsum, Finset.sum_congr rfl (fun j _ => (cyc_diag q n c).2.1 z j), Finset.sum_add_distrib,
        ← Finset.mul_sum, hD, hpay, hs, hWdef]
      ring
    have := gm_v_univ_eq_of_cover (Mcyc q n c) hn hcv hP hpW hPW
    exact this
  -- the triangle allocation phi gives the value
  have hphi := coreR_of_core (Mq q) (Pilot.Main.triangle_phi_mem q)
  obtain ⟨h0, hc, hs⟩ := (mem_coreR_iff (Mq q) _).1 hphi
  have hT : ∑ i, castR (phi q) i = 6 * (q : ℝ) + 1 := by
    rw [hs, Pilot.Main.triangle_T_eq]
    push_cast
    ring
  refine ⟨(key _ h0 hc hT).1, fun z hz => ?_⟩
  obtain ⟨h0', hc', hs'⟩ := (mem_coreR_iff (Mq q) z).1 hz
  have hT' : ∑ i, z i = 6 * (q : ℝ) + 1 := by
    rw [hs', Pilot.Main.triangle_T_eq]
    push_cast
    ring
  exact (key z h0' hc' hT').2

end TriMarket.Gaps
