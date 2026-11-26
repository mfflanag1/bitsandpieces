import TreeCycle.Pilot.L01_diag_facts
import TreeCycle.Pilot.L02_diag_tight
import TreeCycle.Pilot.L03_coreMax_unique
import TreeCycle.Pilot.L04_tri_ell_facts
import TreeCycle.Pilot.L05_tri_alloc_nonneg
import TreeCycle.Pilot.L06_tri_cover_weak
import TreeCycle.Pilot.L07_tri_cover_strong
import TreeCycle.Pilot.L08_tri_diag
import TreeCycle.Pilot.L09_tri_alloc_mem_core
import TreeCycle.Pilot.L10_tri_phi_psi
import TreeCycle.Pilot.L11_tri_phi_ge
import TreeCycle.Pilot.L12_tri_worth_le_five
import TreeCycle.Pilot.L13_tri_core_diag
import TreeCycle.Pilot.L14_tri_weak_equal
import TreeCycle.Pilot.L15_tri_step
import TreeCycle.Pilot.L16_tri_unmatched
import TreeCycle.Pilot.L17_tri_ub0
import TreeCycle.Pilot.L18_tri_ub12
import TreeCycle.Pilot.L19_tri_attain0
import TreeCycle.Pilot.L20_tri_attain1
import TreeCycle.Pilot.L21_tri_attain2
import TreeCycle.Pilot.L22_tri_core_max
import TreeCycle.Pilot.L23_tri_pstar_mem
import TreeCycle.Pilot.L24_tri_pstar_prot
import TreeCycle.Pilot.L25_tri_leximin
import TreeCycle.Pilot.L26_tri_rho_upper
import TreeCycle.Pilot.L27_sub_spec
import TreeCycle.Pilot.L28_sub_unmatched_card
import TreeCycle.Pilot.L29_sub_worth_le_three
import TreeCycle.Pilot.L30_sub_worth_cases
import TreeCycle.Pilot.L31_sub_colWit_covers
import TreeCycle.Pilot.L32_sub_colWit_total
import TreeCycle.Pilot.L33_sub_thrCol_good
import TreeCycle.Pilot.L34_sub_good_exists
import TreeCycle.Pilot.L35_sub_T_eq
import TreeCycle.Pilot.L36_sub_core_max
import TreeCycle.Pilot.L37_sub_ystar
import TreeCycle.Pilot.L38_sub_lower
import TreeCycle.Pilot.L39_net_mnat_affine
import TreeCycle.Pilot.L40_net_mnat_compl
import TreeCycle.Pilot.L41_net_mnat_first
import TreeCycle.Pilot.L42_net_mnat_max
import TreeCycle.Pilot.L43_net_fa_exchange_X
import TreeCycle.Pilot.L44_net_fa_exchange_Y
import TreeCycle.Pilot.L45_net_identities
import TreeCycle.Pilot.L46_net_u_le_best
import TreeCycle.Pilot.L47_net_u_le_best_sub
import TreeCycle.Pilot.L48_net_total_le
import TreeCycle.Pilot.L49_net_u_eq_of_allowed
import TreeCycle.Pilot.L50_net_total_eq
import TreeCycle.Pilot.L51_net_teamsOf_matching
import TreeCycle.Pilot.L52_net_trades_in
import TreeCycle.Pilot.L53_net_chain_forward
import TreeCycle.Pilot.L54_net_chain_backward
import TreeCycle.Pilot.L55_net_eq_biUnion
import TreeCycle.Pilot.L56_net_sum_biUnion
import TreeCycle.Pilot.L57_net_allowed_biUnion
import TreeCycle.Pilot.L58_net_value_eq
import TreeCycle.Pilot.Sanity

/-!
# Pilot: main theorems, assembled from the lemma files

No `sorry` here: every main theorem is proved from the pilot lemmas `L01`–`L58`
(which may still be `sorry` until the swarm fills them). See `PILOT/STATEMENTS.md`
for the map to the paper.

* (a) Triangle family `M_q`, all `q` (Section 3: `lem:triangle`, `prop:target`,
  `prop:rho-triangle`, `eq:ideals`).
* (b) Subsidy family `M^ℓ`, all `ℓ` (Section 6.4: `prop:family`, `eq:familyvalues`).
* (c) Appendix B, Lemma B.1 (`lem:network`), parts (a) and (b).
-/

namespace TriMarket.Pilot.Main

open Finset TriMarket LexCore TriMarket.Pilot TriMarket.Pilot.Net

/-! ## (a) The triangle market `M_q` for every `q` -/

/-- `lem:triangle`: `T = 6q + 1`. -/
theorem triangle_T_eq (q : ℕ) : (Mq q).v univ = 6 * (q : ℚ) + 1 :=
  (tri_alloc_mem_core q).1

/-- `lem:triangle`: the diagonal matching is optimal. -/
theorem triangle_diag_optimal (q : ℕ) :
    IsMatching (diag (Lab q)) ∧ ∑ t ∈ diag (Lab q), (Mq q).worth t = (Mq q).v univ := by
  refine ⟨(diag_facts (Mq q) (fun _ => 0)).2.1, ?_⟩
  rw [(diag_facts (Mq q) (fun _ => 0)).2.2, (tri_diag q).2, triangle_T_eq]

/-- `lem:triangle`: `φ ∈ core(M_q)`. -/
theorem triangle_phi_mem (q : ℕ) : phi q ∈ (Mq q).core := by
  rw [(tri_phi_psi q).1]
  exact (tri_alloc_mem_core q).2 _ (tri_phi_psi q).2.1

/-- `lem:triangle`: `ψ ∈ core(M_q)`. -/
theorem triangle_psi_mem (q : ℕ) : psi q ∈ (Mq q).core := by
  rw [(tri_phi_psi q).2.2.1]
  exact (tri_alloc_mem_core q).2 _ (tri_phi_psi q).2.2.2

/-- `lem:triangle`: every coordinate of `φ` is at least `τ = 1/(3(q+1))`. -/
theorem triangle_phi_ge (q : ℕ) (i : Player (Lab q)) : 1 / (3 * ((q : ℚ) + 1)) ≤ phi q i :=
  tri_phi_ge q i

/-- `lem:triangle`: every team has worth at most `5`. -/
theorem triangle_worth_le_five (q : ℕ) (t : Team (Lab q)) : (Mq q).worth t ≤ 5 :=
  tri_worth_le_five q t

/-- `prop:rho-triangle`, (`eq:ideals`): the core maxima are `H`. -/
theorem triangle_core_max (q : ℕ) (i : Player (Lab q)) : IsCoreMax (Mq q) i (H q i) :=
  tri_core_max q i

/-- `prop:target`: `c_(L_0)` has core maximum `1` and leximin payoff `1/(3(q+1))`. -/
theorem triangle_target (q : ℕ) :
    IsCoreMax (Mq q) (2, Lab.L 0) 1 ∧
      ∀ x, IsLeximin (Mq q).core x → x (2, Lab.L 0) = 1 / (3 * ((q : ℚ) + 1)) :=
  ⟨tri_core_max q (2, Lab.L 0), fun x hx => tri_leximin x hx⟩

/-- `prop:rho-triangle`: `ρ(M_q) = 1/(2q+3)`, attained by the positive allocation `p*`. -/
theorem triangle_rho_eq (q : ℕ) :
    (pstar q ∈ (Mq q).core ∧ Protected (H q) (1 / (2 * (q : ℚ) + 3)) (pstar q) ∧
        ∀ i, 0 < pstar q i) ∧
      ∀ θ p, p ∈ (Mq q).core → Protected (H q) θ p → θ ≤ 1 / (2 * (q : ℚ) + 3) :=
  ⟨⟨tri_pstar_mem q, (tri_pstar_prot q).1, (tri_pstar_prot q).2⟩,
    fun θ p hp hθ => tri_rho_upper θ p hp hθ⟩

/-! ## (b) The subsidy family `M^ℓ` for every `ℓ` -/

/-- `eq:familyvalues`: `T = 3(2ℓ+1)`. -/
theorem subsidy_T_eq (ℓ : ℕ) : (Msub ℓ).v univ = 3 * (2 * (ℓ : ℚ) + 1) :=
  sub_T_eq ℓ

/-- `eq:familyvalues`: `H_i = 3` for every player. -/
theorem subsidy_core_max (ℓ : ℕ) (i : Player (Fin (2 * ℓ + 1))) : IsCoreMax (Msub ℓ) i 3 :=
  sub_core_max ℓ i

/-- `prop:family`: `M^ℓ` is admissible (`T > 0`, nonempty core). -/
theorem subsidy_admissible (ℓ : ℕ) : 0 < (Msub ℓ).v univ ∧ (Msub ℓ).core.Nonempty := by
  refine ⟨by rw [subsidy_T_eq]; positivity, ?_⟩
  obtain ⟨p, hp, -⟩ := (subsidy_core_max ℓ (0, 0)).1
  exact ⟨p, hp⟩

/-- `eq:familyvalues`: the protected subsidy (`eq:subsidy`), with floors `H_i/3` given by the
core maxima `H` of `M^ℓ`, is `s(M^ℓ) = 2ℓ`: `ystar` is feasible with `y(N) - T = 2ℓ`, and
every feasible `y` has `y(N) - T ≥ 2ℓ`. -/
theorem subsidy_value (ℓ : ℕ) (H : Player (Fin (2 * ℓ + 1)) → ℚ)
    (hH : ∀ i, IsCoreMax (Msub ℓ) i (H i)) :
    (SubsidyFeasible (Msub ℓ) H (ystar ℓ) ∧ ∑ i, ystar ℓ i - (Msub ℓ).v univ = 2 * ℓ) ∧
      ∀ y, SubsidyFeasible (Msub ℓ) H y → 2 * (ℓ : ℚ) ≤ ∑ i, y i - (Msub ℓ).v univ := by
  have h3 : H = fun _ => 3 := funext fun i => coreMax_unique _ (hH i) (subsidy_core_max ℓ i)
  subst h3
  refine ⟨⟨(sub_ystar ℓ).1, ?_⟩, fun y hy => ?_⟩
  · rw [(sub_ystar ℓ).2, subsidy_T_eq]; ring
  · have := sub_lower ℓ y hy
    rw [subsidy_T_eq]; linarith

/-- `prop:family`: for the matching `P` of special teams, `k = ℓ + 1` players per sector are
unmatched, `ω(M^ℓ, P) = w(P) + (1/3) Σ_U H_i - T = 2ℓ`, and this is equality in
(`eq:integral`): `2ℓ = 2(k-1)/(3(2k-1)) · T`. -/
theorem subsidy_omega (ℓ : ℕ) (H : Player (Fin (2 * ℓ + 1)) → ℚ)
    (hH : ∀ i, IsCoreMax (Msub ℓ) i (H i)) :
    ∑ t ∈ Psp ℓ, (Msub ℓ).worth t + (1 / 3) * ∑ i ∈ univ \ (Psp ℓ).biUnion members, H i
        - (Msub ℓ).v univ = 2 * ℓ ∧
      (univ \ (Psp ℓ).biUnion members).card = 3 * (ℓ + 1) ∧
      2 * (ℓ : ℚ) = 2 * (((ℓ : ℚ) + 1) - 1) / (3 * (2 * ((ℓ : ℚ) + 1) - 1)) * (Msub ℓ).v univ := by
  have h3 : H = fun _ => 3 := funext fun i => coreMax_unique _ (hH i) (subsidy_core_max ℓ i)
  subst h3
  have hc := sub_unmatched_card ℓ
  refine ⟨?_, hc, ?_⟩
  · rw [(sub_spec ℓ).2.2, subsidy_T_eq, Finset.sum_const, hc, nsmul_eq_mul]
    push_cast; ring
  · have h : 3 * (2 * ((ℓ : ℚ) + 1) - 1) = 3 * (2 * (ℓ : ℚ) + 1) := by ring
    have h0 : 3 * (2 * (ℓ : ℚ) + 1) ≠ 0 := by positivity
    rw [subsidy_T_eq, h, div_mul_cancel₀ _ h0]; ring

/-! ## (c) Appendix B, Lemma B.1 (`lem:network`) -/

/-- `lem:network`(a), sector 1: `g` and its reversal satisfy (`eq:exchange`). -/
theorem lemma_B1_a_first {α : Type*} [DecidableEq α] (P : ℚ) (hP : 0 < P) (Y : Finset α) :
    MNatConcave Y (gOf ∅ Y fun _ S => uFirst P S) ∧
      MNatConcave Y (fun Z => gOf ∅ Y (fun _ S => uFirst P S) (Y \ Z)) :=
  ⟨net_mnat_first P hP.le Y, net_mnat_compl (net_mnat_first P hP.le Y)⟩

/-- `lem:network`(a), sector `K`: `g` and its reversal satisfy (`eq:exchange`). -/
theorem lemma_B1_a_last {α : Type*} [DecidableEq α] (P : ℚ) (hP : 0 < P) (w : α → ℚ)
    (hw : ∀ x, 0 ≤ w x) (X : Finset α) :
    MNatConcave X (gOf X ∅ fun B _ => uLast P w B) ∧
      MNatConcave X (fun Z => gOf X ∅ (fun B _ => uLast P w B) (X \ Z)) := by
  have h : MNatConcave X (gOf X ∅ fun B _ => uLast P w B) :=
    net_mnat_affine (h := fun Z => maxOr0 (Z ∩ X) (fun x => P + w x)) (fun _ => -P) 0
      (net_mnat_max X _ fun x => by linarith [hw x]) (net_identities P w X ∅).1
  exact ⟨h, net_mnat_compl h⟩

/-- `lem:network`(a), interior sectors: `g` and its reversal satisfy (`eq:exchange`). -/
theorem lemma_B1_a_interior {α : Type*} [DecidableEq α] (P : ℚ) (hP : 0 < P) (w : α → ℚ)
    (hw : ∀ x, 0 ≤ w x) (X Y : Finset α) (hXY : Disjoint X Y) :
    MNatConcave (X ∪ Y) (gOf X Y (uInterior P w)) ∧
      MNatConcave (X ∪ Y) (fun Z => gOf X Y (uInterior P w) ((X ∪ Y) \ Z)) := by
  have hc : ∀ x, 0 ≤ 2 * P + w x := fun x => by linarith [hw x]
  have hfa : MNatConcave (X ∪ Y) (fa X Y fun x => 2 * P + w x) := by
    intro Z₁ h₁ Z₂ h₂ i hi
    rcases Finset.mem_union.mp (h₁ (Finset.mem_sdiff.mp hi).1) with hX | hY
    · exact net_fa_exchange_X hXY _ hc h₁ h₂ hi hX
    · exact net_fa_exchange_Y hXY _ hc h₁ h₂ hi hY
  have h : MNatConcave (X ∪ Y) (gOf X Y (uInterior P w)) :=
    net_mnat_affine _ _ hfa ((net_identities P w X Y).2 hXY)
  exact ⟨h, net_mnat_compl h⟩

/-- `lem:network`(b): for `P > W`, a set of trades on which some player is not on an allowed
set has total value at most `W - P`, and for every coalition `C` the largest total value of a
set of trades among players of `C` equals `v(C)`. -/
theorem lemma_B1_b {n : ℕ} {J : Type*} [Fintype J] [DecidableEq J] (M : PathMarket n J)
    {P : ℚ} (hP : M.W < P) :
    (∀ Ψ : Finset (Trade n J), (∃ p, ¬ Allowed Ψ p) → M.totalValue P Ψ ≤ M.W - P) ∧
      ∀ C : Finset (PPlayer n J),
        (tradesIn C).powerset.sup' ⟨∅, empty_mem_powerset _⟩ (M.totalValue P) = M.v C :=
  ⟨fun Ψ h => net_total_le M hP Ψ h, net_value_eq M hP⟩

end TriMarket.Pilot.Main
