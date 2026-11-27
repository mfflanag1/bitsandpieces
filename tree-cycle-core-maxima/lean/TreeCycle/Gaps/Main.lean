import TreeCycle.Gaps.L01_coreOf_isCompact
import TreeCycle.Gaps.L02_coreOf_convex
import TreeCycle.Gaps.L03_exists_coreMax
import TreeCycle.Gaps.L04_coreMaxIn_unique
import TreeCycle.Gaps.L05_upR_le_iff
import TreeCycle.Gaps.L06_upR_lipschitz
import TreeCycle.Gaps.L07_continuous_sortedUpR
import TreeCycle.Gaps.L08_sortedUpR_indep
import TreeCycle.Gaps.L09_exists_lexMax_prefix
import TreeCycle.Gaps.L10_exists_lexMax
import TreeCycle.Gaps.L11_lexLtR_trichotomy
import TreeCycle.Gaps.L12_lexLtR_up_of_threshold
import TreeCycle.Gaps.L13_lexLtR_sortedUp_of_threshold
import TreeCycle.Gaps.L14_lexLtR_midpoint
import TreeCycle.Gaps.L15_exists_isLeximinR
import TreeCycle.Gaps.L16_isLeximinR_min_ge
import TreeCycle.Gaps.L17_isLeximinR_unique
import TreeCycle.Gaps.L18_vR_eq
import TreeCycle.Gaps.L19_coreR_of_core
import TreeCycle.Gaps.L20_sum_biUnion_membersR
import TreeCycle.Gaps.L21_mem_coreR_iff
import TreeCycle.Gaps.L22_diag_tightR
import TreeCycle.Gaps.L23_tri_core_diagR
import TreeCycle.Gaps.L24_tri_weak_equalR
import TreeCycle.Gaps.L25_tri_stepR
import TreeCycle.Gaps.L26_tri_unmatchedR
import TreeCycle.Gaps.L27_tri_ub0R
import TreeCycle.Gaps.L28_tri_ub12R
import TreeCycle.Gaps.L29_tri_core_maxR
import TreeCycle.Gaps.L30_tri_leximinR
import TreeCycle.Gaps.L31_tri_rho_upperR
import TreeCycle.Gaps.L32_sub_core_maxR
import TreeCycle.Gaps.L33_sub_lowerR
import TreeCycle.Gaps.L34_subsidyFeasibleR_cast
import TreeCycle.Gaps.L35_simp_toParams_ell
import TreeCycle.Gaps.L36_simp_toParams_feasible
import TreeCycle.Gaps.L37_simp_alloc_toParams
import TreeCycle.Gaps.L38_simp_toParams_alloc
import TreeCycle.Gaps.L39_simp_alloc_congr
import TreeCycle.Gaps.L40_simp_paramsOf_feasible
import TreeCycle.Gaps.L41_simp_coordsOf
import TreeCycle.Gaps.L42_simp_injOn
import TreeCycle.Gaps.L43_simp_affine
import TreeCycle.Gaps.L44_simp_card
import TreeCycle.Gaps.L45_gm_sum_biUnion
import TreeCycle.Gaps.L46_gm_worth_le_v
import TreeCycle.Gaps.L47_gm_mem_core_iff
import TreeCycle.Gaps.L48_gm_v_univ_eq_of_cover
import TreeCycle.Gaps.L49_gm_unmatched_le
import TreeCycle.Gaps.L50_gm_diag_tight
import TreeCycle.Gaps.L51_gm_shift_mem_core
import TreeCycle.Gaps.L52_gm_partial_iii
import TreeCycle.Gaps.L53_cycle_of_not_acyclic
import TreeCycle.Gaps.L54_lab_card
import TreeCycle.Gaps.L55_arith_small
import TreeCycle.Gaps.L56_cyc_worth
import TreeCycle.Gaps.L57_cyc_pay_lift
import TreeCycle.Gaps.L58_cyc_lift_apply
import TreeCycle.Gaps.L59_chain_ineq
import TreeCycle.Gaps.L60_cyc_lift_covers
import TreeCycle.Gaps.L61_cyc_diag
import TreeCycle.Gaps.L62_cyc_T
import TreeCycle.Gaps.L63_cyc_onGraph
import TreeCycle.Gaps.L64_cyc_pair_values
import TreeCycle.Gaps.L65_cyc_pos_alloc
import TreeCycle.Gaps.L66_cyc_matching
import TreeCycle.Gaps.L67_cyc_unmatched
import TreeCycle.Gaps.L68_cyc_leximin
import TreeCycle.Gaps.L69_cyc_coreMax_cL0
import TreeCycle.Gaps.L70_cyc_attain_one
import TreeCycle.Gaps.L71_cyc_rho_upper
import TreeCycle.Gaps.L72_exists_adj_of_connected
import TreeCycle.Gaps.L73_oneTeam_core
import TreeCycle.Gaps.L74_oneTeam_facts
import TreeCycle.Gaps.L75_oneTeam_rho
import TreeCycle.Gaps.L76_oneTeam_leximin
import TreeCycle.Gaps.Sanity

namespace TriMarket.Gaps.Main

open Finset TriMarket TriMarket.Pilot TriMarket.Gaps

/-! ## (1) Triangle `M_q` over ℝ -/

theorem triangle_T_eqR (q : ℕ) : (Mq q).vR univ = 6 * (q : ℝ) + 1 := by
  rw [vR_eq, Pilot.Main.triangle_T_eq]; push_cast; ring

theorem triangle_diag_optimalR (q : ℕ) :
    IsMatching (diag (Lab q)) ∧ ∑ t ∈ diag (Lab q), ((Mq q).worth t : ℝ) = (Mq q).vR univ := by
  refine ⟨(Pilot.Main.triangle_diag_optimal q).1, ?_⟩
  rw [vR_eq, ← (Pilot.Main.triangle_diag_optimal q).2]; push_cast; rfl

theorem triangle_phi_psi_memR (q : ℕ) :
    castR (phi q) ∈ (Mq q).coreR ∧ castR (psi q) ∈ (Mq q).coreR :=
  ⟨coreR_of_core _ (Pilot.Main.triangle_phi_mem q), coreR_of_core _ (Pilot.Main.triangle_psi_mem q)⟩

theorem triangle_phi_geR (q : ℕ) (i : Player (Lab q)) :
    1 / (3 * ((q : ℝ) + 1)) ≤ castR (phi q) i := by
  have h : ((1 / (3 * ((q : ℚ) + 1)) : ℚ) : ℝ) ≤ ((phi q i : ℚ) : ℝ) :=
    Rat.cast_le.mpr (Pilot.Main.triangle_phi_ge q i)
  push_cast at h; exact h

theorem triangle_core_maxR (q : ℕ) (i : Player (Lab q)) :
    IsCoreMaxIn (Mq q).coreR i (H q i : ℝ) :=
  tri_core_maxR q i

theorem triangle_targetR (q : ℕ) :
    IsCoreMaxIn (Mq q).coreR (2, Lab.L 0) 1 ∧ (∃ x, IsLeximinR (Mq q).coreR x) ∧
      ∀ x, IsLeximinR (Mq q).coreR x → x (2, Lab.L 0) = 1 / (3 * ((q : ℝ) + 1)) := by
  refine ⟨?_, ?_, fun x hx => tri_leximinR x hx⟩
  · have h := tri_core_maxR q (2, Lab.L 0)
    have h1 : ((H q (2, Lab.L 0) : ℚ) : ℝ) = 1 := by simp [H]
    rwa [h1] at h
  · refine exists_isLeximinR ⟨_, (triangle_phi_psi_memR q).1⟩ ?_ (coreOf_convex _)
    exact coreOf_isCompact _ fun S => by rw [vR_eq]; exact_mod_cast v_nonneg _ S

theorem triangle_rho_eqR (q : ℕ) :
    (castR (pstar q) ∈ (Mq q).coreR ∧
        ProtectedR (castR (H q)) (1 / (2 * (q : ℝ) + 3)) (castR (pstar q)) ∧
        ∀ i, 0 < castR (pstar q) i) ∧
      ∀ θ p, p ∈ (Mq q).coreR → ProtectedR (castR (H q)) θ p → θ ≤ 1 / (2 * (q : ℝ) + 3) := by
  obtain ⟨⟨hm, hpr, hpos⟩, -⟩ := Pilot.Main.triangle_rho_eq q
  refine ⟨⟨coreR_of_core _ hm, fun i => ?_, fun i => ?_⟩, fun θ p hp hθ => tri_rho_upperR θ p hp hθ⟩
  · have h : ((1 / (2 * (q : ℚ) + 3) * H q i : ℚ) : ℝ) ≤ ((pstar q i : ℚ) : ℝ) :=
      Rat.cast_le.mpr (hpr i)
    push_cast at h; exact h
  · have := hpos i; unfold castR; exact_mod_cast this

/-! ## (2) Subsidy family over ℝ -/

theorem subsidy_T_eqR (ℓ : ℕ) : (Msub ℓ).vR univ = 3 * (2 * (ℓ : ℝ) + 1) := by
  rw [vR_eq, Pilot.Main.subsidy_T_eq]; push_cast; ring

theorem subsidy_core_maxR (ℓ : ℕ) (i : Player (Fin (2 * ℓ + 1))) :
    IsCoreMaxIn (Msub ℓ).coreR i 3 :=
  sub_core_maxR ℓ i

theorem subsidy_admissibleR (ℓ : ℕ) : 0 < (Msub ℓ).vR univ ∧ (Msub ℓ).coreR.Nonempty := by
  refine ⟨by rw [subsidy_T_eqR]; positivity, ?_⟩
  obtain ⟨p, hp, -⟩ := (subsidy_core_maxR ℓ (0, 0)).1
  exact ⟨p, hp⟩

theorem subsidy_valueR (ℓ : ℕ) (H : Player (Fin (2 * ℓ + 1)) → ℝ)
    (hH : ∀ i, IsCoreMaxIn (Msub ℓ).coreR i (H i)) :
    (SubsidyFeasibleR (Msub ℓ) H (castR (ystar ℓ)) ∧
        ∑ i, castR (ystar ℓ) i - (Msub ℓ).vR univ = 2 * ℓ) ∧
      ∀ y, SubsidyFeasibleR (Msub ℓ) H y → 2 * (ℓ : ℝ) ≤ ∑ i, y i - (Msub ℓ).vR univ := by
  have h3 : H = fun _ => 3 :=
    funext fun i => coreMaxIn_unique (hH i) (subsidy_core_maxR ℓ i)
  subst h3
  have hc : castR (fun _ : Player (Fin (2 * ℓ + 1)) => (3 : ℚ)) = fun _ => (3 : ℝ) := by
    funext i; simp [castR]
  obtain ⟨hf, hs⟩ := sub_ystar ℓ
  have hf' := subsidyFeasibleR_cast (Msub ℓ) hf
  rw [hc] at hf'
  refine ⟨⟨hf', ?_⟩, fun y hy => ?_⟩
  · rw [subsidy_T_eqR]
    have : ∑ i, castR (ystar ℓ) i = ((∑ i, ystar ℓ i : ℚ) : ℝ) := by simp [castR]
    rw [this, hs]; push_cast; ring
  · have := sub_lowerR ℓ y hy
    rw [subsidy_T_eqR]; linarith

theorem subsidy_omegaR (ℓ : ℕ) (H : Player (Fin (2 * ℓ + 1)) → ℝ)
    (hH : ∀ i, IsCoreMaxIn (Msub ℓ).coreR i (H i)) :
    ∑ t ∈ Psp ℓ, ((Msub ℓ).worth t : ℝ) + (1 / 3) * ∑ i ∈ univ \ (Psp ℓ).biUnion members, H i
        - (Msub ℓ).vR univ = 2 * ℓ ∧
      (univ \ (Psp ℓ).biUnion members).card = 3 * (ℓ + 1) ∧
      2 * (ℓ : ℝ) = 2 * (((ℓ : ℝ) + 1) - 1) / (3 * (2 * ((ℓ : ℝ) + 1) - 1)) * (Msub ℓ).vR univ := by
  have h3 : H = fun _ => 3 :=
    funext fun i => coreMaxIn_unique (hH i) (subsidy_core_maxR ℓ i)
  subst h3
  obtain ⟨h1, h2, -⟩ := Pilot.Main.subsidy_omega ℓ (fun _ => 3) (fun i => Pilot.Main.subsidy_core_max ℓ i)
  refine ⟨?_, h2, ?_⟩
  · rw [vR_eq]
    have h1' : ((∑ t ∈ Psp ℓ, (Msub ℓ).worth t + (1 / 3) * ∑ i ∈ univ \ (Psp ℓ).biUnion members, (3 : ℚ)
        - (Msub ℓ).v univ : ℚ) : ℝ) = ((2 * ℓ : ℚ) : ℝ) := by rw [h1]
    push_cast at h1'; linarith
  · rw [subsidy_T_eqR]
    have h : 3 * (2 * ((ℓ : ℝ) + 1) - 1) = 3 * (2 * (ℓ : ℝ) + 1) := by ring
    have h0 : 3 * (2 * (ℓ : ℝ) + 1) ≠ 0 := by positivity
    rw [h, div_mul_cancel₀ _ h0]; ring

/-! ## (3) prop:simplex -/

theorem triangle_simplex (q : ℕ) :
    (∀ p ∈ (Mq q).core, (toParams q p).Feasible q ∧ alloc q (toParams q p) = p) ∧
      (∀ π : Params, π.Feasible q →
        alloc q π ∈ (Mq q).core ∧ (toParams q (alloc q π)).Agree q π) ∧
      ∃ Φ : (SIdx q → ℚ) →ᵃ[ℚ] (Player (Lab q) → ℚ),
        Set.InjOn Φ {w | ∑ k, w k = 1} ∧ Φ '' stdSimplex ℚ (SIdx q) = (Mq q).core ∧
          Fintype.card (SIdx q) = 4 * q + 3 := by
  refine ⟨fun p hp => ⟨simp_toParams_feasible hp, simp_alloc_toParams hp⟩,
    fun π hπ => ⟨(tri_alloc_mem_core q).2 π hπ, simp_toParams_alloc q π⟩, ?_⟩
  obtain ⟨Φ, hΦ⟩ := simp_affine q
  refine ⟨Φ, fun w hw w' hw' h => simp_injOn hw hw' (by rw [← hΦ, ← hΦ]; exact h), ?_,
    simp_card q⟩
  ext p
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [hΦ]
    exact (tri_alloc_mem_core q).2 _ (simp_paramsOf_feasible hw)
  · intro hp
    obtain ⟨hmem, hag⟩ := simp_coordsOf (simp_toParams_feasible hp)
    refine ⟨_, hmem, ?_⟩
    rw [hΦ, simp_alloc_congr hag, simp_alloc_toParams hp]

/-! ## (4) thm:class(a) -/

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem class_a (G : SimpleGraph V) (hG : ¬ G.IsAcyclic) (q : ℕ) :
    ∃ M : GMarket V (Lab q), M.OnGraph G ∧ M.Admissible ∧ Fintype.card (Lab q) = 3 * q + 1 ∧
      (∀ u v i j, M.A u v i j + M.A v u j i ∈ ({0, 1, 2} : Set ℝ)) ∧
      (∃ p ∈ M.core, ∀ i, 0 < p i) ∧
      (∃ H : V × Lab q → ℝ, ∀ i, IsCoreMaxIn M.core i (H i)) ∧
      (∀ H : V × Lab q → ℝ, (∀ i, IsCoreMaxIn M.core i (H i)) →
        ∀ θ p, p ∈ M.core → ProtectedR H θ p → θ ≤ 1 / (2 * (q : ℝ) + 2)) ∧
      ∃ i, IsCoreMaxIn M.core i 1 ∧ (∃ x, IsLeximinR M.core x) ∧
        ∀ x, IsLeximinR M.core x → x i = 1 / ((Fintype.card V : ℝ) * ((q : ℝ) + 1)) := by
  obtain ⟨n, c, hc, hadj⟩ := cycle_of_not_acyclic hG
  obtain ⟨z, hz, hzlow⟩ := cyc_pos_alloc (q := q) hc
  have hK : (0 : ℝ) < Fintype.card V := by
    have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨c 0⟩
    exact_mod_cast this
  have hσ : (0 : ℝ) < 1 / ((Fintype.card V : ℝ) * ((q : ℝ) + 1)) := by positivity
  have hcomp : IsCompact (Mcyc q n c).core :=
    coreOf_isCompact _ (gm_worth_le_v (Mcyc q n c)).1
  refine ⟨Mcyc q n c, cyc_onGraph hadj, ⟨?_, z, hz⟩, lab_card q, cyc_pair_values hc,
    ⟨z, hz, fun i => lt_of_lt_of_le hσ (hzlow i)⟩, ?_, fun H hH θ p hp hθ =>
      cyc_rho_upper hc H hH θ p hp hθ, (c 2, Lab.L 0), cyc_coreMax_cL0 hc,
      exists_isLeximinR ⟨z, hz⟩ hcomp (coreOf_convex _), fun x hx => cyc_leximin hc hx⟩
  · rw [(cyc_T q n c).1]; positivity
  · choose H hH using exists_coreMax hcomp ⟨z, hz⟩
    exact ⟨H, hH⟩

/-- `thm:class`(a), `c(G) = R(G) = 0`. -/
theorem class_a_zero (G : SimpleGraph V) (hG : ¬ G.IsAcyclic) (ε : ℝ) (hε : 0 < ε) :
    ∃ q : ℕ, ∃ M : GMarket V (Lab q), M.OnGraph G ∧ M.Admissible ∧
      (∀ H : V × Lab q → ℝ, (∀ i, IsCoreMaxIn M.core i (H i)) →
        ∀ θ p, p ∈ M.core → ProtectedR H θ p → θ ≤ ε) ∧
      ∃ i, IsCoreMaxIn M.core i 1 ∧ ∀ x, IsLeximinR M.core x → x i ≤ ε := by
  obtain ⟨q, hq1, hq2⟩ := arith_small ε hε
  obtain ⟨M, hG', hadm, -, -, -, -, hρ, i, hi, -, hx⟩ := class_a G hG q
  have hK : (1 : ℝ) ≤ Fintype.card V := by
    obtain ⟨p, hp⟩ := hadm.2
    have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨i.1⟩
    exact_mod_cast this
  exact ⟨q, M, hG', hadm, fun H hH θ p hp hθ => (hρ H hH θ p hp hθ).trans hq1, i, hi,
    fun x h => (hx x h).le.trans (hq2 _ hK)⟩

/-! ## (5) thm:class(c), the example half -/

theorem class_c_example (G : SimpleGraph V) (hG : G.Connected) (hK : 2 ≤ Fintype.card V) :
    ∃ M : GMarket V Unit, M.OnGraph G ∧ M.Admissible ∧ (∀ i, IsCoreMaxIn M.core i 1) ∧
      (∃ p ∈ M.core, ProtectedR (fun _ => 1) (1 / (Fintype.card V : ℝ)) p) ∧
      (∀ (θ : ℝ) (p : V × Unit → ℝ), p ∈ M.core → ProtectedR (fun _ => 1) θ p →
        θ ≤ 1 / (Fintype.card V : ℝ)) ∧
      ∃ x, IsLeximinR M.core x ∧ ∀ i, x i = 1 / (Fintype.card V : ℝ) := by
  obtain ⟨u, v, huv⟩ := exists_adj_of_connected hG hK
  obtain ⟨hon, hadm, hmax⟩ := oneTeam_facts huv
  obtain ⟨hmem, hprot, hub⟩ := oneTeam_rho huv.ne
  obtain ⟨x, hx⟩ := exists_isLeximinR hadm.2
    (coreOf_isCompact _ (gm_worth_le_v (oneTeam u v)).1) (coreOf_convex _)
  exact ⟨oneTeam u v, hon, hadm, hmax, ⟨_, hmem, hprot⟩, hub, x, hx, oneTeam_leximin huv.ne hx⟩

end TriMarket.Gaps.Main
