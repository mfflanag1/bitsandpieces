import TreeCycle.TriMarket

/-!
# The triangle market `M_q` for `q = 3` (30 players, 10 labels)

Generated from Table `tab:entries` of the tree–cycle paper. Labels (index: name):
  0: L0, 1: O1, 2: L1, 3: R1, 4: O2, 5: L2, 6: R2, 7: O3, 8: L3, 9: R3.
Sectors `0, 1, 2` here are sectors `1, 2, 3` (players `a_t, b_t, c_t`) in the paper.
-/

namespace TriMarket.TriangleQ3

open Finset TriMarket LexCore

/-- The market `M_3`. -/
def M : Market (Fin 10) where
  A := fun t u => (![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 2, 0, 2, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 2, 0, 2, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 2, 0, 2], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0]] : Fin 10 → Fin 10 → ℚ) t u
  B := fun t v => (![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 2, 2, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 2, 2, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 2, 2, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0]] : Fin 10 → Fin 10 → ℚ) t v
  C := fun u v => (![![1, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 1, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 1, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 1]] : Fin 10 → Fin 10 → ℚ) u v

/-- The allocation `φ` of (`eq:witnesses`). -/
def phi : Player (Fin 10) → ℚ := fun i => (![![1/12, 5/6, 1/12], ![23/6, 1/12, 1/12], ![1/12, 7/12, 1/3], ![1/12, 5/6, 1/12], ![43/12, 1/12, 1/3], ![1/12, 1/3, 7/12], ![1/12, 5/6, 1/12], ![10/3, 1/12, 7/12], ![1/12, 1/12, 5/6], ![1/12, 5/6, 1/12]] : Fin 10 → Fin 3 → ℚ) i.2 i.1

/-- The allocation `ψ` of (`eq:witnesses`). -/
def psi : Player (Fin 10) → ℚ := fun i => (![![0, 0, 1], ![3, 0, 1], ![0, 0, 1], ![0, 1, 0], ![3, 0, 1], ![0, 0, 1], ![0, 1, 0], ![3, 0, 1], ![0, 0, 1], ![0, 1, 0]] : Fin 10 → Fin 3 → ℚ) i.2 i.1

/-- The `1/(2q+3)`-protected allocation of Proposition `prop:rho-triangle`. -/
def pstar : Player (Fin 10) → ℚ := fun i => (![![1/36, 31/36, 1/9], ![34/9, 1/9, 1/9], ![1/36, 11/18, 13/36], ![1/36, 31/36, 1/9], ![127/36, 1/9, 13/36], ![1/36, 13/36, 11/18], ![1/36, 31/36, 1/9], ![59/18, 1/9, 11/18], ![1/36, 1/9, 31/36], ![1/36, 31/36, 1/9]] : Fin 10 → Fin 3 → ℚ) i.2 i.1

/-- The core maxima (`eq:ideals`). -/
def H : Player (Fin 10) → ℚ := fun i => (![![1/4, 1, 1], ![4, 1, 1], ![1/4, 1, 1], ![1/4, 1, 1], ![4, 1, 1], ![1/4, 1, 1], ![1/4, 1, 1], ![4, 1, 1], ![1/4, 1, 1], ![1/4, 1, 1]] : Fin 10 → Fin 3 → ℚ) i.2 i.1

/-- Simplex vertex `alpha = 1` (Proposition `prop:simplex`). -/
def vert_alpha : Player (Fin 10) → ℚ := fun i => (![![1/4, 3/4, 0], ![4, 0, 0], ![1/4, 1/2, 1/4], ![1/4, 3/4, 0], ![15/4, 0, 1/4], ![1/4, 1/4, 1/2], ![1/4, 3/4, 0], ![7/2, 0, 1/2], ![1/4, 0, 3/4], ![1/4, 3/4, 0]] : Fin 10 → Fin 3 → ℚ) i.2 i.1

/-- Simplex vertex `h = 1` (Proposition `prop:simplex`). -/
def vert_h : Player (Fin 10) → ℚ := fun i => (![![0, 1, 0], ![4, 0, 0], ![0, 1, 0], ![0, 1, 0], ![4, 0, 0], ![0, 1, 0], ![0, 1, 0], ![4, 0, 0], ![0, 1, 0], ![0, 1, 0]] : Fin 10 → Fin 3 → ℚ) i.2 i.1

/-- Simplex vertex `l0 = 1` (Proposition `prop:simplex`). -/
def vert_l0 : Player (Fin 10) → ℚ := fun i => (![![0, 0, 1], ![3, 0, 1], ![0, 0, 1], ![0, 1, 0], ![3, 0, 1], ![0, 0, 1], ![0, 1, 0], ![3, 0, 1], ![0, 0, 1], ![0, 1, 0]] : Fin 10 → Fin 3 → ℚ) i.2 i.1

/-- Simplex vertex `d1 = 1` (Proposition `prop:simplex`). -/
def vert_d1 : Player (Fin 10) → ℚ := fun i => (![![0, 1, 0], ![3, 1, 0], ![0, 0, 1], ![0, 1, 0], ![3, 0, 1], ![0, 0, 1], ![0, 1, 0], ![3, 0, 1], ![0, 0, 1], ![0, 1, 0]] : Fin 10 → Fin 3 → ℚ) i.2 i.1

/-- Simplex vertex `r1 = 1` (Proposition `prop:simplex`). -/
def vert_r1 : Player (Fin 10) → ℚ := fun i => (![![0, 1, 0], ![4, 0, 0], ![0, 0, 1], ![0, 0, 1], ![3, 0, 1], ![0, 0, 1], ![0, 1, 0], ![3, 0, 1], ![0, 0, 1], ![0, 1, 0]] : Fin 10 → Fin 3 → ℚ) i.2 i.1

/-- Simplex vertex `d2 = 1` (Proposition `prop:simplex`). -/
def vert_d2 : Player (Fin 10) → ℚ := fun i => (![![0, 1, 0], ![4, 0, 0], ![0, 1, 0], ![0, 1, 0], ![3, 1, 0], ![0, 0, 1], ![0, 1, 0], ![3, 0, 1], ![0, 0, 1], ![0, 1, 0]] : Fin 10 → Fin 3 → ℚ) i.2 i.1

/-- Simplex vertex `r2 = 1` (Proposition `prop:simplex`). -/
def vert_r2 : Player (Fin 10) → ℚ := fun i => (![![0, 1, 0], ![4, 0, 0], ![0, 1, 0], ![0, 1, 0], ![4, 0, 0], ![0, 0, 1], ![0, 0, 1], ![3, 0, 1], ![0, 0, 1], ![0, 1, 0]] : Fin 10 → Fin 3 → ℚ) i.2 i.1

/-- Simplex vertex `d3 = 1` (Proposition `prop:simplex`). -/
def vert_d3 : Player (Fin 10) → ℚ := fun i => (![![0, 1, 0], ![4, 0, 0], ![0, 1, 0], ![0, 1, 0], ![4, 0, 0], ![0, 1, 0], ![0, 1, 0], ![3, 1, 0], ![0, 0, 1], ![0, 1, 0]] : Fin 10 → Fin 3 → ℚ) i.2 i.1

/-- Simplex vertex `r3 = 1` (Proposition `prop:simplex`). -/
def vert_r3 : Player (Fin 10) → ℚ := fun i => (![![0, 1, 0], ![4, 0, 0], ![0, 1, 0], ![0, 1, 0], ![4, 0, 0], ![0, 1, 0], ![0, 1, 0], ![4, 0, 0], ![0, 0, 1], ![0, 0, 1]] : Fin 10 → Fin 3 → ℚ) i.2 i.1

/-- The diagonal matching. -/
def diag : Finset (Team (Fin 10)) := {(0, 0, 0), (1, 1, 1), (2, 2, 2), (3, 3, 3), (4, 4, 4), (5, 5, 5), (6, 6, 6), (7, 7, 7), (8, 8, 8), (9, 9, 9)}

/-- The matching `P_q = {N_s, E_s}` (`N_s = (O_s,R_s,L_s)`, `E_s = (L_(s-1),L_(s-1),O_s)`). -/
def Pq : Finset (Team (Fin 10)) := {(1, 3, 2), (0, 0, 1), (4, 6, 5), (2, 2, 4), (7, 9, 8), (5, 5, 7)}

lemma diag_matching : IsMatching diag := by unfold IsMatching diag; decide +kernel
lemma Pq_matching : IsMatching Pq := by unfold IsMatching Pq; decide +kernel

lemma diag_worth : ∑ t ∈ diag, M.worth t = 19 := by decide +kernel
lemma Pq_worth : ∑ t ∈ Pq, M.worth t = 18 := by decide +kernel

lemma phi_covers : M.Covers phi := ⟨by decide +kernel, by decide +kernel⟩
lemma phi_total : ∑ i, phi i = 19 := by decide +kernel

/-- **Lemma `lem:triangle`.** `T = 6q+1 = 19`, the diagonal matching is optimal. -/
theorem T_eq : M.v univ = 19 := (v_univ_eq_of_cover M phi_covers diag_matching phi_total diag_worth).1

theorem phi_mem : phi ∈ M.core := (v_univ_eq_of_cover M phi_covers diag_matching phi_total diag_worth).2

theorem psi_mem : psi ∈ M.core :=
  mem_core_of_cover M T_eq ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel)

theorem pstar_mem : pstar ∈ M.core :=
  mem_core_of_cover M T_eq ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel)

theorem vert_alpha_mem : vert_alpha ∈ M.core :=
  mem_core_of_cover M T_eq ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel)

theorem vert_h_mem : vert_h ∈ M.core :=
  mem_core_of_cover M T_eq ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel)

theorem vert_l0_mem : vert_l0 ∈ M.core :=
  mem_core_of_cover M T_eq ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel)

theorem vert_d1_mem : vert_d1 ∈ M.core :=
  mem_core_of_cover M T_eq ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel)

theorem vert_r1_mem : vert_r1 ∈ M.core :=
  mem_core_of_cover M T_eq ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel)

theorem vert_d2_mem : vert_d2 ∈ M.core :=
  mem_core_of_cover M T_eq ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel)

theorem vert_r2_mem : vert_r2 ∈ M.core :=
  mem_core_of_cover M T_eq ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel)

theorem vert_d3_mem : vert_d3 ∈ M.core :=
  mem_core_of_cover M T_eq ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel)

theorem vert_r3_mem : vert_r3 ∈ M.core :=
  mem_core_of_cover M T_eq ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel)

/-- Every coordinate of `φ` is at least `τ = 1/(3(q+1)) = 1/12`. -/
theorem phi_ge : ∀ i, (1/12 : ℚ) ≤ phi i := by decide +kernel

/-- Every team has worth at most 5. -/
theorem worth_le_five : ∀ t, M.worth t ≤ 5 := by decide +kernel

lemma total_expl (p : Player (Fin 10) → ℚ) : ∑ i, p i = p (0, 0) + p (0, 1) + p (0, 2) + p (0, 3) + p (0, 4) + p (0, 5) + p (0, 6) + p (0, 7) + p (0, 8) + p (0, 9) + p (1, 0) + p (1, 1) + p (1, 2) + p (1, 3) + p (1, 4) + p (1, 5) + p (1, 6) + p (1, 7) + p (1, 8) + p (1, 9) + p (2, 0) + p (2, 1) + p (2, 2) + p (2, 3) + p (2, 4) + p (2, 5) + p (2, 6) + p (2, 7) + p (2, 8) + p (2, 9) := by
  simp [Fintype.sum_prod_type, Fin.sum_univ_succ]; ring

lemma team_le {p : Player (Fin 10) → ℚ} (hp : p ∈ M.core) (t : Team (Fin 10)) {c : ℚ}
    (hc : c ≤ M.worth t) : c ≤ pay p t := le_trans hc (((mem_core_iff M p).mp hp).1.2 t)

lemma nonneg {p : Player (Fin 10) → ℚ} (hp : p ∈ M.core) (i : Player (Fin 10)) : 0 ≤ p i :=
  ((mem_core_iff M p).mp hp).1.1 i

lemma total {p : Player (Fin 10) → ℚ} (hp : p ∈ M.core) : p (0, 0) + p (0, 1) + p (0, 2) + p (0, 3) + p (0, 4) + p (0, 5) + p (0, 6) + p (0, 7) + p (0, 8) + p (0, 9) + p (1, 0) + p (1, 1) + p (1, 2) + p (1, 3) + p (1, 4) + p (1, 5) + p (1, 6) + p (1, 7) + p (1, 8) + p (1, 9) + p (2, 0) + p (2, 1) + p (2, 2) + p (2, 3) + p (2, 4) + p (2, 5) + p (2, 6) + p (2, 7) + p (2, 8) + p (2, 9) = 19 := by
  rw [← total_expl, ((mem_core_iff M p).mp hp).2, T_eq]

lemma ub_0_0 {p : Player (Fin 10) → ℚ} (hp : p ∈ M.core) : p (0, 0) ≤ 1/4 := by
  have htot := total hp
  have t0 : (4 : ℚ) ≤ p (0, 1) + p (1, 1) + p (2, 1) := team_le hp (1, 1, 1) (by decide +kernel)
  have t1 : (5 : ℚ) ≤ p (0, 1) + p (1, 3) + p (2, 2) := team_le hp (1, 3, 2) (by decide +kernel)
  have t2 : (1 : ℚ) ≤ p (0, 2) + p (1, 3) + p (2, 3) := team_le hp (2, 3, 3) (by decide +kernel)
  have t3 : (1 : ℚ) ≤ p (0, 2) + p (1, 5) + p (2, 5) := team_le hp (2, 5, 5) (by decide +kernel)
  have t4 : (1 : ℚ) ≤ p (0, 3) + p (1, 2) + p (2, 2) := team_le hp (3, 2, 2) (by decide +kernel)
  have t5 : (1 : ℚ) ≤ p (0, 3) + p (1, 3) + p (2, 3) := team_le hp (3, 3, 3) (by decide +kernel)
  have t6 : (4 : ℚ) ≤ p (0, 4) + p (1, 4) + p (2, 4) := team_le hp (4, 4, 4) (by decide +kernel)
  have t7 : (5 : ℚ) ≤ p (0, 4) + p (1, 6) + p (2, 5) := team_le hp (4, 6, 5) (by decide +kernel)
  have t8 : (1 : ℚ) ≤ p (0, 5) + p (1, 0) + p (2, 0) := team_le hp (5, 0, 0) (by decide +kernel)
  have t9 : (1 : ℚ) ≤ p (0, 6) + p (1, 2) + p (2, 4) := team_le hp (6, 2, 4) (by decide +kernel)
  have t10 : (1 : ℚ) ≤ p (0, 6) + p (1, 9) + p (2, 9) := team_le hp (6, 9, 9) (by decide +kernel)
  have t11 : (4 : ℚ) ≤ p (0, 7) + p (1, 7) + p (2, 7) := team_le hp (7, 7, 7) (by decide +kernel)
  have t12 : (5 : ℚ) ≤ p (0, 7) + p (1, 9) + p (2, 8) := team_le hp (7, 9, 8) (by decide +kernel)
  have t13 : (1 : ℚ) ≤ p (0, 8) + p (1, 5) + p (2, 7) := team_le hp (8, 5, 7) (by decide +kernel)
  have t14 : (1 : ℚ) ≤ p (0, 8) + p (1, 6) + p (2, 6) := team_le hp (8, 6, 6) (by decide +kernel)
  have t15 : (1 : ℚ) ≤ p (0, 9) + p (1, 3) + p (2, 3) := team_le hp (9, 3, 3) (by decide +kernel)
  have t16 : (1 : ℚ) ≤ p (0, 9) + p (1, 8) + p (2, 8) := team_le hp (9, 8, 8) (by decide +kernel)
  linarith [nonneg hp (1, 1), nonneg hp (1, 4), nonneg hp (1, 7), nonneg hp (1, 8), nonneg hp (2, 1), nonneg hp (2, 3), nonneg hp (2, 6), nonneg hp (2, 9)]

lemma ub_0_1 {p : Player (Fin 10) → ℚ} (hp : p ∈ M.core) : p (0, 1) ≤ 4 := by
  have htot := total hp
  have t0 : (1 : ℚ) ≤ p (0, 0) + p (1, 8) + p (2, 8) := team_le hp (0, 8, 8) (by decide +kernel)
  have t1 : (1 : ℚ) ≤ p (0, 2) + p (1, 5) + p (2, 5) := team_le hp (2, 5, 5) (by decide +kernel)
  have t2 : (1 : ℚ) ≤ p (0, 3) + p (1, 3) + p (2, 3) := team_le hp (3, 3, 3) (by decide +kernel)
  have t3 : (4 : ℚ) ≤ p (0, 4) + p (1, 4) + p (2, 4) := team_le hp (4, 4, 4) (by decide +kernel)
  have t4 : (1 : ℚ) ≤ p (0, 5) + p (1, 2) + p (2, 2) := team_le hp (5, 2, 2) (by decide +kernel)
  have t5 : (1 : ℚ) ≤ p (0, 6) + p (1, 9) + p (2, 9) := team_le hp (6, 9, 9) (by decide +kernel)
  have t6 : (4 : ℚ) ≤ p (0, 7) + p (1, 7) + p (2, 7) := team_le hp (7, 7, 7) (by decide +kernel)
  have t7 : (1 : ℚ) ≤ p (0, 8) + p (1, 0) + p (2, 0) := team_le hp (8, 0, 0) (by decide +kernel)
  have t8 : (1 : ℚ) ≤ p (0, 9) + p (1, 6) + p (2, 6) := team_le hp (9, 6, 6) (by decide +kernel)
  linarith [nonneg hp (1, 1), nonneg hp (2, 1)]

lemma ub_0_2 {p : Player (Fin 10) → ℚ} (hp : p ∈ M.core) : p (0, 2) ≤ 1/4 := by
  have htot := total hp
  have t0 : (1 : ℚ) ≤ p (0, 0) + p (1, 2) + p (2, 2) := team_le hp (0, 2, 2) (by decide +kernel)
  have t1 : (1 : ℚ) ≤ p (0, 0) + p (1, 5) + p (2, 5) := team_le hp (0, 5, 5) (by decide +kernel)
  have t2 : (4 : ℚ) ≤ p (0, 1) + p (1, 1) + p (2, 1) := team_le hp (1, 1, 1) (by decide +kernel)
  have t3 : (5 : ℚ) ≤ p (0, 1) + p (1, 3) + p (2, 2) := team_le hp (1, 3, 2) (by decide +kernel)
  have t4 : (1 : ℚ) ≤ p (0, 3) + p (1, 2) + p (2, 4) := team_le hp (3, 2, 4) (by decide +kernel)
  have t5 : (1 : ℚ) ≤ p (0, 3) + p (1, 3) + p (2, 3) := team_le hp (3, 3, 3) (by decide +kernel)
  have t6 : (4 : ℚ) ≤ p (0, 4) + p (1, 4) + p (2, 4) := team_le hp (4, 4, 4) (by decide +kernel)
  have t7 : (5 : ℚ) ≤ p (0, 4) + p (1, 6) + p (2, 5) := team_le hp (4, 6, 5) (by decide +kernel)
  have t8 : (1 : ℚ) ≤ p (0, 5) + p (1, 0) + p (2, 0) := team_le hp (5, 0, 0) (by decide +kernel)
  have t9 : (1 : ℚ) ≤ p (0, 6) + p (1, 6) + p (2, 6) := team_le hp (6, 6, 6) (by decide +kernel)
  have t10 : (1 : ℚ) ≤ p (0, 6) + p (1, 9) + p (2, 9) := team_le hp (6, 9, 9) (by decide +kernel)
  have t11 : (4 : ℚ) ≤ p (0, 7) + p (1, 7) + p (2, 7) := team_le hp (7, 7, 7) (by decide +kernel)
  have t12 : (5 : ℚ) ≤ p (0, 7) + p (1, 9) + p (2, 8) := team_le hp (7, 9, 8) (by decide +kernel)
  have t13 : (1 : ℚ) ≤ p (0, 8) + p (1, 5) + p (2, 7) := team_le hp (8, 5, 7) (by decide +kernel)
  have t14 : (1 : ℚ) ≤ p (0, 8) + p (1, 8) + p (2, 8) := team_le hp (8, 8, 8) (by decide +kernel)
  have t15 : (1 : ℚ) ≤ p (0, 9) + p (1, 2) + p (2, 2) := team_le hp (9, 2, 2) (by decide +kernel)
  have t16 : (1 : ℚ) ≤ p (0, 9) + p (1, 6) + p (2, 6) := team_le hp (9, 6, 6) (by decide +kernel)
  linarith [nonneg hp (1, 1), nonneg hp (1, 4), nonneg hp (1, 7), nonneg hp (1, 8), nonneg hp (2, 1), nonneg hp (2, 3), nonneg hp (2, 6), nonneg hp (2, 9)]

lemma ub_0_3 {p : Player (Fin 10) → ℚ} (hp : p ∈ M.core) : p (0, 3) ≤ 1/4 := by
  have htot := total hp
  have t0 : (1 : ℚ) ≤ p (0, 0) + p (1, 3) + p (2, 3) := team_le hp (0, 3, 3) (by decide +kernel)
  have t1 : (1 : ℚ) ≤ p (0, 0) + p (1, 5) + p (2, 5) := team_le hp (0, 5, 5) (by decide +kernel)
  have t2 : (4 : ℚ) ≤ p (0, 1) + p (1, 1) + p (2, 1) := team_le hp (1, 1, 1) (by decide +kernel)
  have t3 : (5 : ℚ) ≤ p (0, 1) + p (1, 3) + p (2, 2) := team_le hp (1, 3, 2) (by decide +kernel)
  have t4 : (1 : ℚ) ≤ p (0, 2) + p (1, 2) + p (2, 2) := team_le hp (2, 2, 2) (by decide +kernel)
  have t5 : (1 : ℚ) ≤ p (0, 2) + p (1, 8) + p (2, 8) := team_le hp (2, 8, 8) (by decide +kernel)
  have t6 : (4 : ℚ) ≤ p (0, 4) + p (1, 4) + p (2, 4) := team_le hp (4, 4, 4) (by decide +kernel)
  have t7 : (5 : ℚ) ≤ p (0, 4) + p (1, 6) + p (2, 5) := team_le hp (4, 6, 5) (by decide +kernel)
  have t8 : (1 : ℚ) ≤ p (0, 5) + p (1, 0) + p (2, 0) := team_le hp (5, 0, 0) (by decide +kernel)
  have t9 : (1 : ℚ) ≤ p (0, 6) + p (1, 2) + p (2, 4) := team_le hp (6, 2, 4) (by decide +kernel)
  have t10 : (1 : ℚ) ≤ p (0, 6) + p (1, 9) + p (2, 9) := team_le hp (6, 9, 9) (by decide +kernel)
  have t11 : (4 : ℚ) ≤ p (0, 7) + p (1, 7) + p (2, 7) := team_le hp (7, 7, 7) (by decide +kernel)
  have t12 : (5 : ℚ) ≤ p (0, 7) + p (1, 9) + p (2, 8) := team_le hp (7, 9, 8) (by decide +kernel)
  have t13 : (1 : ℚ) ≤ p (0, 8) + p (1, 5) + p (2, 7) := team_le hp (8, 5, 7) (by decide +kernel)
  have t14 : (1 : ℚ) ≤ p (0, 8) + p (1, 6) + p (2, 6) := team_le hp (8, 6, 6) (by decide +kernel)
  have t15 : (1 : ℚ) ≤ p (0, 9) + p (1, 3) + p (2, 3) := team_le hp (9, 3, 3) (by decide +kernel)
  have t16 : (1 : ℚ) ≤ p (0, 9) + p (1, 8) + p (2, 8) := team_le hp (9, 8, 8) (by decide +kernel)
  linarith [nonneg hp (1, 1), nonneg hp (1, 4), nonneg hp (1, 7), nonneg hp (1, 8), nonneg hp (2, 1), nonneg hp (2, 3), nonneg hp (2, 6), nonneg hp (2, 9)]

lemma ub_0_4 {p : Player (Fin 10) → ℚ} (hp : p ∈ M.core) : p (0, 4) ≤ 4 := by
  have htot := total hp
  have t0 : (1 : ℚ) ≤ p (0, 0) + p (1, 9) + p (2, 9) := team_le hp (0, 9, 9) (by decide +kernel)
  have t1 : (5 : ℚ) ≤ p (0, 1) + p (1, 3) + p (2, 2) := team_le hp (1, 3, 2) (by decide +kernel)
  have t2 : (1 : ℚ) ≤ p (0, 2) + p (1, 5) + p (2, 5) := team_le hp (2, 5, 5) (by decide +kernel)
  have t3 : (1 : ℚ) ≤ p (0, 3) + p (1, 8) + p (2, 8) := team_le hp (3, 8, 8) (by decide +kernel)
  have t4 : (1 : ℚ) ≤ p (0, 5) + p (1, 2) + p (2, 4) := team_le hp (5, 2, 4) (by decide +kernel)
  have t5 : (4 : ℚ) ≤ p (0, 7) + p (1, 7) + p (2, 7) := team_le hp (7, 7, 7) (by decide +kernel)
  have t6 : (1 : ℚ) ≤ p (0, 8) + p (1, 0) + p (2, 0) := team_le hp (8, 0, 0) (by decide +kernel)
  have t7 : (1 : ℚ) ≤ p (0, 9) + p (1, 6) + p (2, 6) := team_le hp (9, 6, 6) (by decide +kernel)
  linarith [nonneg hp (0, 6), nonneg hp (1, 1), nonneg hp (1, 4), nonneg hp (2, 1), nonneg hp (2, 3)]

lemma ub_0_5 {p : Player (Fin 10) → ℚ} (hp : p ∈ M.core) : p (0, 5) ≤ 1/4 := by
  have htot := total hp
  have t0 : (1 : ℚ) ≤ p (0, 0) + p (1, 3) + p (2, 3) := team_le hp (0, 3, 3) (by decide +kernel)
  have t1 : (1 : ℚ) ≤ p (0, 0) + p (1, 9) + p (2, 9) := team_le hp (0, 9, 9) (by decide +kernel)
  have t2 : (4 : ℚ) ≤ p (0, 1) + p (1, 1) + p (2, 1) := team_le hp (1, 1, 1) (by decide +kernel)
  have t3 : (5 : ℚ) ≤ p (0, 1) + p (1, 3) + p (2, 2) := team_le hp (1, 3, 2) (by decide +kernel)
  have t4 : (1 : ℚ) ≤ p (0, 2) + p (1, 2) + p (2, 2) := team_le hp (2, 2, 2) (by decide +kernel)
  have t5 : (1 : ℚ) ≤ p (0, 2) + p (1, 8) + p (2, 8) := team_le hp (2, 8, 8) (by decide +kernel)
  have t6 : (1 : ℚ) ≤ p (0, 3) + p (1, 2) + p (2, 2) := team_le hp (3, 2, 2) (by decide +kernel)
  have t7 : (1 : ℚ) ≤ p (0, 3) + p (1, 3) + p (2, 3) := team_le hp (3, 3, 3) (by decide +kernel)
  have t8 : (4 : ℚ) ≤ p (0, 4) + p (1, 4) + p (2, 4) := team_le hp (4, 4, 4) (by decide +kernel)
  have t9 : (5 : ℚ) ≤ p (0, 4) + p (1, 6) + p (2, 5) := team_le hp (4, 6, 5) (by decide +kernel)
  have t10 : (1 : ℚ) ≤ p (0, 6) + p (1, 0) + p (2, 0) := team_le hp (6, 0, 0) (by decide +kernel)
  have t11 : (4 : ℚ) ≤ p (0, 7) + p (1, 7) + p (2, 7) := team_le hp (7, 7, 7) (by decide +kernel)
  have t12 : (5 : ℚ) ≤ p (0, 7) + p (1, 9) + p (2, 8) := team_le hp (7, 9, 8) (by decide +kernel)
  have t13 : (1 : ℚ) ≤ p (0, 8) + p (1, 5) + p (2, 5) := team_le hp (8, 5, 5) (by decide +kernel)
  have t14 : (1 : ℚ) ≤ p (0, 8) + p (1, 5) + p (2, 7) := team_le hp (8, 5, 7) (by decide +kernel)
  have t15 : (1 : ℚ) ≤ p (0, 9) + p (1, 2) + p (2, 4) := team_le hp (9, 2, 4) (by decide +kernel)
  have t16 : (1 : ℚ) ≤ p (0, 9) + p (1, 6) + p (2, 6) := team_le hp (9, 6, 6) (by decide +kernel)
  linarith [nonneg hp (1, 1), nonneg hp (1, 4), nonneg hp (1, 7), nonneg hp (1, 8), nonneg hp (2, 1), nonneg hp (2, 3), nonneg hp (2, 6), nonneg hp (2, 9)]

lemma ub_0_6 {p : Player (Fin 10) → ℚ} (hp : p ∈ M.core) : p (0, 6) ≤ 1/4 := by
  have htot := total hp
  have t0 : (1 : ℚ) ≤ p (0, 0) + p (1, 3) + p (2, 3) := team_le hp (0, 3, 3) (by decide +kernel)
  have t1 : (1 : ℚ) ≤ p (0, 0) + p (1, 9) + p (2, 9) := team_le hp (0, 9, 9) (by decide +kernel)
  have t2 : (4 : ℚ) ≤ p (0, 1) + p (1, 1) + p (2, 1) := team_le hp (1, 1, 1) (by decide +kernel)
  have t3 : (5 : ℚ) ≤ p (0, 1) + p (1, 3) + p (2, 2) := team_le hp (1, 3, 2) (by decide +kernel)
  have t4 : (1 : ℚ) ≤ p (0, 2) + p (1, 2) + p (2, 2) := team_le hp (2, 2, 2) (by decide +kernel)
  have t5 : (1 : ℚ) ≤ p (0, 2) + p (1, 8) + p (2, 8) := team_le hp (2, 8, 8) (by decide +kernel)
  have t6 : (1 : ℚ) ≤ p (0, 3) + p (1, 2) + p (2, 2) := team_le hp (3, 2, 2) (by decide +kernel)
  have t7 : (1 : ℚ) ≤ p (0, 3) + p (1, 3) + p (2, 3) := team_le hp (3, 3, 3) (by decide +kernel)
  have t8 : (4 : ℚ) ≤ p (0, 4) + p (1, 4) + p (2, 4) := team_le hp (4, 4, 4) (by decide +kernel)
  have t9 : (5 : ℚ) ≤ p (0, 4) + p (1, 6) + p (2, 5) := team_le hp (4, 6, 5) (by decide +kernel)
  have t10 : (1 : ℚ) ≤ p (0, 5) + p (1, 0) + p (2, 0) := team_le hp (5, 0, 0) (by decide +kernel)
  have t11 : (4 : ℚ) ≤ p (0, 7) + p (1, 7) + p (2, 7) := team_le hp (7, 7, 7) (by decide +kernel)
  have t12 : (5 : ℚ) ≤ p (0, 7) + p (1, 9) + p (2, 8) := team_le hp (7, 9, 8) (by decide +kernel)
  have t13 : (1 : ℚ) ≤ p (0, 8) + p (1, 5) + p (2, 5) := team_le hp (8, 5, 5) (by decide +kernel)
  have t14 : (1 : ℚ) ≤ p (0, 8) + p (1, 5) + p (2, 7) := team_le hp (8, 5, 7) (by decide +kernel)
  have t15 : (1 : ℚ) ≤ p (0, 9) + p (1, 2) + p (2, 4) := team_le hp (9, 2, 4) (by decide +kernel)
  have t16 : (1 : ℚ) ≤ p (0, 9) + p (1, 6) + p (2, 6) := team_le hp (9, 6, 6) (by decide +kernel)
  linarith [nonneg hp (1, 1), nonneg hp (1, 4), nonneg hp (1, 7), nonneg hp (1, 8), nonneg hp (2, 1), nonneg hp (2, 3), nonneg hp (2, 6), nonneg hp (2, 9)]

lemma ub_0_7 {p : Player (Fin 10) → ℚ} (hp : p ∈ M.core) : p (0, 7) ≤ 4 := by
  have htot := total hp
  have t0 : (1 : ℚ) ≤ p (0, 0) + p (1, 8) + p (2, 8) := team_le hp (0, 8, 8) (by decide +kernel)
  have t1 : (5 : ℚ) ≤ p (0, 1) + p (1, 3) + p (2, 2) := team_le hp (1, 3, 2) (by decide +kernel)
  have t2 : (1 : ℚ) ≤ p (0, 2) + p (1, 5) + p (2, 7) := team_le hp (2, 5, 7) (by decide +kernel)
  have t3 : (1 : ℚ) ≤ p (0, 3) + p (1, 9) + p (2, 9) := team_le hp (3, 9, 9) (by decide +kernel)
  have t4 : (5 : ℚ) ≤ p (0, 4) + p (1, 6) + p (2, 5) := team_le hp (4, 6, 5) (by decide +kernel)
  have t5 : (1 : ℚ) ≤ p (0, 5) + p (1, 2) + p (2, 4) := team_le hp (5, 2, 4) (by decide +kernel)
  have t6 : (1 : ℚ) ≤ p (0, 8) + p (1, 0) + p (2, 0) := team_le hp (8, 0, 0) (by decide +kernel)
  linarith [nonneg hp (0, 6), nonneg hp (0, 9), nonneg hp (1, 1), nonneg hp (1, 4), nonneg hp (1, 7), nonneg hp (2, 1), nonneg hp (2, 3), nonneg hp (2, 6)]

lemma ub_0_8 {p : Player (Fin 10) → ℚ} (hp : p ∈ M.core) : p (0, 8) ≤ 1/4 := by
  have htot := total hp
  have t0 : (1 : ℚ) ≤ p (0, 0) + p (1, 2) + p (2, 2) := team_le hp (0, 2, 2) (by decide +kernel)
  have t1 : (1 : ℚ) ≤ p (0, 0) + p (1, 3) + p (2, 3) := team_le hp (0, 3, 3) (by decide +kernel)
  have t2 : (4 : ℚ) ≤ p (0, 1) + p (1, 1) + p (2, 1) := team_le hp (1, 1, 1) (by decide +kernel)
  have t3 : (5 : ℚ) ≤ p (0, 1) + p (1, 3) + p (2, 2) := team_le hp (1, 3, 2) (by decide +kernel)
  have t4 : (1 : ℚ) ≤ p (0, 2) + p (1, 2) + p (2, 4) := team_le hp (2, 2, 4) (by decide +kernel)
  have t5 : (1 : ℚ) ≤ p (0, 2) + p (1, 8) + p (2, 8) := team_le hp (2, 8, 8) (by decide +kernel)
  have t6 : (1 : ℚ) ≤ p (0, 3) + p (1, 3) + p (2, 3) := team_le hp (3, 3, 3) (by decide +kernel)
  have t7 : (1 : ℚ) ≤ p (0, 3) + p (1, 5) + p (2, 5) := team_le hp (3, 5, 5) (by decide +kernel)
  have t8 : (4 : ℚ) ≤ p (0, 4) + p (1, 4) + p (2, 4) := team_le hp (4, 4, 4) (by decide +kernel)
  have t9 : (5 : ℚ) ≤ p (0, 4) + p (1, 6) + p (2, 5) := team_le hp (4, 6, 5) (by decide +kernel)
  have t10 : (1 : ℚ) ≤ p (0, 5) + p (1, 0) + p (2, 0) := team_le hp (5, 0, 0) (by decide +kernel)
  have t11 : (1 : ℚ) ≤ p (0, 6) + p (1, 5) + p (2, 7) := team_le hp (6, 5, 7) (by decide +kernel)
  have t12 : (1 : ℚ) ≤ p (0, 6) + p (1, 9) + p (2, 9) := team_le hp (6, 9, 9) (by decide +kernel)
  have t13 : (4 : ℚ) ≤ p (0, 7) + p (1, 7) + p (2, 7) := team_le hp (7, 7, 7) (by decide +kernel)
  have t14 : (5 : ℚ) ≤ p (0, 7) + p (1, 9) + p (2, 8) := team_le hp (7, 9, 8) (by decide +kernel)
  have t15 : (1 : ℚ) ≤ p (0, 9) + p (1, 2) + p (2, 2) := team_le hp (9, 2, 2) (by decide +kernel)
  have t16 : (1 : ℚ) ≤ p (0, 9) + p (1, 6) + p (2, 6) := team_le hp (9, 6, 6) (by decide +kernel)
  linarith [nonneg hp (1, 1), nonneg hp (1, 4), nonneg hp (1, 7), nonneg hp (1, 8), nonneg hp (2, 1), nonneg hp (2, 3), nonneg hp (2, 6), nonneg hp (2, 9)]

lemma ub_0_9 {p : Player (Fin 10) → ℚ} (hp : p ∈ M.core) : p (0, 9) ≤ 1/4 := by
  have htot := total hp
  have t0 : (1 : ℚ) ≤ p (0, 0) + p (1, 2) + p (2, 2) := team_le hp (0, 2, 2) (by decide +kernel)
  have t1 : (1 : ℚ) ≤ p (0, 0) + p (1, 5) + p (2, 5) := team_le hp (0, 5, 5) (by decide +kernel)
  have t2 : (4 : ℚ) ≤ p (0, 1) + p (1, 1) + p (2, 1) := team_le hp (1, 1, 1) (by decide +kernel)
  have t3 : (5 : ℚ) ≤ p (0, 1) + p (1, 3) + p (2, 2) := team_le hp (1, 3, 2) (by decide +kernel)
  have t4 : (1 : ℚ) ≤ p (0, 2) + p (1, 2) + p (2, 2) := team_le hp (2, 2, 2) (by decide +kernel)
  have t5 : (1 : ℚ) ≤ p (0, 2) + p (1, 8) + p (2, 8) := team_le hp (2, 8, 8) (by decide +kernel)
  have t6 : (1 : ℚ) ≤ p (0, 3) + p (1, 2) + p (2, 2) := team_le hp (3, 2, 2) (by decide +kernel)
  have t7 : (1 : ℚ) ≤ p (0, 3) + p (1, 3) + p (2, 3) := team_le hp (3, 3, 3) (by decide +kernel)
  have t8 : (4 : ℚ) ≤ p (0, 4) + p (1, 4) + p (2, 4) := team_le hp (4, 4, 4) (by decide +kernel)
  have t9 : (5 : ℚ) ≤ p (0, 4) + p (1, 6) + p (2, 5) := team_le hp (4, 6, 5) (by decide +kernel)
  have t10 : (1 : ℚ) ≤ p (0, 5) + p (1, 0) + p (2, 0) := team_le hp (5, 0, 0) (by decide +kernel)
  have t11 : (1 : ℚ) ≤ p (0, 6) + p (1, 2) + p (2, 4) := team_le hp (6, 2, 4) (by decide +kernel)
  have t12 : (1 : ℚ) ≤ p (0, 6) + p (1, 9) + p (2, 9) := team_le hp (6, 9, 9) (by decide +kernel)
  have t13 : (4 : ℚ) ≤ p (0, 7) + p (1, 7) + p (2, 7) := team_le hp (7, 7, 7) (by decide +kernel)
  have t14 : (5 : ℚ) ≤ p (0, 7) + p (1, 9) + p (2, 8) := team_le hp (7, 9, 8) (by decide +kernel)
  have t15 : (1 : ℚ) ≤ p (0, 8) + p (1, 5) + p (2, 7) := team_le hp (8, 5, 7) (by decide +kernel)
  have t16 : (1 : ℚ) ≤ p (0, 8) + p (1, 6) + p (2, 6) := team_le hp (8, 6, 6) (by decide +kernel)
  linarith [nonneg hp (1, 1), nonneg hp (1, 4), nonneg hp (1, 7), nonneg hp (1, 8), nonneg hp (2, 1), nonneg hp (2, 3), nonneg hp (2, 6), nonneg hp (2, 9)]

lemma ub_1_0 {p : Player (Fin 10) → ℚ} (hp : p ∈ M.core) : p (1, 0) ≤ 1 := by
  have htot := total hp
  have t0 : (1 : ℚ) ≤ p (0, 0) + p (1, 3) + p (2, 3) := team_le hp (0, 3, 3) (by decide +kernel)
  have t1 : (4 : ℚ) ≤ p (0, 1) + p (1, 1) + p (2, 1) := team_le hp (1, 1, 1) (by decide +kernel)
  have t2 : (1 : ℚ) ≤ p (0, 2) + p (1, 8) + p (2, 8) := team_le hp (2, 8, 8) (by decide +kernel)
  have t3 : (1 : ℚ) ≤ p (0, 3) + p (1, 6) + p (2, 6) := team_le hp (3, 6, 6) (by decide +kernel)
  have t4 : (4 : ℚ) ≤ p (0, 4) + p (1, 4) + p (2, 4) := team_le hp (4, 4, 4) (by decide +kernel)
  have t5 : (1 : ℚ) ≤ p (0, 5) + p (1, 2) + p (2, 2) := team_le hp (5, 2, 2) (by decide +kernel)
  have t6 : (1 : ℚ) ≤ p (0, 6) + p (1, 9) + p (2, 9) := team_le hp (6, 9, 9) (by decide +kernel)
  have t7 : (4 : ℚ) ≤ p (0, 7) + p (1, 7) + p (2, 7) := team_le hp (7, 7, 7) (by decide +kernel)
  have t8 : (1 : ℚ) ≤ p (0, 8) + p (1, 5) + p (2, 5) := team_le hp (8, 5, 5) (by decide +kernel)
  linarith [nonneg hp (0, 9), nonneg hp (2, 0)]

lemma ub_1_1 {p : Player (Fin 10) → ℚ} (hp : p ∈ M.core) : p (1, 1) ≤ 1 := by
  have htot := total hp
  have t0 : (5 : ℚ) ≤ p (0, 1) + p (1, 3) + p (2, 2) := team_le hp (1, 3, 2) (by decide +kernel)
  have t1 : (5 : ℚ) ≤ p (0, 4) + p (1, 6) + p (2, 5) := team_le hp (4, 6, 5) (by decide +kernel)
  have t2 : (1 : ℚ) ≤ p (0, 5) + p (1, 0) + p (2, 0) := team_le hp (5, 0, 0) (by decide +kernel)
  have t3 : (1 : ℚ) ≤ p (0, 6) + p (1, 2) + p (2, 4) := team_le hp (6, 2, 4) (by decide +kernel)
  have t4 : (5 : ℚ) ≤ p (0, 7) + p (1, 9) + p (2, 8) := team_le hp (7, 9, 8) (by decide +kernel)
  have t5 : (1 : ℚ) ≤ p (0, 8) + p (1, 5) + p (2, 7) := team_le hp (8, 5, 7) (by decide +kernel)
  linarith [nonneg hp (0, 0), nonneg hp (0, 2), nonneg hp (0, 3), nonneg hp (0, 9), nonneg hp (1, 4), nonneg hp (1, 7), nonneg hp (1, 8), nonneg hp (2, 1), nonneg hp (2, 3), nonneg hp (2, 6), nonneg hp (2, 9)]

lemma ub_1_2 {p : Player (Fin 10) → ℚ} (hp : p ∈ M.core) : p (1, 2) ≤ 1 := by
  have htot := total hp
  have t0 : (1 : ℚ) ≤ p (0, 0) + p (1, 6) + p (2, 6) := team_le hp (0, 6, 6) (by decide +kernel)
  have t1 : (5 : ℚ) ≤ p (0, 1) + p (1, 3) + p (2, 2) := team_le hp (1, 3, 2) (by decide +kernel)
  have t2 : (1 : ℚ) ≤ p (0, 2) + p (1, 8) + p (2, 8) := team_le hp (2, 8, 8) (by decide +kernel)
  have t3 : (4 : ℚ) ≤ p (0, 4) + p (1, 4) + p (2, 4) := team_le hp (4, 4, 4) (by decide +kernel)
  have t4 : (1 : ℚ) ≤ p (0, 5) + p (1, 0) + p (2, 0) := team_le hp (5, 0, 0) (by decide +kernel)
  have t5 : (1 : ℚ) ≤ p (0, 6) + p (1, 9) + p (2, 9) := team_le hp (6, 9, 9) (by decide +kernel)
  have t6 : (4 : ℚ) ≤ p (0, 7) + p (1, 7) + p (2, 7) := team_le hp (7, 7, 7) (by decide +kernel)
  have t7 : (1 : ℚ) ≤ p (0, 8) + p (1, 5) + p (2, 5) := team_le hp (8, 5, 5) (by decide +kernel)
  linarith [nonneg hp (0, 3), nonneg hp (0, 9), nonneg hp (1, 1), nonneg hp (2, 1), nonneg hp (2, 3)]

lemma ub_1_3 {p : Player (Fin 10) → ℚ} (hp : p ∈ M.core) : p (1, 3) ≤ 1 := by
  have htot := total hp
  have t0 : (1 : ℚ) ≤ p (0, 0) + p (1, 5) + p (2, 5) := team_le hp (0, 5, 5) (by decide +kernel)
  have t1 : (4 : ℚ) ≤ p (0, 1) + p (1, 1) + p (2, 1) := team_le hp (1, 1, 1) (by decide +kernel)
  have t2 : (1 : ℚ) ≤ p (0, 2) + p (1, 8) + p (2, 8) := team_le hp (2, 8, 8) (by decide +kernel)
  have t3 : (4 : ℚ) ≤ p (0, 4) + p (1, 4) + p (2, 4) := team_le hp (4, 4, 4) (by decide +kernel)
  have t4 : (1 : ℚ) ≤ p (0, 5) + p (1, 2) + p (2, 2) := team_le hp (5, 2, 2) (by decide +kernel)
  have t5 : (1 : ℚ) ≤ p (0, 6) + p (1, 6) + p (2, 6) := team_le hp (6, 6, 6) (by decide +kernel)
  have t6 : (4 : ℚ) ≤ p (0, 7) + p (1, 7) + p (2, 7) := team_le hp (7, 7, 7) (by decide +kernel)
  have t7 : (1 : ℚ) ≤ p (0, 8) + p (1, 0) + p (2, 0) := team_le hp (8, 0, 0) (by decide +kernel)
  have t8 : (1 : ℚ) ≤ p (0, 9) + p (1, 9) + p (2, 9) := team_le hp (9, 9, 9) (by decide +kernel)
  linarith [nonneg hp (0, 3), nonneg hp (2, 3)]

lemma ub_1_4 {p : Player (Fin 10) → ℚ} (hp : p ∈ M.core) : p (1, 4) ≤ 1 := by
  have htot := total hp
  have t0 : (5 : ℚ) ≤ p (0, 1) + p (1, 3) + p (2, 2) := team_le hp (1, 3, 2) (by decide +kernel)
  have t1 : (5 : ℚ) ≤ p (0, 4) + p (1, 6) + p (2, 5) := team_le hp (4, 6, 5) (by decide +kernel)
  have t2 : (1 : ℚ) ≤ p (0, 5) + p (1, 0) + p (2, 0) := team_le hp (5, 0, 0) (by decide +kernel)
  have t3 : (1 : ℚ) ≤ p (0, 6) + p (1, 2) + p (2, 4) := team_le hp (6, 2, 4) (by decide +kernel)
  have t4 : (5 : ℚ) ≤ p (0, 7) + p (1, 9) + p (2, 8) := team_le hp (7, 9, 8) (by decide +kernel)
  have t5 : (1 : ℚ) ≤ p (0, 8) + p (1, 5) + p (2, 7) := team_le hp (8, 5, 7) (by decide +kernel)
  linarith [nonneg hp (0, 0), nonneg hp (0, 2), nonneg hp (0, 3), nonneg hp (0, 9), nonneg hp (1, 1), nonneg hp (1, 7), nonneg hp (1, 8), nonneg hp (2, 1), nonneg hp (2, 3), nonneg hp (2, 6), nonneg hp (2, 9)]

lemma ub_1_5 {p : Player (Fin 10) → ℚ} (hp : p ∈ M.core) : p (1, 5) ≤ 1 := by
  have htot := total hp
  have t0 : (5 : ℚ) ≤ p (0, 1) + p (1, 3) + p (2, 2) := team_le hp (1, 3, 2) (by decide +kernel)
  have t1 : (1 : ℚ) ≤ p (0, 2) + p (1, 8) + p (2, 8) := team_le hp (2, 8, 8) (by decide +kernel)
  have t2 : (5 : ℚ) ≤ p (0, 4) + p (1, 6) + p (2, 5) := team_le hp (4, 6, 5) (by decide +kernel)
  have t3 : (1 : ℚ) ≤ p (0, 5) + p (1, 0) + p (2, 0) := team_le hp (5, 0, 0) (by decide +kernel)
  have t4 : (1 : ℚ) ≤ p (0, 6) + p (1, 2) + p (2, 4) := team_le hp (6, 2, 4) (by decide +kernel)
  have t5 : (4 : ℚ) ≤ p (0, 7) + p (1, 7) + p (2, 7) := team_le hp (7, 7, 7) (by decide +kernel)
  have t6 : (1 : ℚ) ≤ p (0, 8) + p (1, 9) + p (2, 9) := team_le hp (8, 9, 9) (by decide +kernel)
  linarith [nonneg hp (0, 0), nonneg hp (0, 3), nonneg hp (0, 9), nonneg hp (1, 1), nonneg hp (1, 4), nonneg hp (2, 1), nonneg hp (2, 3), nonneg hp (2, 6)]

lemma ub_1_6 {p : Player (Fin 10) → ℚ} (hp : p ∈ M.core) : p (1, 6) ≤ 1 := by
  have htot := total hp
  have t0 : (1 : ℚ) ≤ p (0, 0) + p (1, 9) + p (2, 9) := team_le hp (0, 9, 9) (by decide +kernel)
  have t1 : (4 : ℚ) ≤ p (0, 1) + p (1, 1) + p (2, 1) := team_le hp (1, 1, 1) (by decide +kernel)
  have t2 : (1 : ℚ) ≤ p (0, 2) + p (1, 2) + p (2, 2) := team_le hp (2, 2, 2) (by decide +kernel)
  have t3 : (1 : ℚ) ≤ p (0, 3) + p (1, 3) + p (2, 3) := team_le hp (3, 3, 3) (by decide +kernel)
  have t4 : (4 : ℚ) ≤ p (0, 4) + p (1, 4) + p (2, 4) := team_le hp (4, 4, 4) (by decide +kernel)
  have t5 : (1 : ℚ) ≤ p (0, 5) + p (1, 0) + p (2, 0) := team_le hp (5, 0, 0) (by decide +kernel)
  have t6 : (4 : ℚ) ≤ p (0, 7) + p (1, 7) + p (2, 7) := team_le hp (7, 7, 7) (by decide +kernel)
  have t7 : (1 : ℚ) ≤ p (0, 8) + p (1, 5) + p (2, 5) := team_le hp (8, 5, 5) (by decide +kernel)
  have t8 : (1 : ℚ) ≤ p (0, 9) + p (1, 8) + p (2, 8) := team_le hp (9, 8, 8) (by decide +kernel)
  linarith [nonneg hp (0, 6), nonneg hp (2, 6)]

lemma ub_1_7 {p : Player (Fin 10) → ℚ} (hp : p ∈ M.core) : p (1, 7) ≤ 1 := by
  have htot := total hp
  have t0 : (5 : ℚ) ≤ p (0, 1) + p (1, 3) + p (2, 2) := team_le hp (1, 3, 2) (by decide +kernel)
  have t1 : (1 : ℚ) ≤ p (0, 3) + p (1, 2) + p (2, 4) := team_le hp (3, 2, 4) (by decide +kernel)
  have t2 : (5 : ℚ) ≤ p (0, 4) + p (1, 6) + p (2, 5) := team_le hp (4, 6, 5) (by decide +kernel)
  have t3 : (1 : ℚ) ≤ p (0, 5) + p (1, 0) + p (2, 0) := team_le hp (5, 0, 0) (by decide +kernel)
  have t4 : (5 : ℚ) ≤ p (0, 7) + p (1, 9) + p (2, 8) := team_le hp (7, 9, 8) (by decide +kernel)
  have t5 : (1 : ℚ) ≤ p (0, 8) + p (1, 5) + p (2, 7) := team_le hp (8, 5, 7) (by decide +kernel)
  linarith [nonneg hp (0, 0), nonneg hp (0, 2), nonneg hp (0, 6), nonneg hp (0, 9), nonneg hp (1, 1), nonneg hp (1, 4), nonneg hp (1, 8), nonneg hp (2, 1), nonneg hp (2, 3), nonneg hp (2, 6), nonneg hp (2, 9)]

lemma ub_1_8 {p : Player (Fin 10) → ℚ} (hp : p ∈ M.core) : p (1, 8) ≤ 1 := by
  have htot := total hp
  have t0 : (5 : ℚ) ≤ p (0, 1) + p (1, 3) + p (2, 2) := team_le hp (1, 3, 2) (by decide +kernel)
  have t1 : (1 : ℚ) ≤ p (0, 3) + p (1, 2) + p (2, 4) := team_le hp (3, 2, 4) (by decide +kernel)
  have t2 : (5 : ℚ) ≤ p (0, 4) + p (1, 6) + p (2, 5) := team_le hp (4, 6, 5) (by decide +kernel)
  have t3 : (1 : ℚ) ≤ p (0, 5) + p (1, 0) + p (2, 0) := team_le hp (5, 0, 0) (by decide +kernel)
  have t4 : (5 : ℚ) ≤ p (0, 7) + p (1, 9) + p (2, 8) := team_le hp (7, 9, 8) (by decide +kernel)
  have t5 : (1 : ℚ) ≤ p (0, 8) + p (1, 5) + p (2, 7) := team_le hp (8, 5, 7) (by decide +kernel)
  linarith [nonneg hp (0, 0), nonneg hp (0, 2), nonneg hp (0, 6), nonneg hp (0, 9), nonneg hp (1, 1), nonneg hp (1, 4), nonneg hp (1, 7), nonneg hp (2, 1), nonneg hp (2, 3), nonneg hp (2, 6), nonneg hp (2, 9)]

lemma ub_1_9 {p : Player (Fin 10) → ℚ} (hp : p ∈ M.core) : p (1, 9) ≤ 1 := by
  have htot := total hp
  have t0 : (1 : ℚ) ≤ p (0, 0) + p (1, 5) + p (2, 5) := team_le hp (0, 5, 5) (by decide +kernel)
  have t1 : (4 : ℚ) ≤ p (0, 1) + p (1, 1) + p (2, 1) := team_le hp (1, 1, 1) (by decide +kernel)
  have t2 : (1 : ℚ) ≤ p (0, 2) + p (1, 8) + p (2, 8) := team_le hp (2, 8, 8) (by decide +kernel)
  have t3 : (1 : ℚ) ≤ p (0, 3) + p (1, 3) + p (2, 3) := team_le hp (3, 3, 3) (by decide +kernel)
  have t4 : (4 : ℚ) ≤ p (0, 4) + p (1, 4) + p (2, 4) := team_le hp (4, 4, 4) (by decide +kernel)
  have t5 : (1 : ℚ) ≤ p (0, 5) + p (1, 2) + p (2, 2) := team_le hp (5, 2, 2) (by decide +kernel)
  have t6 : (4 : ℚ) ≤ p (0, 7) + p (1, 7) + p (2, 7) := team_le hp (7, 7, 7) (by decide +kernel)
  have t7 : (1 : ℚ) ≤ p (0, 8) + p (1, 0) + p (2, 0) := team_le hp (8, 0, 0) (by decide +kernel)
  have t8 : (1 : ℚ) ≤ p (0, 9) + p (1, 6) + p (2, 6) := team_le hp (9, 6, 6) (by decide +kernel)
  linarith [nonneg hp (0, 6), nonneg hp (2, 9)]

lemma ub_2_0 {p : Player (Fin 10) → ℚ} (hp : p ∈ M.core) : p (2, 0) ≤ 1 := by
  have htot := total hp
  have t0 : (5 : ℚ) ≤ p (0, 1) + p (1, 3) + p (2, 2) := team_le hp (1, 3, 2) (by decide +kernel)
  have t1 : (5 : ℚ) ≤ p (0, 4) + p (1, 6) + p (2, 5) := team_le hp (4, 6, 5) (by decide +kernel)
  have t2 : (1 : ℚ) ≤ p (0, 5) + p (1, 0) + p (2, 1) := team_le hp (5, 0, 1) (by decide +kernel)
  have t3 : (1 : ℚ) ≤ p (0, 6) + p (1, 2) + p (2, 4) := team_le hp (6, 2, 4) (by decide +kernel)
  have t4 : (5 : ℚ) ≤ p (0, 7) + p (1, 9) + p (2, 8) := team_le hp (7, 9, 8) (by decide +kernel)
  have t5 : (1 : ℚ) ≤ p (0, 8) + p (1, 5) + p (2, 7) := team_le hp (8, 5, 7) (by decide +kernel)
  linarith [nonneg hp (0, 0), nonneg hp (0, 2), nonneg hp (0, 3), nonneg hp (0, 9), nonneg hp (1, 1), nonneg hp (1, 4), nonneg hp (1, 7), nonneg hp (1, 8), nonneg hp (2, 3), nonneg hp (2, 6), nonneg hp (2, 9)]

lemma ub_2_1 {p : Player (Fin 10) → ℚ} (hp : p ∈ M.core) : p (2, 1) ≤ 1 := by
  have htot := total hp
  have t0 : (5 : ℚ) ≤ p (0, 1) + p (1, 3) + p (2, 2) := team_le hp (1, 3, 2) (by decide +kernel)
  have t1 : (5 : ℚ) ≤ p (0, 4) + p (1, 6) + p (2, 5) := team_le hp (4, 6, 5) (by decide +kernel)
  have t2 : (1 : ℚ) ≤ p (0, 5) + p (1, 0) + p (2, 0) := team_le hp (5, 0, 0) (by decide +kernel)
  have t3 : (1 : ℚ) ≤ p (0, 6) + p (1, 2) + p (2, 4) := team_le hp (6, 2, 4) (by decide +kernel)
  have t4 : (5 : ℚ) ≤ p (0, 7) + p (1, 9) + p (2, 8) := team_le hp (7, 9, 8) (by decide +kernel)
  have t5 : (1 : ℚ) ≤ p (0, 8) + p (1, 5) + p (2, 7) := team_le hp (8, 5, 7) (by decide +kernel)
  linarith [nonneg hp (0, 0), nonneg hp (0, 2), nonneg hp (0, 3), nonneg hp (0, 9), nonneg hp (1, 1), nonneg hp (1, 4), nonneg hp (1, 7), nonneg hp (1, 8), nonneg hp (2, 3), nonneg hp (2, 6), nonneg hp (2, 9)]

lemma ub_2_2 {p : Player (Fin 10) → ℚ} (hp : p ∈ M.core) : p (2, 2) ≤ 1 := by
  have htot := total hp
  have t0 : (4 : ℚ) ≤ p (0, 1) + p (1, 1) + p (2, 1) := team_le hp (1, 1, 1) (by decide +kernel)
  have t1 : (1 : ℚ) ≤ p (0, 2) + p (1, 3) + p (2, 3) := team_le hp (2, 3, 3) (by decide +kernel)
  have t2 : (5 : ℚ) ≤ p (0, 4) + p (1, 6) + p (2, 5) := team_le hp (4, 6, 5) (by decide +kernel)
  have t3 : (1 : ℚ) ≤ p (0, 5) + p (1, 2) + p (2, 4) := team_le hp (5, 2, 4) (by decide +kernel)
  have t4 : (1 : ℚ) ≤ p (0, 6) + p (1, 5) + p (2, 7) := team_le hp (6, 5, 7) (by decide +kernel)
  have t5 : (5 : ℚ) ≤ p (0, 7) + p (1, 9) + p (2, 8) := team_le hp (7, 9, 8) (by decide +kernel)
  have t6 : (1 : ℚ) ≤ p (0, 8) + p (1, 0) + p (2, 0) := team_le hp (8, 0, 0) (by decide +kernel)
  linarith [nonneg hp (0, 0), nonneg hp (0, 3), nonneg hp (0, 9), nonneg hp (1, 4), nonneg hp (1, 7), nonneg hp (1, 8), nonneg hp (2, 6), nonneg hp (2, 9)]

lemma ub_2_3 {p : Player (Fin 10) → ℚ} (hp : p ∈ M.core) : p (2, 3) ≤ 1 := by
  have htot := total hp
  have t0 : (5 : ℚ) ≤ p (0, 1) + p (1, 3) + p (2, 2) := team_le hp (1, 3, 2) (by decide +kernel)
  have t1 : (5 : ℚ) ≤ p (0, 4) + p (1, 6) + p (2, 5) := team_le hp (4, 6, 5) (by decide +kernel)
  have t2 : (1 : ℚ) ≤ p (0, 5) + p (1, 0) + p (2, 0) := team_le hp (5, 0, 0) (by decide +kernel)
  have t3 : (1 : ℚ) ≤ p (0, 6) + p (1, 2) + p (2, 4) := team_le hp (6, 2, 4) (by decide +kernel)
  have t4 : (5 : ℚ) ≤ p (0, 7) + p (1, 9) + p (2, 8) := team_le hp (7, 9, 8) (by decide +kernel)
  have t5 : (1 : ℚ) ≤ p (0, 8) + p (1, 5) + p (2, 7) := team_le hp (8, 5, 7) (by decide +kernel)
  linarith [nonneg hp (0, 0), nonneg hp (0, 2), nonneg hp (0, 3), nonneg hp (0, 9), nonneg hp (1, 1), nonneg hp (1, 4), nonneg hp (1, 7), nonneg hp (1, 8), nonneg hp (2, 1), nonneg hp (2, 6), nonneg hp (2, 9)]

lemma ub_2_4 {p : Player (Fin 10) → ℚ} (hp : p ∈ M.core) : p (2, 4) ≤ 1 := by
  have htot := total hp
  have t0 : (4 : ℚ) ≤ p (0, 1) + p (1, 1) + p (2, 1) := team_le hp (1, 1, 1) (by decide +kernel)
  have t1 : (1 : ℚ) ≤ p (0, 2) + p (1, 2) + p (2, 2) := team_le hp (2, 2, 2) (by decide +kernel)
  have t2 : (5 : ℚ) ≤ p (0, 4) + p (1, 6) + p (2, 5) := team_le hp (4, 6, 5) (by decide +kernel)
  have t3 : (1 : ℚ) ≤ p (0, 5) + p (1, 0) + p (2, 0) := team_le hp (5, 0, 0) (by decide +kernel)
  have t4 : (1 : ℚ) ≤ p (0, 6) + p (1, 3) + p (2, 3) := team_le hp (6, 3, 3) (by decide +kernel)
  have t5 : (5 : ℚ) ≤ p (0, 7) + p (1, 9) + p (2, 8) := team_le hp (7, 9, 8) (by decide +kernel)
  have t6 : (1 : ℚ) ≤ p (0, 8) + p (1, 5) + p (2, 7) := team_le hp (8, 5, 7) (by decide +kernel)
  linarith [nonneg hp (0, 0), nonneg hp (0, 3), nonneg hp (0, 9), nonneg hp (1, 4), nonneg hp (1, 7), nonneg hp (1, 8), nonneg hp (2, 6), nonneg hp (2, 9)]

lemma ub_2_5 {p : Player (Fin 10) → ℚ} (hp : p ∈ M.core) : p (2, 5) ≤ 1 := by
  have htot := total hp
  have t0 : (1 : ℚ) ≤ p (0, 0) + p (1, 3) + p (2, 3) := team_le hp (0, 3, 3) (by decide +kernel)
  have t1 : (4 : ℚ) ≤ p (0, 1) + p (1, 1) + p (2, 1) := team_le hp (1, 1, 1) (by decide +kernel)
  have t2 : (1 : ℚ) ≤ p (0, 2) + p (1, 2) + p (2, 2) := team_le hp (2, 2, 2) (by decide +kernel)
  have t3 : (4 : ℚ) ≤ p (0, 4) + p (1, 4) + p (2, 4) := team_le hp (4, 4, 4) (by decide +kernel)
  have t4 : (1 : ℚ) ≤ p (0, 5) + p (1, 0) + p (2, 0) := team_le hp (5, 0, 0) (by decide +kernel)
  have t5 : (1 : ℚ) ≤ p (0, 6) + p (1, 6) + p (2, 6) := team_le hp (6, 6, 6) (by decide +kernel)
  have t6 : (5 : ℚ) ≤ p (0, 7) + p (1, 9) + p (2, 8) := team_le hp (7, 9, 8) (by decide +kernel)
  have t7 : (1 : ℚ) ≤ p (0, 8) + p (1, 5) + p (2, 7) := team_le hp (8, 5, 7) (by decide +kernel)
  linarith [nonneg hp (0, 3), nonneg hp (0, 9), nonneg hp (1, 7), nonneg hp (1, 8), nonneg hp (2, 9)]

lemma ub_2_6 {p : Player (Fin 10) → ℚ} (hp : p ∈ M.core) : p (2, 6) ≤ 1 := by
  have htot := total hp
  have t0 : (5 : ℚ) ≤ p (0, 1) + p (1, 3) + p (2, 2) := team_le hp (1, 3, 2) (by decide +kernel)
  have t1 : (5 : ℚ) ≤ p (0, 4) + p (1, 6) + p (2, 5) := team_le hp (4, 6, 5) (by decide +kernel)
  have t2 : (1 : ℚ) ≤ p (0, 5) + p (1, 0) + p (2, 0) := team_le hp (5, 0, 0) (by decide +kernel)
  have t3 : (1 : ℚ) ≤ p (0, 6) + p (1, 2) + p (2, 4) := team_le hp (6, 2, 4) (by decide +kernel)
  have t4 : (5 : ℚ) ≤ p (0, 7) + p (1, 9) + p (2, 8) := team_le hp (7, 9, 8) (by decide +kernel)
  have t5 : (1 : ℚ) ≤ p (0, 8) + p (1, 5) + p (2, 7) := team_le hp (8, 5, 7) (by decide +kernel)
  linarith [nonneg hp (0, 0), nonneg hp (0, 2), nonneg hp (0, 3), nonneg hp (0, 9), nonneg hp (1, 1), nonneg hp (1, 4), nonneg hp (1, 7), nonneg hp (1, 8), nonneg hp (2, 1), nonneg hp (2, 3), nonneg hp (2, 9)]

lemma ub_2_7 {p : Player (Fin 10) → ℚ} (hp : p ∈ M.core) : p (2, 7) ≤ 1 := by
  have htot := total hp
  have t0 : (1 : ℚ) ≤ p (0, 0) + p (1, 3) + p (2, 3) := team_le hp (0, 3, 3) (by decide +kernel)
  have t1 : (4 : ℚ) ≤ p (0, 1) + p (1, 1) + p (2, 1) := team_le hp (1, 1, 1) (by decide +kernel)
  have t2 : (1 : ℚ) ≤ p (0, 3) + p (1, 2) + p (2, 2) := team_le hp (3, 2, 2) (by decide +kernel)
  have t3 : (4 : ℚ) ≤ p (0, 4) + p (1, 4) + p (2, 4) := team_le hp (4, 4, 4) (by decide +kernel)
  have t4 : (1 : ℚ) ≤ p (0, 5) + p (1, 0) + p (2, 0) := team_le hp (5, 0, 0) (by decide +kernel)
  have t5 : (1 : ℚ) ≤ p (0, 6) + p (1, 5) + p (2, 5) := team_le hp (6, 5, 5) (by decide +kernel)
  have t6 : (5 : ℚ) ≤ p (0, 7) + p (1, 9) + p (2, 8) := team_le hp (7, 9, 8) (by decide +kernel)
  have t7 : (1 : ℚ) ≤ p (0, 8) + p (1, 6) + p (2, 6) := team_le hp (8, 6, 6) (by decide +kernel)
  linarith [nonneg hp (0, 2), nonneg hp (0, 9), nonneg hp (1, 7), nonneg hp (1, 8), nonneg hp (2, 9)]

lemma ub_2_8 {p : Player (Fin 10) → ℚ} (hp : p ∈ M.core) : p (2, 8) ≤ 1 := by
  have htot := total hp
  have t0 : (1 : ℚ) ≤ p (0, 0) + p (1, 3) + p (2, 3) := team_le hp (0, 3, 3) (by decide +kernel)
  have t1 : (4 : ℚ) ≤ p (0, 1) + p (1, 1) + p (2, 1) := team_le hp (1, 1, 1) (by decide +kernel)
  have t2 : (1 : ℚ) ≤ p (0, 2) + p (1, 9) + p (2, 9) := team_le hp (2, 9, 9) (by decide +kernel)
  have t3 : (4 : ℚ) ≤ p (0, 4) + p (1, 4) + p (2, 4) := team_le hp (4, 4, 4) (by decide +kernel)
  have t4 : (1 : ℚ) ≤ p (0, 5) + p (1, 2) + p (2, 2) := team_le hp (5, 2, 2) (by decide +kernel)
  have t5 : (1 : ℚ) ≤ p (0, 6) + p (1, 6) + p (2, 6) := team_le hp (6, 6, 6) (by decide +kernel)
  have t6 : (4 : ℚ) ≤ p (0, 7) + p (1, 7) + p (2, 7) := team_le hp (7, 7, 7) (by decide +kernel)
  have t7 : (1 : ℚ) ≤ p (0, 8) + p (1, 0) + p (2, 0) := team_le hp (8, 0, 0) (by decide +kernel)
  have t8 : (1 : ℚ) ≤ p (0, 9) + p (1, 5) + p (2, 5) := team_le hp (9, 5, 5) (by decide +kernel)
  linarith [nonneg hp (0, 3), nonneg hp (1, 8)]

lemma ub_2_9 {p : Player (Fin 10) → ℚ} (hp : p ∈ M.core) : p (2, 9) ≤ 1 := by
  have htot := total hp
  have t0 : (5 : ℚ) ≤ p (0, 1) + p (1, 3) + p (2, 2) := team_le hp (1, 3, 2) (by decide +kernel)
  have t1 : (5 : ℚ) ≤ p (0, 4) + p (1, 6) + p (2, 5) := team_le hp (4, 6, 5) (by decide +kernel)
  have t2 : (1 : ℚ) ≤ p (0, 5) + p (1, 0) + p (2, 0) := team_le hp (5, 0, 0) (by decide +kernel)
  have t3 : (1 : ℚ) ≤ p (0, 6) + p (1, 2) + p (2, 4) := team_le hp (6, 2, 4) (by decide +kernel)
  have t4 : (5 : ℚ) ≤ p (0, 7) + p (1, 9) + p (2, 8) := team_le hp (7, 9, 8) (by decide +kernel)
  have t5 : (1 : ℚ) ≤ p (0, 8) + p (1, 5) + p (2, 7) := team_le hp (8, 5, 7) (by decide +kernel)
  linarith [nonneg hp (0, 0), nonneg hp (0, 2), nonneg hp (0, 3), nonneg hp (0, 9), nonneg hp (1, 1), nonneg hp (1, 4), nonneg hp (1, 7), nonneg hp (1, 8), nonneg hp (2, 1), nonneg hp (2, 3), nonneg hp (2, 6)]

/-- **Core maxima** (`eq:ideals`): `H i` is the core maximum of every player `i`. -/
theorem core_max : ∀ i, IsCoreMax M i (H i) := by
  rintro ⟨a, j⟩
  refine ⟨?_, fun p hp => ?_⟩
  · fin_cases a <;> fin_cases j
    · exact ⟨vert_alpha, vert_alpha_mem, by decide +kernel⟩
    · exact ⟨vert_alpha, vert_alpha_mem, by decide +kernel⟩
    · exact ⟨vert_alpha, vert_alpha_mem, by decide +kernel⟩
    · exact ⟨vert_alpha, vert_alpha_mem, by decide +kernel⟩
    · exact ⟨vert_h, vert_h_mem, by decide +kernel⟩
    · exact ⟨vert_alpha, vert_alpha_mem, by decide +kernel⟩
    · exact ⟨vert_alpha, vert_alpha_mem, by decide +kernel⟩
    · exact ⟨vert_h, vert_h_mem, by decide +kernel⟩
    · exact ⟨vert_alpha, vert_alpha_mem, by decide +kernel⟩
    · exact ⟨vert_alpha, vert_alpha_mem, by decide +kernel⟩
    · exact ⟨vert_h, vert_h_mem, by decide +kernel⟩
    · exact ⟨vert_d1, vert_d1_mem, by decide +kernel⟩
    · exact ⟨vert_h, vert_h_mem, by decide +kernel⟩
    · exact ⟨vert_h, vert_h_mem, by decide +kernel⟩
    · exact ⟨vert_d2, vert_d2_mem, by decide +kernel⟩
    · exact ⟨vert_h, vert_h_mem, by decide +kernel⟩
    · exact ⟨vert_h, vert_h_mem, by decide +kernel⟩
    · exact ⟨vert_d3, vert_d3_mem, by decide +kernel⟩
    · exact ⟨vert_h, vert_h_mem, by decide +kernel⟩
    · exact ⟨vert_h, vert_h_mem, by decide +kernel⟩
    · exact ⟨vert_l0, vert_l0_mem, by decide +kernel⟩
    · exact ⟨vert_l0, vert_l0_mem, by decide +kernel⟩
    · exact ⟨vert_l0, vert_l0_mem, by decide +kernel⟩
    · exact ⟨vert_r1, vert_r1_mem, by decide +kernel⟩
    · exact ⟨vert_l0, vert_l0_mem, by decide +kernel⟩
    · exact ⟨vert_l0, vert_l0_mem, by decide +kernel⟩
    · exact ⟨vert_r2, vert_r2_mem, by decide +kernel⟩
    · exact ⟨vert_l0, vert_l0_mem, by decide +kernel⟩
    · exact ⟨vert_l0, vert_l0_mem, by decide +kernel⟩
    · exact ⟨vert_r3, vert_r3_mem, by decide +kernel⟩
  · fin_cases a <;> fin_cases j
    · exact ub_0_0 hp
    · exact ub_0_1 hp
    · exact ub_0_2 hp
    · exact ub_0_3 hp
    · exact ub_0_4 hp
    · exact ub_0_5 hp
    · exact ub_0_6 hp
    · exact ub_0_7 hp
    · exact ub_0_8 hp
    · exact ub_0_9 hp
    · exact ub_1_0 hp
    · exact ub_1_1 hp
    · exact ub_1_2 hp
    · exact ub_1_3 hp
    · exact ub_1_4 hp
    · exact ub_1_5 hp
    · exact ub_1_6 hp
    · exact ub_1_7 hp
    · exact ub_1_8 hp
    · exact ub_1_9 hp
    · exact ub_2_0 hp
    · exact ub_2_1 hp
    · exact ub_2_2 hp
    · exact ub_2_3 hp
    · exact ub_2_4 hp
    · exact ub_2_5 hp
    · exact ub_2_6 hp
    · exact ub_2_7 hp
    · exact ub_2_8 hp
    · exact ub_2_9 hp

/-- The unmatched players of `P_q` receive at most the shortfall `1`. -/
lemma unmatched {p : Player (Fin 10) → ℚ} (hp : p ∈ M.core) : p (0, 3) + p (0, 6) + p (0, 8) + p (0, 9) + p (1, 1) + p (1, 4) + p (1, 7) + p (1, 8) + p (2, 0) + p (2, 3) + p (2, 6) + p (2, 9) ≤ 1 := by
  have htot := total hp
  have t0 : (5 : ℚ) ≤ p (0, 1) + p (1, 3) + p (2, 2) := team_le hp (1, 3, 2) (by decide +kernel)
  have t1 : (1 : ℚ) ≤ p (0, 0) + p (1, 0) + p (2, 1) := team_le hp (0, 0, 1) (by decide +kernel)
  have t2 : (5 : ℚ) ≤ p (0, 4) + p (1, 6) + p (2, 5) := team_le hp (4, 6, 5) (by decide +kernel)
  have t3 : (1 : ℚ) ≤ p (0, 2) + p (1, 2) + p (2, 4) := team_le hp (2, 2, 4) (by decide +kernel)
  have t4 : (5 : ℚ) ≤ p (0, 7) + p (1, 9) + p (2, 8) := team_le hp (7, 9, 8) (by decide +kernel)
  have t5 : (1 : ℚ) ≤ p (0, 5) + p (1, 5) + p (2, 7) := team_le hp (5, 5, 7) (by decide +kernel)
  linarith

/-- **Proposition `prop:target`.** The player `c_(L_0)` has core maximum `1` and leximin
payoff `1/(3(q+1)) = 1/12` (for the leximin core allocation `x`). -/
theorem target : IsCoreMax M (2, 0) 1 ∧
    ∀ x, IsLeximin M.core x → x (2, 0) = 1/12 := by
  refine ⟨core_max (2, 0), fun x hx => ?_⟩
  have hmin := fun i => hx.min_ge phi_mem phi_ge i
  have hU := unmatched hx.1
  have := hmin (2, 0)
  linarith [hmin (0, 3), hmin (0, 6), hmin (0, 8), hmin (0, 9), hmin (1, 1), hmin (1, 4), hmin (1, 7), hmin (1, 8), hmin (2, 3), hmin (2, 6), hmin (2, 9)]

/-- **Proposition `prop:rho-triangle`** for `q = 3`: the best protection level is
`ρ(M_q) = 1/(2q+3) = 1/9`; it is attained by `pstar`, which is positive. -/
theorem rho_eq : (pstar ∈ M.core ∧ Protected H (1/9) pstar ∧ ∀ i, 0 < pstar i) ∧
    ∀ θ p, p ∈ M.core → Protected H θ p → θ ≤ 1/9 := by
  refine ⟨⟨pstar_mem, by unfold Protected; decide +kernel, by decide +kernel⟩, fun θ p hp hprot => ?_⟩
  have hU := unmatched hp
  have u0 : θ * (1/4) ≤ p (0, 3) := hprot (0, 3)
  have u1 : θ * (1/4) ≤ p (0, 6) := hprot (0, 6)
  have u2 : θ * (1/4) ≤ p (0, 8) := hprot (0, 8)
  have u3 : θ * (1/4) ≤ p (0, 9) := hprot (0, 9)
  have u4 : θ * (1) ≤ p (1, 1) := hprot (1, 1)
  have u5 : θ * (1) ≤ p (1, 4) := hprot (1, 4)
  have u6 : θ * (1) ≤ p (1, 7) := hprot (1, 7)
  have u7 : θ * (1) ≤ p (1, 8) := hprot (1, 8)
  have u8 : θ * (1) ≤ p (2, 0) := hprot (2, 0)
  have u9 : θ * (1) ≤ p (2, 3) := hprot (2, 3)
  have u10 : θ * (1) ≤ p (2, 6) := hprot (2, 6)
  have u11 : θ * (1) ≤ p (2, 9) := hprot (2, 9)
  linarith

end TriMarket.TriangleQ3

