import Mathlib

/-!
# Seven-player exact counterexample to the coalition-slack carrier inequality

Players are `Fin 7`; the paper's player `i` is `i - 1` here, so the target
`S = {1,2,3}` is `{0,1,2}` and the outside set `P = {4,5,6,7}` is `Sᶜ`.

The game is the lower envelope `v(T) = min {0, a(T), b(T)}` of
`a = (-3, 1, 3, -1, 2, -1, -1)` and `b = (3, -2, 0, -1, -1, -1, 2)`.

For a game `w` and a core point `ψ`:
* `slack w ψ T = ψ(T) - w(T)`;
* `carrierDiffs w ψ S` is the set of carrier differences
  `slack(P ∪ C) - slack(C)` over nonempty proper `C ⊂ S`; `γ_S(ψ)` is its least element;
* `etaSet w ψ S` is `{x(S) - ψ(S) : x ∈ Core w, x ≥ ψ on S}`; `η_S(ψ)` is its greatest element.

The carrier inequality asks `η_S(ψ) ≥ γ_S(ψ)`.  We prove `γ = 1, η = 0` at `ψ = 0`
and `γ = 3/4, η = 0` at `ψ = φ = a/4`, and we check the three-stage certificate that
identifies `φ` as the normalized-Lmin (leximin of gains above singleton floors) point.
-/

namespace Carrier

open Finset

/-! ## General definitions (any number of players) -/

section General

variable {n : ℕ}

/-- The core of a TU game `w`: efficient and coalitionally rational allocations. -/
def Core (w : Finset (Fin n) → ℝ) : Set (Fin n → ℝ) :=
  {x | ∑ i, x i = w univ ∧ ∀ T : Finset (Fin n), w T ≤ ∑ i ∈ T, x i}

/-- A game is exact if every coalition is tight at some core point. -/
def Exact (w : Finset (Fin n) → ℝ) : Prop :=
  ∀ T : Finset (Fin n), ∃ x ∈ Core w, ∑ i ∈ T, x i = w T

/-- Coalition slack at a reference allocation. -/
def slack (w : Finset (Fin n) → ℝ) (ψ : Fin n → ℝ) (T : Finset (Fin n)) : ℝ :=
  ∑ i ∈ T, ψ i - w T

/-- The carrier differences `slack(P ∪ C) - slack(C)`, `C` nonempty proper in `S`,
`P = Sᶜ`.  `γ_S(ψ)` is the least element of this set. -/
def carrierDiffs (w : Finset (Fin n) → ℝ) (ψ : Fin n → ℝ) (S : Finset (Fin n)) : Set ℝ :=
  {t | ∃ C ⊆ S, C.Nonempty ∧ C ≠ S ∧ t = slack w ψ (Sᶜ ∪ C) - slack w ψ C}

/-- The achievable `S`-gains by core points that weakly improve every member of `S`.
`η_S(ψ)` is the greatest element of this set. -/
def etaSet (w : Finset (Fin n) → ℝ) (ψ : Fin n → ℝ) (S : Finset (Fin n)) : Set ℝ :=
  {t | ∃ x ∈ Core w, (∀ i ∈ S, ψ i ≤ x i) ∧ t = ∑ i ∈ S, x i - ∑ i ∈ S, ψ i}

end General

/-! ## The seven-player game -/

abbrev Pl := Fin 7

def a : Pl → ℤ := ![-3, 1, 3, -1, 2, -1, -1]
def b : Pl → ℤ := ![3, -2, 0, -1, -1, -1, 2]

/-- Integer coalition worth `x(T)`. -/
def pay (x : Pl → ℤ) (T : Finset Pl) : ℤ := ∑ i ∈ T, x i

/-- The integer game `v(T) = min {0, a(T), b(T)}`. -/
def v (T : Finset Pl) : ℤ := min 0 (min (pay a T) (pay b T))

/-- The same game with real values. -/
def vR (T : Finset Pl) : ℝ := (v T : ℝ)

/-- The target coalition `S = {1,2,3}` (paper numbering). -/
def S : Finset Pl := {0, 1, 2}

/-- The reference point `φ = a / 4`. -/
noncomputable def φ : Pl → ℝ := fun i => (a i : ℝ) / 4

lemma sum_univ_seven' (x : Pl → ℝ) :
    ∑ i, x i = x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 := by
  simp [Fin.sum_univ_seven]

lemma pay_cast (x : Pl → ℤ) (T : Finset Pl) :
    ((pay x T : ℤ) : ℝ) = ∑ i ∈ T, ((x i : ℤ) : ℝ) := by
  simp [pay]

/-- Each generator `g ∈ {0, a, b}` with total zero is a core point of the envelope. -/
lemma gen_mem_core (g : Pl → ℤ) (hg : pay g univ = 0)
    (hle : ∀ T, v T ≤ pay g T) : (fun i => ((g i : ℤ) : ℝ)) ∈ Core vR := by
  refine ⟨?_, ?_⟩
  · have hv : v univ = 0 := by decide
    rw [← pay_cast, hg, vR, hv]
  · intro T
    rw [← pay_cast, vR]
    exact_mod_cast hle T

lemma zero_mem_core : (0 : Pl → ℝ) ∈ Core vR := by
  have h := gen_mem_core (fun _ => 0) (by decide) (fun T => by
    simp only [v, pay, sum_const_zero]; exact min_le_left _ _)
  convert h using 1
  funext i; simp

lemma a_mem_core : (fun i => ((a i : ℤ) : ℝ)) ∈ Core vR :=
  gen_mem_core a (by decide) (fun T => le_trans (min_le_right _ _) (min_le_left _ _))

lemma b_mem_core : (fun i => ((b i : ℤ) : ℝ)) ∈ Core vR :=
  gen_mem_core b (by decide) (fun T => le_trans (min_le_right _ _) (min_le_right _ _))

/-- The game is exact: at every one of the 128 coalitions one of `0, a, b` is tight. -/
theorem exact : Exact vR := by
  intro T
  unfold vR v
  rcases le_total 0 (min (pay a T) (pay b T)) with h | h
  · refine ⟨0, zero_mem_core, ?_⟩
    rw [min_eq_left h]; simp
  · rw [min_eq_right h]
    rcases le_total (pay a T) (pay b T) with h' | h'
    · refine ⟨_, a_mem_core, ?_⟩
      rw [min_eq_left h', pay_cast]
    · refine ⟨_, b_mem_core, ?_⟩
      rw [min_eq_right h', pay_cast]

/-! ### Integer facts, checked by `decide` -/

set_option maxRecDepth 20000 in
/-- At `ψ = 0` all six carrier differences equal `1`. -/
lemma carrier_int_zero :
    ∀ C ∈ S.powerset, C.Nonempty → C ≠ S → v C - v (Sᶜ ∪ C) = 1 := by decide

set_option maxRecDepth 20000 in
/-- At `ψ = a/4` all six carrier differences equal `3/4` (times four, as integers). -/
lemma carrier_int_phi :
    ∀ C ∈ S.powerset, C.Nonempty → C ≠ S →
      (pay a (Sᶜ ∪ C) - pay a C) - 4 * (v (Sᶜ ∪ C) - v C) = 3 := by decide

/-- The four zero-valued coalitions `13456, 457, 3467, 567` (paper numbering). -/
lemma v_Q : v {0, 2, 3, 4, 5} = 0 ∧ v {3, 4, 6} = 0 ∧ v {2, 3, 5, 6} = 0 ∧ v {4, 5, 6} = 0 := by
  decide

/-- The coalitions used in the Lmin stage certificate: `v(125) = v(13) = v(27) = 0`. -/
lemma v_stage : v {0, 1, 4} = 0 ∧ v {0, 2} = 0 ∧ v {1, 6} = 0 := by decide

/-- Singleton floors `m = (-3,-2,0,-1,-1,-1,-1)`. -/
lemma v_singletons :
    v {0} = -3 ∧ v {1} = -2 ∧ v {2} = 0 ∧ v {3} = -1 ∧ v {4} = -1 ∧ v {5} = -1 ∧
      v {6} = -1 := by decide

/-- The balanced identity `1_S + 1_13456 + 1_457 + 1_3467 + 1_567 + e_1 + 2 e_2 = 3·1_N`,
as a linear identity for every allocation. -/
theorem balanced_identity (x : Pl → ℝ) :
    ∑ i ∈ S, x i + ∑ i ∈ ({0, 2, 3, 4, 5} : Finset Pl), x i + ∑ i ∈ ({3, 4, 6} : Finset Pl), x i
      + ∑ i ∈ ({2, 3, 5, 6} : Finset Pl), x i + ∑ i ∈ ({4, 5, 6} : Finset Pl), x i
      + x 0 + 2 * x 1 = 3 * ∑ i, x i := by
  simp [S, Finset.sum_insert, Fin.sum_univ_seven]
  ring

/-! ### Core facts in expanded form -/

lemma core_Q {x : Pl → ℝ} (hx : x ∈ Core vR) :
    0 ≤ x 0 + x 2 + x 3 + x 4 + x 5 ∧ 0 ≤ x 3 + x 4 + x 6 ∧ 0 ≤ x 2 + x 3 + x 5 + x 6 ∧
      0 ≤ x 4 + x 5 + x 6 := by
  obtain ⟨h1, h2, h3, h4⟩ := v_Q
  have q1 := hx.2 {0, 2, 3, 4, 5}
  have q2 := hx.2 {3, 4, 6}
  have q3 := hx.2 {2, 3, 5, 6}
  have q4 := hx.2 {4, 5, 6}
  simp only [vR, h1, h2, h3, h4, Int.cast_zero] at q1 q2 q3 q4
  simp [Finset.sum_insert] at q1 q2 q3 q4
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma core_eff {x : Pl → ℝ} (hx : x ∈ Core vR) :
    x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 = 0 := by
  have h := hx.1
  have hv : v univ = 0 := by decide
  rw [sum_univ_seven', vR, hv, Int.cast_zero] at h
  exact h

lemma sumS (x : Pl → ℝ) : ∑ i ∈ S, x i = x 0 + x 1 + x 2 := by
  simp [S, Finset.sum_insert]; ring

/-! ## Main theorem at the reference point `ψ = 0` -/

theorem gamma_zero : IsLeast (carrierDiffs vR 0 S) 1 := by
  constructor
  · refine ⟨{0}, by decide, by decide, by decide, ?_⟩
    simp only [slack, Pi.zero_apply, sum_const_zero, zero_sub, vR]
    have := carrier_int_zero {0} (by decide) (by decide) (by decide)
    have h : ((v {0} - v (Sᶜ ∪ {0}) : ℤ) : ℝ) = 1 := by exact_mod_cast this
    push_cast at h; linarith
  · rintro t ⟨C, hCS, hne, hCne, rfl⟩
    simp only [slack, Pi.zero_apply, sum_const_zero, zero_sub, vR]
    have := carrier_int_zero C (mem_powerset.2 hCS) hne hCne
    have h : ((v C - v (Sᶜ ∪ C) : ℤ) : ℝ) = 1 := by exact_mod_cast this
    push_cast at h; linarith

theorem eta_zero : IsGreatest (etaSet vR 0 S) 0 := by
  constructor
  · exact ⟨0, zero_mem_core, fun i _ => le_rfl, by simp⟩
  · rintro t ⟨x, hx, hS, rfl⟩
    have h0 := hS 0 (by decide)
    have h1 := hS 1 (by decide)
    have h2 := hS 2 (by decide)
    simp only [Pi.zero_apply] at h0 h1 h2
    obtain ⟨q1, q2, q3, q4⟩ := core_Q hx
    have he := core_eff hx
    rw [sumS, sumS]
    simp only [Pi.zero_apply]
    linarith

/-- **Counterexample at `ψ = 0`.** The game is exact, `0` is a core point,
`γ_S(0) = 1` and `η_S(0) = 0`; hence `η_S(0) < γ_S(0)`. -/
theorem counterexample_zero :
    Exact vR ∧ (0 : Pl → ℝ) ∈ Core vR ∧ IsLeast (carrierDiffs vR 0 S) 1 ∧
      IsGreatest (etaSet vR 0 S) 0 :=
  ⟨exact, zero_mem_core, gamma_zero, eta_zero⟩

/-! ## The normalized-Lmin reference point `φ = a/4` -/

lemma a_vals : a 0 = -3 ∧ a 1 = 1 ∧ a 2 = 3 ∧ a 3 = -1 ∧ a 4 = 2 ∧ a 5 = -1 ∧ a 6 = -1 := by
  decide

lemma φ_vals : φ 0 = -3/4 ∧ φ 1 = 1/4 ∧ φ 2 = 3/4 ∧ φ 3 = -1/4 ∧ φ 4 = 1/2 ∧
    φ 5 = -1/4 ∧ φ 6 = -1/4 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := a_vals
  simp only [φ, h0, h1, h2, h3, h4, h5, h6]; norm_num

/-- `φ` is a core point (the convex combination `(3/4)·0 + (1/4)·a`). -/
theorem φ_mem_core : φ ∈ Core vR := by
  have ha := a_mem_core
  refine ⟨?_, fun T => ?_⟩
  · have h1 := ha.1
    have hv : v univ = 0 := by decide
    simp only [vR, hv, Int.cast_zero] at h1 ⊢
    simp only [φ]; rw [← Finset.sum_div, h1]; simp
  · have h1 := ha.2 T
    have h0 : vR T ≤ 0 := by simp only [vR]; exact_mod_cast min_le_left _ _
    simp only [φ]; rw [← Finset.sum_div]; linarith

theorem gamma_phi : IsLeast (carrierDiffs vR φ S) (3/4) := by
  have key : ∀ C ∈ S.powerset, C.Nonempty → C ≠ S →
      slack vR φ (Sᶜ ∪ C) - slack vR φ C = 3/4 := by
    intro C hC hne hCne
    have := carrier_int_phi C hC hne hCne
    have h : ((pay a (Sᶜ ∪ C) - pay a C - 4 * (v (Sᶜ ∪ C) - v C) : ℤ) : ℝ) = 3 := by
      exact_mod_cast this
    push_cast at h
    simp only [slack, vR, φ, ← Finset.sum_div]
    rw [pay_cast, pay_cast] at h
    linarith
  constructor
  · exact ⟨{0}, by decide, by decide, by decide,
      (key {0} (by decide) (by decide) (by decide)).symm⟩
  · rintro t ⟨C, hCS, hne, hCne, rfl⟩
    rw [key C (mem_powerset.2 hCS) hne hCne]

theorem eta_phi : IsGreatest (etaSet vR φ S) 0 := by
  obtain ⟨p0, p1, p2, p3, p4, p5, p6⟩ := φ_vals
  constructor
  · exact ⟨φ, φ_mem_core, fun i _ => le_rfl, by simp⟩
  · rintro t ⟨x, hx, hS, rfl⟩
    have h0 := hS 0 (by decide)
    have h1 := hS 1 (by decide)
    have h2 := hS 2 (by decide)
    obtain ⟨q1, q2, q3, q4⟩ := core_Q hx
    have he := core_eff hx
    rw [sumS, sumS]
    rw [p0] at h0; rw [p1] at h1; rw [p2] at h2
    rw [p0, p1, p2]
    linarith

/-- **Counterexample at the normalized-Lmin point.** `γ_S(φ) = 3/4` and `η_S(φ) = 0`. -/
theorem counterexample_phi :
    φ ∈ Core vR ∧ IsLeast (carrierDiffs vR φ S) (3/4) ∧ IsGreatest (etaSet vR φ S) 0 :=
  ⟨φ_mem_core, gamma_phi, eta_phi⟩

/-! ### Three-stage certificate that `φ` is the normalized-Lmin point

Gains are measured above the singleton floors `m = (-3,-2,0,-1,-1,-1,-1)`.
Stage 1: the largest common gain of all seven players over the core is `3/4`,
and it fixes players `3,4,6,7` (paper numbering).  Stage 2: on that face player 5's
gain is at most `3/2`.  Stage 3: on the resulting face the common gain of
players 1, 2 is at most `9/4`, which fixes them.  `φ` attains each bound. -/

/-- The floors `m_i = v({i})`. -/
def m : Pl → ℝ := fun i => vR {i}

lemma m_vals : m 0 = -3 ∧ m 1 = -2 ∧ m 2 = 0 ∧ m 3 = -1 ∧ m 4 = -1 ∧ m 5 = -1 ∧ m 6 = -1 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := v_singletons
  simp only [m, vR, h0, h1, h2, h3, h4, h5, h6]; norm_num

lemma core_stage {x : Pl → ℝ} (hx : x ∈ Core vR) :
    0 ≤ x 0 + x 1 + x 4 ∧ 0 ≤ x 0 + x 2 ∧ 0 ≤ x 1 + x 6 := by
  obtain ⟨h1, h2, h3⟩ := v_stage
  have q1 := hx.2 {0, 1, 4}
  have q2 := hx.2 {0, 2}
  have q3 := hx.2 {1, 6}
  simp only [vR, h1, h2, h3, Int.cast_zero] at q1 q2 q3
  simp [Finset.sum_insert] at q1 q2 q3
  refine ⟨by linarith, by linarith, by linarith⟩

/-- Stage 1: no core point gives every player a gain above `3/4`; a gain of `3/4` for all
fixes players 3,4,6,7 at `φ`. -/
theorem stage1 {x : Pl → ℝ} (hx : x ∈ Core vR) (t : ℝ) (ht : ∀ i, t ≤ x i - m i) :
    t ≤ 3/4 ∧ (t = 3/4 → x 2 = φ 2 ∧ x 3 = φ 3 ∧ x 5 = φ 5 ∧ x 6 = φ 6) := by
  obtain ⟨p0, p1, p2, p3, p4, p5, p6⟩ := φ_vals
  obtain ⟨c1, -, -⟩ := core_stage hx
  have he := core_eff hx
  obtain ⟨m0, m1, m2, m3, m4, m5, m6⟩ := m_vals
  have g2 := ht 2; have g3 := ht 3; have g5 := ht 5; have g6 := ht 6
  rw [m2] at g2; rw [m3] at g3; rw [m5] at g5; rw [m6] at g6
  refine ⟨by linarith, fun h => ?_⟩
  subst h
  rw [p2, p3, p5, p6]
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Stage 2: on the stage-1 face, player 5's gain is at most `3/2`, and players 1, 2 keep
gains of at least `9/4`. -/
theorem stage2 {x : Pl → ℝ} (hx : x ∈ Core vR)
    (h : x 2 = φ 2 ∧ x 3 = φ 3 ∧ x 5 = φ 5 ∧ x 6 = φ 6) :
    x 4 - m 4 ≤ 3/2 ∧ 9/4 ≤ x 0 - m 0 ∧ 9/4 ≤ x 1 - m 1 := by
  obtain ⟨p0, p1, p2, p3, p4, p5, p6⟩ := φ_vals
  obtain ⟨-, c2, c3⟩ := core_stage hx
  have he := core_eff hx
  obtain ⟨h2, h3, h5, h6⟩ := h
  rw [p2] at h2; rw [p3] at h3; rw [p5] at h5; rw [p6] at h6
  obtain ⟨m0, m1, m2, m3, m4, m5, m6⟩ := m_vals
  rw [m0, m1, m4]
  refine ⟨by linarith, by linarith, by linarith⟩

/-- Stage 3: on the stage-2 face (player 5 at `φ`), players 1 and 2 have common gain at most
`9/4`, and equality fixes them at `φ`.  Hence `φ` is the only core point attaining all
three stage bounds. -/
theorem stage3 {x : Pl → ℝ} (hx : x ∈ Core vR)
    (h : x 2 = φ 2 ∧ x 3 = φ 3 ∧ x 5 = φ 5 ∧ x 6 = φ 6) (h4 : x 4 = φ 4)
    (u : ℝ) (hu0 : u ≤ x 0 - m 0) (hu1 : u ≤ x 1 - m 1) :
    u ≤ 9/4 ∧ (u = 9/4 → x = φ) := by
  obtain ⟨p0, p1, p2, p3, p4, p5, p6⟩ := φ_vals
  have he := core_eff hx
  obtain ⟨h2, h3, h5, h6⟩ := h
  rw [p2] at h2; rw [p3] at h3; rw [p5] at h5; rw [p6] at h6; rw [p4] at h4
  obtain ⟨m0, m1, m2, m3, m4, m5, m6⟩ := m_vals
  rw [m0] at hu0; rw [m1] at hu1
  refine ⟨by linarith, fun hu => ?_⟩
  subst hu
  have e0 : x 0 = φ 0 := by rw [p0]; linarith
  have e1 : x 1 = φ 1 := by rw [p1]; linarith
  funext i
  fin_cases i
  · exact e0
  · exact e1
  · simp [h2, p2]
  · simp [h3, p3]
  · simp [h4, p4]
  · simp [h5, p5]
  · simp [h6, p6]

/-- `φ` attains the three stage bounds: gains `(9/4, 9/4, 3/4, 3/4, 3/2, 3/4, 3/4)`. -/
theorem φ_gains :
    φ 0 - m 0 = 9/4 ∧ φ 1 - m 1 = 9/4 ∧ φ 2 - m 2 = 3/4 ∧ φ 3 - m 3 = 3/4 ∧
      φ 4 - m 4 = 3/2 ∧ φ 5 - m 5 = 3/4 ∧ φ 6 - m 6 = 3/4 := by
  obtain ⟨p0, p1, p2, p3, p4, p5, p6⟩ := φ_vals
  obtain ⟨m0, m1, m2, m3, m4, m5, m6⟩ := m_vals
  simp only [m0, m1, m2, m3, m4, m5, m6, p0, p1, p2, p3, p4, p5, p6]; norm_num

end Carrier
