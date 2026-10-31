import DistanceLeximin.Leximin

/-!
# The family `w_{m,r}` (= `K_{m,r}`) of Proposition `prop:moderate`(b)

Players: a set `W` of `m` players (`inl w`), a set `E` of `r` players (`inr (inl e)`)
and four players `b, c, d, g` (`inr (inr 0), …, inr (inr 3)`); `n = m + r + 4`.
`T = 2mr + m + r + 1`, `Y = m(2r-1)`, `q = 2m+1`, and `w_{m,r} = min(X, P, Q)`.

Main results (for `m ≥ 2`, `r ≥ 3`):
* `X_leximin` : `Lmin(w_{m,r}) = X`;
* `zK_leximax` : `Lmax(w_{m,r}) = λX + (1-λ)P`, `λ = (2m+1)/(m(2r+1))`;
* `rhoK` : `‖X - z‖₁ / T = 2(2mr-m-1)/(2mr+m+r+1)`.
-/

namespace LexCore.Kmr

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

open Finset LexCore

variable (m r : ℕ)

/-- Player set `W ⊕ E ⊕ {b, c, d, g}`. -/
abbrev Pl := Fin m ⊕ Fin r ⊕ Fin 4

/-- `Y = m(2r-1)`. -/
def Yv : ℚ := m * (2 * r - 1)
/-- `q = 2m+1`. -/
def qv : ℚ := 2 * m + 1

/-- `X = (1,…,1; m-1, Y, 1; 1,…,1; 1)` (coordinates `W; b, c, d; E; g`). -/
def X : Pl m r → ℚ :=
  Sum.elim (fun _ => 1) (Sum.elim (fun _ => 1) ![(m : ℚ) - 1, Yv m r, 1, 1])
/-- `P = (0,…,0; 0, 0, 0; q,…,q; m+1)`. -/
def P : Pl m r → ℚ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => qv m) ![0, 0, 0, (m : ℚ) + 1])
/-- `Q = (0,…,0; m+1, rq, 0; 0,…,0; 0)`. -/
def Q : Pl m r → ℚ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) ![(m : ℚ) + 1, r * qv m, 0, 0])

def gens : Fin 3 → Pl m r → ℚ := ![X m r, P m r, Q m r]

/-- The game `w_{m,r}`. -/
def wK : Finset (Pl m r) → ℚ := minGame (gens m r)

/-- `T = 2mr + m + r + 1`. -/
def Tv : ℚ := 2 * m * r + m + r + 1

/-- `λ = (2m+1)/(m(2r+1))`. -/
def lam : ℚ := (2 * m + 1) / (m * (2 * r + 1))
/-- `μ = λY`. -/
def mu : ℚ := lam m r * Yv m r

/-- The claimed leximax allocation `λX + (1-λ)P`. -/
def zK : Pl m r → ℚ := fun i => lam m r * X m r i + (1 - lam m r) * P m r i

lemma sum_pl (f : Pl m r → ℚ) : ∑ i, f i = (∑ w, f (Sum.inl w)) +
    ((∑ e, f (Sum.inr (Sum.inl e))) + (f (Sum.inr (Sum.inr 0)) + f (Sum.inr (Sum.inr 1)) +
      f (Sum.inr (Sum.inr 2)) + f (Sum.inr (Sum.inr 3)))) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_four]

lemma gens_total : ∀ j, ∑ i, gens m r j i = Tv m r := by
  intro j
  rw [sum_pl]
  fin_cases j <;> simp [gens, X, P, Q, Tv, Yv, qv] <;> ring

lemma gens_nonneg (hm : 1 ≤ m) (hr1 : 1 ≤ r) : ∀ j i, 0 ≤ gens m r j i := by
  have hmq : (1 : ℚ) ≤ m := by exact_mod_cast hm
  have hr : (1 : ℚ) ≤ r := by exact_mod_cast hr1
  intro j i
  rcases i with w | e | k
  · fin_cases j <;> simp [gens, X, P, Q]
  · fin_cases j <;> simp [gens, X, P, Q, qv] <;> positivity
  · fin_cases j <;> fin_cases k <;> simp [gens, X, P, Q, Yv, qv] <;> nlinarith

lemma gens_zero : ∀ i, ∃ j, gens m r j i = 0 := by
  rintro (w | e | k)
  · exact ⟨1, by simp [gens, P]⟩
  · exact ⟨2, by simp [gens, Q]⟩
  · fin_cases k
    · exact ⟨1, by simp [gens, P]⟩
    · exact ⟨1, by simp [gens, P]⟩
    · exact ⟨1, by simp [gens, P]⟩
    · exact ⟨2, by simp [gens, Q]⟩

theorem wK_total : wK m r univ = Tv m r := minGame_univ _ (gens_total m r)
theorem wK_exact : IsExact (wK m r) := minGame_exact _ (gens_total m r)
theorem wK_singleton (hm : 1 ≤ m) (hr : 1 ≤ r) (i : Pl m r) : wK m r {i} = 0 :=
  minGame_singleton _ (gens_nonneg m r hm hr) (gens_zero m r) i

/-- Coalitions `SW ∪ SE ∪ SK`. -/
def coal (sW : Finset (Fin m)) (sE : Finset (Fin r)) (sK : Finset (Fin 4)) : Finset (Pl m r) :=
  sW.disjSum (sE.disjSum sK)

lemma sum_coal (f : Pl m r → ℚ) (sW : Finset (Fin m)) (sE : Finset (Fin r))
    (sK : Finset (Fin 4)) : ∑ i ∈ coal m r sW sE sK, f i =
      (∑ w ∈ sW, f (Sum.inl w)) + (∑ e ∈ sE, f (Sum.inr (Sum.inl e)) +
        ∑ k ∈ sK, f (Sum.inr (Sum.inr k))) := by
  rw [coal, Finset.sum_disjSum, Finset.sum_disjSum]

section facts

variable {m r}

/-- The linear consequences of core membership used in the proofs. -/
lemma coreK_facts (hm : 2 ≤ m) (hr : 3 ≤ r) {y : Pl m r → ℚ} (hy : y ∈ core (wK m r)) :
    let yW := ∑ w, y (Sum.inl w)
    let yE := ∑ e, y (Sum.inr (Sum.inl e))
    let b := y (Sum.inr (Sum.inr 0)); let c := y (Sum.inr (Sum.inr 1))
    let d := y (Sum.inr (Sum.inr 2)); let g := y (Sum.inr (Sum.inr 3))
    (∀ i, 0 ≤ y i) ∧ yW + (yE + (b + c + d + g)) = Tv m r ∧
    Tv m r - m ≤ yE + (b + c + d + g) ∧
    r * qv m ≤ yE + (b + c + d) ∧ r * qv m ≤ yW + (yE + c) ∧
    (∀ w, r * qv m ≤ yW - y (Sum.inl w) + (yE + (c + d))) ∧
    (m : ℚ) + 1 ≤ b + d + g ∧ (∀ e, (m : ℚ) + 1 ≤ y (Sum.inr (Sum.inl e)) + (b + g)) ∧
    (∀ w, (m : ℚ) + 1 ≤ y (Sum.inl w) + (b + g)) ∧
    (∀ e, 2 * m * r - m + r ≤ yE - y (Sum.inr (Sum.inl e)) + (c + g)) := by
  intro yW yE b c d g
  have hmq : (2 : ℚ) ≤ m := by exact_mod_cast hm
  have hrq : (3 : ℚ) ≤ r := by exact_mod_cast hr
  have hnn := core_nonneg _ (gens_nonneg m r (by omega) (by omega)) hy
  have ht : ∑ i, y i = Tv m r := by rw [hy.1, wK, minGame_univ _ (gens_total m r)]
  rw [sum_pl] at ht
  have key : ∀ sW sE sK (cst : ℚ),
      (∀ j, cst ≤ ∑ i ∈ coal m r sW sE sK, gens m r j i) → cst ≤ ∑ i ∈ coal m r sW sE sK, y i :=
    fun sW sE sK cst h => core_ge _ hy _ cst h
  have hm1 : (0 : ℚ) ≤ m := by linarith
  have hr1 : (0 : ℚ) ≤ r := by linarith
  have h1 := key ∅ univ univ (Tv m r - m) (by
    intro j; rw [sum_coal]; fin_cases j <;>
      simp [gens, X, P, Q, Tv, Yv, qv, Fin.sum_univ_four] <;> nlinarith)
  have h2 := key ∅ univ {0, 1, 2} (r * qv m) (by
    intro j; rw [sum_coal]; fin_cases j <;>
      simp [gens, X, P, Q, Yv, qv, Finset.sum_insert] <;> nlinarith)
  have h3 := key univ univ {1} (r * qv m) (by
    intro j; rw [sum_coal]; fin_cases j <;>
      simp [gens, X, P, Q, Yv, qv] <;> nlinarith)
  have h4 : ∀ w, r * qv m ≤ ∑ i ∈ coal m r (univ.erase w) univ {1, 2}, y i := fun w =>
    key (univ.erase w) univ {1, 2} (r * qv m) (by
      intro j; rw [sum_coal, Finset.sum_erase_eq_sub (mem_univ w)]; fin_cases j <;>
        simp [gens, X, P, Q, Yv, qv, Finset.sum_insert] <;> nlinarith)
  have h5 := key ∅ ∅ {0, 2, 3} ((m : ℚ) + 1) (by
    intro j; rw [sum_coal]; fin_cases j <;>
      simp [gens, X, P, Q, Yv, qv, Finset.sum_insert] <;> nlinarith)
  have h6 : ∀ e, (m : ℚ) + 1 ≤ ∑ i ∈ coal m r ∅ {e} {0, 3}, y i := fun e =>
    key ∅ {e} {0, 3} ((m : ℚ) + 1) (by
      intro j; rw [sum_coal]; fin_cases j <;>
        simp [gens, X, P, Q, Yv, qv, Finset.sum_insert] <;> nlinarith)
  have h7 : ∀ w, (m : ℚ) + 1 ≤ ∑ i ∈ coal m r {w} ∅ {0, 3}, y i := fun w =>
    key {w} ∅ {0, 3} ((m : ℚ) + 1) (by
      intro j; rw [sum_coal]; fin_cases j <;>
        simp [gens, X, P, Q, Yv, qv, Finset.sum_insert] <;> nlinarith)
  have h8 : ∀ e, 2 * m * r - m + r ≤ ∑ i ∈ coal m r ∅ (univ.erase e) {1, 3}, y i := fun e =>
    key ∅ (univ.erase e) {1, 3} (2 * m * r - m + r) (by
      intro j; rw [sum_coal, Finset.sum_erase_eq_sub (mem_univ e)]; fin_cases j <;>
        simp [gens, X, P, Q, Yv, qv, Finset.sum_insert] <;> nlinarith)
  simp only [sum_coal, Finset.sum_erase_eq_sub (mem_univ _), Finset.sum_empty, zero_add,
    Fin.sum_univ_four, Finset.sum_singleton] at h1 h2 h3 h4 h5 h6 h7 h8
  simp [Finset.sum_insert] at h2 h4 h5 h6 h7 h8
  refine ⟨hnn, by linarith, by linarith, by linarith, by linarith, fun w => by linarith [h4 w],
    by linarith, fun e => by linarith [h6 e], fun w => by linarith [h7 w],
    fun e => by linarith [h8 e]⟩

end facts

/-- **Leximin.** `Lmin(w_{m,r}) = X`. -/
theorem X_leximin (hm : 2 ≤ m) (hr : 3 ≤ r) : IsLeximin (core (wK m r)) (X m r) := by
  have hmq : (2 : ℚ) ≤ m := by exact_mod_cast hm
  have hrq : (3 : ℚ) ≤ r := by exact_mod_cast hr
  refine ⟨gen_mem_core _ (gens_total m r) 0, fun y hy hne e => ?_⟩
  obtain ⟨hnn, ht, h1, h2, h3, h4, h5, h6, h7, h8⟩ := coreK_facts hm hr hy
  have hX1 : ∀ i, 1 ≤ X m r i := by
    rintro (w | e | k)
    · simp [X]
    · simp [X]
    · fin_cases k <;> simp [X, Yv] <;> nlinarith
  by_cases hA : ∃ i, y i < 1
  · obtain ⟨i0, -, hi0⟩ := Finset.exists_min_image univ y univ_nonempty
    obtain ⟨i1, hi1⟩ := hA
    have hlt : y i0 < 1 := lt_of_le_of_lt (hi0 i1 (mem_univ _)) hi1
    apply lexLt_sortedUp_of_threshold e (X m r) y (y i0)
    · intro i hi; have := hX1 i; linarith
    · intro i hi; have := hi0 i (mem_univ _); linarith
    · intro i hi; have := hX1 i; linarith
    · exact le_rfl
    · have := hX1 i0; linarith
  · -- every coordinate at least `1` forces `y = X`
    exfalso
    push Not at hA
    apply hne
    have hW : ∀ w, y (Sum.inl w) = 1 := by
      have hsum : ∑ w, (y (Sum.inl w) - 1) = 0 := by
        apply le_antisymm
        · rw [Finset.sum_sub_distrib]; simp
          have : ∑ w, y (Sum.inl w) ≤ m := by simp only [Tv] at ht h1; linarith
          linarith
        · exact Finset.sum_nonneg fun w _ => by linarith [hA (Sum.inl w)]
      intro w
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => by linarith [hA (Sum.inl w)])).mp
        hsum w (mem_univ _)
      linarith
    have hWs : ∑ w, y (Sum.inl w) = m := by simp [hW]
    have hb1 := hA (Sum.inr (Sum.inr 0)); have hc1 := hA (Sum.inr (Sum.inr 1))
    have hd1 := hA (Sum.inr (Sum.inr 2)); have hg1 := hA (Sum.inr (Sum.inr 3))
    have hEsum : ∀ e, y (Sum.inr (Sum.inl e)) ≤ ∑ e, y (Sum.inr (Sum.inl e)) := fun e =>
      Finset.single_le_sum (f := fun e => y (Sum.inr (Sum.inl e))) (fun e _ => hnn _) (mem_univ e)
    simp only [Tv, qv] at ht h1 h2 h3 h4 h5 h6 h7 h8
    have eg : y (Sum.inr (Sum.inr 3)) = 1 := by nlinarith
    have hE : ∀ e, y (Sum.inr (Sum.inl e)) = 1 := by
      intro e
      have := h8 e; have := h6 e; have := hA (Sum.inr (Sum.inl e))
      nlinarith
    have hEs : ∑ e, y (Sum.inr (Sum.inl e)) = r := by simp [hE]
    have he0 : ∃ e : Fin r, True := ⟨⟨0, by omega⟩, trivial⟩
    obtain ⟨e0, -⟩ := he0
    have h8e := h8 e0; have h6e := h6 e0
    rw [hE e0, hEs] at h8e
    rw [hE e0] at h6e
    rw [hEs, hWs] at ht
    rw [hEs] at h2
    have ed : y (Sum.inr (Sum.inr 2)) = 1 := by nlinarith
    have eb : y (Sum.inr (Sum.inr 0)) = m - 1 := by nlinarith
    have ec : y (Sum.inr (Sum.inr 1)) = Yv m r := by simp only [Yv]; linarith
    funext i
    rcases i with w | e | k
    · simp [X, hW]
    · simp [X, hE]
    · fin_cases k <;> simp [X] <;> assumption

/-- Positivity facts about `λ` and `μ`. -/
lemma lam_facts (hm : 2 ≤ m) (hr : 3 ≤ r) :
    0 < lam m r ∧ lam m r < 1 ∧ (2 * r + 1) * mu m r = (2 * m + 1) * (2 * r - 1) ∧
    r * qv m - (r + 1) * mu m r = m * lam m r ∧
    (2 * m * r - m + r) - r * mu m r = m + 1 - m * lam m r ∧
    mu m r - (m + 1 - m * lam m r) = (2 * m * r - m - 1) / (2 * r + 1) ∧ 1 ≤ mu m r := by
  have hmq : (2 : ℚ) ≤ m := by exact_mod_cast hm
  have hrq : (3 : ℚ) ≤ r := by exact_mod_cast hr
  have h0 : (m : ℚ) ≠ 0 := by positivity
  have h1 : (2 * r + 1 : ℚ) ≠ 0 := by positivity
  have hl : lam m r < 1 := by
    rw [lam, div_lt_one (by positivity)]; nlinarith
  refine ⟨by rw [lam]; positivity, hl, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [mu, lam, Yv]; field_simp
  · simp only [mu, lam, Yv, qv]; field_simp; ring
  · simp only [mu, lam, Yv]; field_simp; ring
  · simp only [mu, lam, Yv]; field_simp; ring
  · simp only [mu, lam, Yv]
    rw [show (2 * (m : ℚ) + 1) / (m * (2 * r + 1)) * (m * (2 * r - 1)) =
      (2 * m + 1) * (2 * r - 1) / (2 * r + 1) by field_simp]
    rw [le_div_iff₀ (by positivity)]; nlinarith

theorem zK_mem (hm : 2 ≤ m) (hr : 3 ≤ r) : zK m r ∈ core (wK m r) := by
  obtain ⟨hl0, hl1, -⟩ := lam_facts m r hm hr
  have : zK m r = fun i => ∑ j, ![lam m r, 1 - lam m r, 0] j * gens m r j i := by
    funext i; simp [zK, gens, Fin.sum_univ_three]
  rw [this]
  apply comb_mem_core _ (gens_total m r)
  · intro j; fin_cases j <;> simp <;> linarith
  · simp [Fin.sum_univ_three]

set_option maxHeartbeats 1000000 in
/-- **Leximax.** `Lmax(w_{m,r}) = λX + (1-λ)P`. -/
theorem zK_leximax (hm : 2 ≤ m) (hr : 3 ≤ r) : IsLeximax (core (wK m r)) (zK m r) := by
  have hmq : (2 : ℚ) ≤ m := by exact_mod_cast hm
  have hrq : (3 : ℚ) ≤ r := by exact_mod_cast hr
  obtain ⟨hl0, hl1, I1, I2, I3, I4, hmu1⟩ := lam_facts m r hm hr
  refine ⟨zK_mem m r hm hr, fun y hy hne e => ?_⟩
  obtain ⟨hnn, ht, h1, h2, h3, h4, h5, h6, h7, h8⟩ := coreK_facts hm hr hy
  have hYmu : mu m r = lam m r * Yv m r := rfl
  have hY1 : 1 ≤ Yv m r := by simp only [Yv]; nlinarith
  have hgap : 0 < (2 * (m : ℚ) * r - m - 1) / (2 * r + 1) := by
    apply div_pos <;> nlinarith
  -- `z ≤ μ` coordinatewise
  have hzmu : ∀ i, zK m r i ≤ mu m r := by
    rintro (w | e | k)
    · simp [zK, X, P]; rw [hYmu]; nlinarith
    · simp [zK, X, P, qv]
      have : lam m r + (1 - lam m r) * (2 * m + 1) = mu m r := by
        simp only [mu, lam, Yv]; field_simp; ring
      linarith
    · fin_cases k <;> simp [zK, X, P]
      · rw [hYmu]; nlinarith
      · rw [hYmu]
      · rw [hYmu]; nlinarith
      · linarith
  by_cases hA : ∃ i, mu m r < y i
  · obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image univ y univ_nonempty
    obtain ⟨i1, hi1⟩ := hA
    have hlt : mu m r < y i0 := lt_of_lt_of_le hi1 (hi0 i1 (mem_univ _))
    apply lexLt_sortedDown_of_threshold e (zK m r) y (y i0)
    · intro i hi; have := hzmu i; linarith
    · intro i hi; have := hi0 i (mem_univ _); linarith
    · intro i hi; have := hzmu i; linarith
    · exact le_rfl
    · have := hzmu i0; linarith
  · -- the largest coordinate is at most `μ`; this forces `y = z`
    exfalso
    push Not at hA
    apply hne
    set μ := mu m r with hμ
    set lm := lam m r with hlm
    set yE := ∑ e, y (Sum.inr (Sum.inl e)) with hyE
    set yW := ∑ w, y (Sum.inl w) with hyW
    -- sum the coalitions `c (E \ e) g` over `e ∈ E`
    have hsum8 : (r : ℚ) * (2 * m * r - m + r) ≤
        r * yE - yE + r * (y (Sum.inr (Sum.inr 1)) + y (Sum.inr (Sum.inr 3))) := by
      have := Finset.sum_le_sum (s := (univ : Finset (Fin r))) fun e _ => h8 e
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Finset.sum_add_distrib, Finset.sum_sub_distrib] at this
      rw [← hyE] at this
      linarith
    have hc := hA (Sum.inr (Sum.inr 1))
    have hEle : ∀ e, y (Sum.inr (Sum.inl e)) ≤ μ := fun e => hA _
    have hEle' : yE ≤ r * μ := by
      have := Finset.sum_le_sum (s := (univ : Finset (Fin r))) fun e _ => hEle e
      simpa using this
    -- combined inequality `2η y_c + ε y(E) ≥ μ` with `η = 1/(2r+1)`, in cleared form
    have hcomb : (2 * m + 1) * (2 * r - 1) * r ≤
        2 * r * y (Sum.inr (Sum.inr 1)) + (2 * r - 1) * yE := by
      simp only [Tv, qv] at ht h2 h3
      nlinarith
    have hc' : y (Sum.inr (Sum.inr 1)) = μ := by
      have : (2 * r + 1) * μ * r ≤ 2 * r * y (Sum.inr (Sum.inr 1)) + (2 * r - 1) * yE := by
        rw [I1]; linarith
      nlinarith
    have hE' : yE = r * μ := by
      rw [hc'] at hcomb
      have : (2 * r + 1) * μ * r ≤ 2 * r * μ + (2 * r - 1) * yE := by rw [I1]; linarith
      nlinarith
    have hEe : ∀ e, y (Sum.inr (Sum.inl e)) = μ := by
      intro e
      have hs : ∑ e, (μ - y (Sum.inr (Sum.inl e))) = 0 := by
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        rw [← hyE, hE']; ring
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun e _ => by linarith [hEle e])).mp hs e
        (mem_univ _)
      linarith
    -- tightness of `bcdE`, `WcE`, `c(E\e)g`
    obtain ⟨e0, -⟩ : ∃ e : Fin r, True := ⟨⟨0, by omega⟩, trivial⟩
    have h8e := h8 e0
    rw [hE', hc', hEe e0] at h8e
    rw [hE', hc'] at h2 h3 ht
    have hbd : y (Sum.inr (Sum.inr 0)) + y (Sum.inr (Sum.inr 2)) = m * lm := by
      simp only [Tv] at ht; linarith
    have hWv : yW = m * lm := by simp only [Tv] at ht; linarith
    have hg : y (Sum.inr (Sum.inr 3)) = m + 1 - m * lm := by simp only [Tv] at ht; linarith
    -- every `y_w` equals `y_d`
    have hwd : ∀ w, y (Sum.inl w) = y (Sum.inr (Sum.inr 2)) := by
      intro w
      have a := h7 w; have b := h4 w
      rw [hE', hc'] at b
      rw [hg] at a
      apply le_antisymm <;> linarith
    have hm0 : (m : ℚ) ≠ 0 := by positivity
    have hdv : y (Sum.inr (Sum.inr 2)) = lm := by
      have : yW = m * y (Sum.inr (Sum.inr 2)) := by
        rw [hyW]; simp [hwd]
      rw [this] at hWv
      exact mul_left_cancel₀ hm0 hWv
    funext i
    rcases i with w | e | k
    · simp [zK, X, P, hwd, hdv, hlm]
    · simp [zK, X, P, hEe e]
      simp only [hμ, mu, lam, Yv, qv]; field_simp; ring
    · fin_cases k <;> simp [zK, X, P]
      · linarith
      · rw [hc', hμ, mu]
      · exact hdv
      · rw [hg]; ring

/-- `‖X - z‖₁ = 2(2mr - m - 1)`. -/
theorem distK (hm : 2 ≤ m) (hr : 3 ≤ r) : l1dist (X m r) (zK m r) = 2 * (2 * m * r - m - 1) := by
  have hmq : (2 : ℚ) ≤ m := by exact_mod_cast hm
  have hrq : (3 : ℚ) ≤ r := by exact_mod_cast hr
  obtain ⟨hl0, hl1, I1, I2, I3, I4, hmu1⟩ := lam_facts m r hm hr
  have hEz : lam m r * 1 + (1 - lam m r) * qv m = mu m r := by
    simp only [mu, lam, Yv, qv]; field_simp; ring
  rw [l1dist, sum_pl]
  simp only [zK, X, P, Sum.elim_inl, Sum.elim_inr]
  simp
  have a1 : |1 - lam m r| = 1 - lam m r := abs_of_nonneg (by linarith)
  have a2 : |(m : ℚ) - 1 - lam m r * (m - 1)| = (1 - lam m r) * (m - 1) := by
    rw [abs_of_nonneg (by nlinarith)]; ring
  have a3 : |Yv m r - lam m r * Yv m r| = (1 - lam m r) * Yv m r := by
    have : 1 ≤ Yv m r := by simp only [Yv]; nlinarith
    rw [abs_of_nonneg (by nlinarith)]; ring
  have a4 : |1 - (lam m r + (1 - lam m r) * qv m)| = mu m r - 1 := by
    have hEz' : lam m r + (1 - lam m r) * qv m = mu m r := by linarith [hEz]
    rw [hEz', abs_of_nonpos (by linarith)]; ring
  have a5 : |1 - (lam m r + (1 - lam m r) * (m + 1))| = m * (1 - lam m r) := by
    rw [abs_of_nonpos (by nlinarith)]; ring
  rw [a1, a2, a3, a4, a5]
  simp only [mu, lam, Yv]
  field_simp
  ring

/-- **Proposition (b).** `ρ(w_{m,r}) = 2(2mr-m-1)/(2mr+m+r+1)`. -/
theorem rhoK (hm : 2 ≤ m) (hr : 3 ≤ r) :
    l1dist (X m r) (zK m r) / wK m r univ = 2 * (2 * m * r - m - 1) / (2 * m * r + m + r + 1) := by
  rw [distK m r hm hr, wK_total, Tv]

/-- `n = 14`, `(m, r) = (4, 6)`: `ρ = 86/59`. -/
theorem rhoK_4_6 : l1dist (X 4 6) (zK 4 6) / wK 4 6 univ = 86 / 59 := by
  rw [rhoK 4 6 (by norm_num) (by norm_num)]; norm_num

/-- Summary for `n = m + r + 4` players. -/
theorem family_summary (hm : 2 ≤ m) (hr : 3 ≤ r) :
    Fintype.card (Pl m r) = m + r + 4 ∧ IsExact (wK m r) ∧ (∀ i, wK m r {i} = 0) ∧
    IsLeximin (core (wK m r)) (X m r) ∧ IsLeximax (core (wK m r)) (zK m r) ∧
    l1dist (X m r) (zK m r) / wK m r univ =
      2 * (2 * m * r - m - 1) / (2 * m * r + m + r + 1) :=
  ⟨by simp; ring, wK_exact m r, wK_singleton m r (by omega) (by omega), X_leximin m r hm hr,
    zK_leximax m r hm hr, rhoK m r hm hr⟩

end LexCore.Kmr
