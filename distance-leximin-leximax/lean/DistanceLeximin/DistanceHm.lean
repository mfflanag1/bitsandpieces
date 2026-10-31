import DistanceLeximin.Leximin

/-!
# The family `v_m` (= `H_m`) of Proposition `prop:moderate`(a)

Players: a set `W` of `m` players (`Sum.inl w`, `w : Fin m`) and six players
`b, c, d, e, e', g` (`Sum.inr 0, …, Sum.inr 5`). `T = 9m + 4`, `n = m + 6`.
`v_m` is the minimum of the additive games `X, P, Q, R`.

Main results (for every `m ≥ 1`):
* `X_leximin` : `Lmin(v_m) = X`;
* `zH_leximax` : `Lmax(v_m) = (1/(5m), …; 3/5, L; L, L, L, (5m+4)/5)`, `L = (10m+3)/5`;
* `rhoH` : `‖X - z‖₁ / T = 14(5m-1) / (5(9m+4))`;
* `rhoH7` : for `m = 1` (the seven-player game `H_7`), `ρ = 56/65`.
-/

namespace LexCore.Hm

open Finset LexCore

variable (m : ℕ)

/-- Player set `W ⊕ {b,c,d,e,e',g}`. -/
abbrev Pl := Fin m ⊕ Fin 6

/-- `X = (1,…,1; 3m, 5m; 1,1,1,1)`. -/
def X : Pl m → ℚ := Sum.elim (fun _ => 1) ![3 * m, 5 * m, 1, 1, 1, 1]
/-- `P = (0,…,0; 0, 0; 4m+1, 2m+1, 2m+1, m+1)`. -/
def P : Pl m → ℚ := Sum.elim (fun _ => 0) ![0, 0, 4 * m + 1, 2 * m + 1, 2 * m + 1, m + 1]
/-- `Q = (0,…,0; 3m+2, 6m+2; 0,0,0,0)`. -/
def Q : Pl m → ℚ := Sum.elim (fun _ => 0) ![3 * m + 2, 6 * m + 2, 0, 0, 0, 0]
/-- `R = (0,…,0; 0, (7m+1)/2; (m+1)/2, 2m+1, 2m+1, m+1)`. -/
def R : Pl m → ℚ :=
  Sum.elim (fun _ => 0) ![0, (7 * m + 1) / 2, (m + 1) / 2, 2 * m + 1, 2 * m + 1, m + 1]

/-- The four generators. -/
def gens : Fin 4 → Pl m → ℚ := ![X m, P m, Q m, R m]

/-- The game `v_m = min(X, P, Q, R)`. -/
def vH : Finset (Pl m) → ℚ := minGame (gens m)

/-- `L = (10m+3)/5`. -/
def Lval : ℚ := (10 * m + 3) / 5

/-- `δ = 1/(5m)`, the payoff of each player of `W` at the leximax allocation. -/
def dlt : ℚ := 1 / (5 * m)

/-- The claimed leximax allocation. -/
def zH : Pl m → ℚ :=
  Sum.elim (fun _ => dlt m) ![3 / 5, Lval m, Lval m, Lval m, Lval m, (5 * m + 4) / 5]

lemma sum_pl (f : Pl m → ℚ) : ∑ i, f i = (∑ w, f (Sum.inl w)) + (f (Sum.inr 0) +
    f (Sum.inr 1) + f (Sum.inr 2) + f (Sum.inr 3) + f (Sum.inr 4) + f (Sum.inr 5)) := by
  rw [Fintype.sum_sum_type, Fin.sum_univ_six]

lemma gens_total : ∀ j, ∑ i, gens m j i = 9 * m + 4 := by
  intro j
  rw [sum_pl]
  fin_cases j <;> simp [gens, X, P, Q, R] <;> ring

lemma gens_nonneg : ∀ j i, 0 ≤ gens m j i := by
  intro j i
  have hm : (0 : ℚ) ≤ m := Nat.cast_nonneg m
  rcases i with w | k
  · fin_cases j <;> simp [gens, X, P, Q, R]
  · fin_cases j <;> fin_cases k <;> simp [gens, X, P, Q, R] <;> positivity

lemma gens_zero : ∀ i, ∃ j, gens m j i = 0 := by
  rintro (w | k)
  · exact ⟨1, by simp [gens, P]⟩
  · fin_cases k
    · exact ⟨1, by simp [gens, P]⟩
    · exact ⟨1, by simp [gens, P]⟩
    · exact ⟨2, by simp [gens, Q]⟩
    · exact ⟨2, by simp [gens, Q]⟩
    · exact ⟨2, by simp [gens, Q]⟩
    · exact ⟨2, by simp [gens, Q]⟩

theorem vH_total : vH m univ = 9 * m + 4 := minGame_univ _ (gens_total m)
theorem vH_exact : IsExact (vH m) := minGame_exact _ (gens_total m)
theorem vH_singleton (i : Pl m) : vH m {i} = 0 :=
  minGame_singleton _ (gens_nonneg m) (gens_zero m) i

/-- Coalition `W ∪ S` (if `a`) or `S`, for `S ⊆ {b,c,d,e,e',g}`. -/
def coal (a : Bool) (S : Finset (Fin 6)) : Finset (Pl m) :=
  (if a then (univ : Finset (Fin m)) else ∅).disjSum S

lemma sum_coal (f : Pl m → ℚ) (a : Bool) (S : Finset (Fin 6)) :
    ∑ i ∈ coal m a S, f i = (if a then ∑ w, f (Sum.inl w) else 0) + ∑ k ∈ S, f (Sum.inr k) := by
  rw [coal, Finset.sum_disjSum]
  cases a <;> simp

/-- Lower bounds on the coalition sums of a core allocation of `v_m`. -/
lemma coreH_facts (hm : 1 ≤ m) {y : Pl m → ℚ} (hy : y ∈ core (vH m)) :
    let yW := ∑ w, y (Sum.inl w)
    let b := y (Sum.inr 0); let c := y (Sum.inr 1); let d := y (Sum.inr 2)
    let e := y (Sum.inr 3); let e' := y (Sum.inr 4); let g := y (Sum.inr 5)
    (∀ i, 0 ≤ y i) ∧ yW + b + c + d + e + e' + g = 9 * m + 4 ∧
    6 * m + 2 ≤ yW + c + d + e ∧ 6 * m + 2 ≤ yW + c + d + e' ∧
    8 * m + 3 ≤ b + c + d + e + e' ∧ 5 * m + 2 ≤ c + d + g ∧ 5 * m + 2 ≤ c + d + e' ∧
    3 * m + 2 ≤ b + e + g ∧ 3 * m + 2 ≤ b + e' + g ∧ 5 * m + 3 ≤ c + e + e' + g := by
  intro yW b c d e e' g
  have hmq : (1 : ℚ) ≤ m := by exact_mod_cast hm
  have hnn := core_nonneg _ (gens_nonneg m) hy
  have ht : ∑ i, y i = 9 * m + 4 := by rw [hy.1, vH, minGame_univ _ (gens_total m)]
  rw [sum_pl] at ht
  have key : ∀ (a : Bool) (S : Finset (Fin 6)) (cst : ℚ),
      (∀ j, cst ≤ ∑ i ∈ coal m a S, gens m j i) → cst ≤ ∑ i ∈ coal m a S, y i :=
    fun a S cst h => core_ge _ hy _ cst h
  have h1 := key true {1, 2, 3} (6 * m + 2) (by
    intro j; rw [sum_coal]; fin_cases j <;> simp [gens, X, P, Q, R] <;> linarith)
  have h2 := key true {1, 2, 4} (6 * m + 2) (by
    intro j; rw [sum_coal]; fin_cases j <;> simp [gens, X, P, Q, R] <;> linarith)
  have h3 := key false {0, 1, 2, 3, 4} (8 * m + 3) (by
    intro j; rw [sum_coal]; fin_cases j <;> simp [gens, X, P, Q, R, Finset.sum_insert] <;>
      linarith)
  have h4 := key false {1, 2, 5} (5 * m + 2) (by
    intro j; rw [sum_coal]; fin_cases j <;> simp [gens, X, P, Q, R, Finset.sum_insert] <;>
      linarith)
  have h5 := key false {1, 2, 4} (5 * m + 2) (by
    intro j; rw [sum_coal]; fin_cases j <;> simp [gens, X, P, Q, R, Finset.sum_insert] <;>
      linarith)
  have h6 := key false {0, 3, 5} (3 * m + 2) (by
    intro j; rw [sum_coal]; fin_cases j <;> simp [gens, X, P, Q, R, Finset.sum_insert] <;>
      linarith)
  have h7 := key false {0, 4, 5} (3 * m + 2) (by
    intro j; rw [sum_coal]; fin_cases j <;> simp [gens, X, P, Q, R, Finset.sum_insert] <;>
      linarith)
  have h8 := key false {1, 3, 4, 5} (5 * m + 3) (by
    intro j; rw [sum_coal]; fin_cases j <;> simp [gens, X, P, Q, R, Finset.sum_insert] <;>
      linarith)
  simp only [sum_coal, if_true, Bool.false_eq_true, if_false, zero_add] at h1 h2 h3 h4 h5 h6 h7 h8
  simp [Finset.sum_insert] at h1 h2 h3 h4 h5 h6 h7 h8
  refine ⟨hnn, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith⟩

/-- **Leximin.** `Lmin(v_m) = X`. -/
theorem X_leximin (hm : 1 ≤ m) : IsLeximin (core (vH m)) (X m) := by
  have hmq : (1 : ℚ) ≤ m := by exact_mod_cast hm
  refine ⟨gen_mem_core _ (gens_total m) 0, fun y hy hne e => ?_⟩
  obtain ⟨hnn, ht, h1, h2, h3, h4, h5, h6, h7, h8⟩ := coreH_facts m hm hy
  have hX1 : ∀ i, 1 ≤ X m i := by
    rintro (w | k)
    · simp [X]
    · fin_cases k <;> simp [X] <;> linarith
  by_cases hA : ∃ i, y i < 1
  · obtain ⟨i0, -, hi0⟩ := Finset.exists_min_image univ y univ_nonempty
    obtain ⟨i1, hi1⟩ := hA
    have hlt : y i0 < 1 := lt_of_le_of_lt (hi0 i1 (mem_univ _)) hi1
    apply lexLt_sortedUp_of_threshold e (X m) y (y i0)
    · intro i hi; have := hX1 i; linarith
    · intro i hi; have := hi0 i (mem_univ _); linarith
    · intro i hi; have := hX1 i; linarith
    · exact le_rfl
    · have := hX1 i0; linarith
  · push Not at hA
    -- `y(W) ≤ m` and `y ≥ 1` force `y_w = 1` on `W`
    have hWle : ∑ w, y (Sum.inl w) ≤ m := by linarith
    have hWw : ∀ w, y (Sum.inl w) = 1 := by
      have hsum : ∑ w, (y (Sum.inl w) - 1) = 0 := by
        apply le_antisymm
        · rw [Finset.sum_sub_distrib]; simp; linarith
        · exact Finset.sum_nonneg fun w _ => by linarith [hA (Sum.inl w)]
      intro w
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => by linarith [hA (Sum.inl w)])).mp
        hsum w (mem_univ _)
      linarith
    have hW : ∑ w, y (Sum.inl w) = m := by simp [hWw]
    have hb1 := hA (Sum.inr 0); have hc1 := hA (Sum.inr 1); have hd1 := hA (Sum.inr 2)
    have he1 := hA (Sum.inr 3); have he'1 := hA (Sum.inr 4); have hg1 := hA (Sum.inr 5)
    have eg : y (Sum.inr 5) = 1 := by linarith
    have ee : y (Sum.inr 3) = 1 := by linarith
    have ee' : y (Sum.inr 4) = 1 := by linarith
    have ed : y (Sum.inr 2) = 1 := by linarith
    have hb : y (Sum.inr 0) ≤ 3 * m := by linarith
    have hc : y (Sum.inr 1) = 8 * m - y (Sum.inr 0) := by linarith
    have hblt : y (Sum.inr 0) < 3 * m := by
      rcases lt_or_eq_of_le hb with h | h
      · exact h
      · exfalso; apply hne; funext i
        rcases i with w | k
        · simp [X, hWw]
        · fin_cases k <;> simp [X] <;> linarith
    apply lexLt_sortedUp_of_threshold e (X m) y (y (Sum.inr 0))
    · rintro (w | k) hi
      · simp [X, hWw]
      · fin_cases k <;> simp [X] at hi ⊢ <;> linarith
    · rintro (w | k) hi
      · simp [X, hWw]
      · fin_cases k <;> simp [X] at hi ⊢ <;> linarith
    · rintro (w | k) hi
      · simp [hWw]; linarith
      · fin_cases k <;> simp [X] at hi ⊢ <;> linarith
    · exact le_rfl
    · simp [X]; exact hblt

/-- Weights writing `zH` as a convex combination of `X, P, Q, R`. -/
def lamH : Fin 4 → ℚ :=
  ![dlt m, (3 * m + 1) * (5 * m - 1) / (5 * m * (7 * m + 1)), 0,
    4 * (5 * m - 1) / (5 * (7 * m + 1))]

lemma zH_eq (hm : 1 ≤ m) : zH m = fun i => ∑ j, lamH m j * gens m j i := by
  have hmq : (1 : ℚ) ≤ m := by exact_mod_cast hm
  have h0 : (m : ℚ) ≠ 0 := by positivity
  have h1 : (7 * m + 1 : ℚ) ≠ 0 := by positivity
  funext i
  rcases i with w | k
  · simp [zH, lamH, gens, X, P, Q, R, Fin.sum_univ_four]
  · fin_cases k <;> simp [zH, lamH, gens, X, P, Q, R, Fin.sum_univ_four, Lval, dlt] <;>
      field_simp <;> ring

theorem zH_mem (hm : 1 ≤ m) : zH m ∈ core (vH m) := by
  have hmq : (1 : ℚ) ≤ m := by exact_mod_cast hm
  rw [zH_eq m hm]
  apply comb_mem_core _ (gens_total m)
  · intro j
    have : (0 : ℚ) ≤ 5 * m - 1 := by linarith
    fin_cases j <;> simp [lamH, dlt] <;> positivity
  · have h0 : (m : ℚ) ≠ 0 := by positivity
    have h1 : (7 * m + 1 : ℚ) ≠ 0 := by positivity
    simp [lamH, Fin.sum_univ_four, dlt]
    field_simp; ring

set_option maxHeartbeats 2000000 in
/-- **Leximax.** `Lmax(v_m) = zH`. -/
theorem zH_leximax (hm : 1 ≤ m) : IsLeximax (core (vH m)) (zH m) := by
  have hmq : (1 : ℚ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℚ) < m := by linarith
  have hinv : dlt m ≤ 1 / 5 := by
    rw [dlt, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hinv0 : 0 < dlt m := by rw [dlt]; positivity
  refine ⟨zH_mem m hm, fun y hy hne e => ?_⟩
  obtain ⟨hnn, ht, h1, h2, h3, h4, h5, h6, h7, h8⟩ := coreH_facts m hm hy
  have hzL : ∀ i, zH m i ≤ Lval m := by
    rintro (w | k)
    · simp [zH, Lval]; linarith
    · fin_cases k <;> simp [zH, Lval] <;> linarith
  by_cases hA : ∃ i, Lval m < y i
  · obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image univ y univ_nonempty
    obtain ⟨i1, hi1⟩ := hA
    have hlt : Lval m < y i0 := lt_of_lt_of_le hi1 (hi0 i1 (mem_univ _))
    apply lexLt_sortedDown_of_threshold e (zH m) y (y i0)
    · intro i hi; have := hzL i; linarith
    · intro i hi; have := hi0 i (mem_univ _); linarith
    · intro i hi; have := hzL i; linarith
    · exact le_rfl
    · have := hzL i0; linarith
  push Not at hA
  have hc := hA (Sum.inr 1); have hd := hA (Sum.inr 2); have he := hA (Sum.inr 3)
  have he' := hA (Sum.inr 4)
  simp only [Lval] at hc hd he he'
  have ec : y (Sum.inr 1) = (10 * m + 3) / 5 := by linarith
  have ed : y (Sum.inr 2) = (10 * m + 3) / 5 := by linarith
  have ee : y (Sum.inr 3) = (10 * m + 3) / 5 := by linarith
  have ee' : y (Sum.inr 4) = (10 * m + 3) / 5 := by linarith
  have hg : (5 * m + 4) / 5 ≤ y (Sum.inr 5) := by linarith
  have hb : 3 / 5 ≤ y (Sum.inr 0) := by linarith
  have hWsum : ∑ w, y (Sum.inl w) = (5 * m + 8) / 5 - y (Sum.inr 0) - y (Sum.inr 5) := by
    linarith
  have hWw : ∀ w, y (Sum.inl w) ≤ ∑ w, y (Sum.inl w) := fun w =>
    Finset.single_le_sum (f := fun w => y (Sum.inl w)) (fun w _ => hnn _) (mem_univ w)
  -- agreement on the four players at level `L`
  have hmid : ∀ k : Fin 6, k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 → y (Sum.inr k) = zH m (Sum.inr k) := by
    intro k hk
    rcases hk with rfl | rfl | rfl | rfl <;> simp [zH, Lval] <;> linarith
  rcases lt_or_eq_of_le hg with hg' | hg'
  · -- B1: `y_g > (5m+4)/5`
    apply lexLt_sortedDown_of_threshold e (zH m) y (y (Sum.inr 5))
    · rintro (w | k) hi
      · simp [zH] at hi; linarith
      · fin_cases k <;> simp [zH, Lval] at hi ⊢ <;> linarith
    · rintro (w | k) hi
      · have := hWw w; linarith
      · fin_cases k <;> simp [zH, Lval] at hi ⊢ <;> linarith
    · rintro (w | k) hi
      · simp [zH] at hi; linarith
      · fin_cases k <;> simp [zH, Lval] at hi ⊢ <;> linarith
    · exact le_rfl
    · simp [zH]; exact hg'
  · -- `y_g = (5m+4)/5`
    rcases lt_or_eq_of_le hb with hb' | hb'
    · -- B2a: `y_b > 3/5`
      apply lexLt_sortedDown_of_threshold e (zH m) y (y (Sum.inr 0))
      · rintro (w | k) hi
        · simp [zH] at hi; linarith
        · fin_cases k <;> simp [zH, Lval] at hi ⊢ <;> linarith
      · rintro (w | k) hi
        · have := hWw w; linarith
        · fin_cases k <;> simp [zH, Lval] at hi ⊢ <;> linarith
      · rintro (w | k) hi
        · simp [zH] at hi; linarith
        · fin_cases k <;> simp [zH, Lval] at hi ⊢ <;> linarith
      · exact le_rfl
      · simp [zH]; exact hb'
    · -- B2b: `y_b = 3/5`, so `y(W) = 1/5` and some `y_w > 1/(5m)`
      have hW : ∑ w, y (Sum.inl w) = 1 / 5 := by rw [hWsum, ← hg', ← hb']; ring
      have hex : ∃ w, dlt m < y (Sum.inl w) := by
        by_contra hno
        push Not at hno
        have hall : ∀ w, y (Sum.inl w) = dlt m := by
          by_contra hne'
          push Not at hne'
          obtain ⟨w0, hw0⟩ := hne'
          have hlt : ∑ w, y (Sum.inl w) < ∑ _w : Fin m, dlt m :=
            Finset.sum_lt_sum (fun w _ => hno w) ⟨w0, mem_univ _, lt_of_le_of_ne (hno w0) hw0⟩
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
          rw [hW] at hlt
          have : (m : ℚ) * dlt m = 1 / 5 := by rw [dlt]; field_simp
          linarith
        apply hne; funext i
        rcases i with w | k
        · simp [zH, hall w]
        · fin_cases k <;> simp [zH, Lval] <;> linarith
      have hne0 : (univ : Finset (Fin m)).Nonempty := by
        obtain ⟨w, -⟩ := hex; exact ⟨w, mem_univ _⟩
      obtain ⟨w0, -, hw0⟩ := Finset.exists_max_image univ (fun w => y (Sum.inl w)) hne0
      obtain ⟨w1, hw1⟩ := hex
      have hlt : dlt m < y (Sum.inl w0) := lt_of_lt_of_le hw1 (hw0 w1 (mem_univ _))
      apply lexLt_sortedDown_of_threshold e (zH m) y (y (Sum.inl w0))
      · rintro (w | k) hi
        · simp [zH] at hi; linarith
        · fin_cases k <;> simp [zH, Lval] at hi ⊢ <;> linarith
      · rintro (w | k) hi
        · have := hw0 w (mem_univ _); linarith
        · fin_cases k <;> simp [zH, Lval] at hi ⊢ <;> linarith
      · rintro (w | k) hi
        · simp [zH] at hi; linarith
        · fin_cases k <;> simp [zH, Lval] at hi ⊢ <;> linarith
      · exact le_rfl
      · simp [zH]; exact hlt

/-- `‖X - z‖₁ = 14(5m-1)/5`. -/
theorem distH (hm : 1 ≤ m) : l1dist (X m) (zH m) = 14 * (5 * m - 1) / 5 := by
  have hmq : (1 : ℚ) ≤ m := by exact_mod_cast hm
  have h0 : (m : ℚ) ≠ 0 := by positivity
  have hw : |1 - dlt m| = 1 - dlt m := by
    apply abs_of_nonneg
    rw [dlt, sub_nonneg, div_le_one (by positivity)]; linarith
  have a1 : |3 * (m : ℚ) - 3 / 5| = 3 * m - 3 / 5 := abs_of_nonneg (by linarith)
  have a2 : |5 * (m : ℚ) - (10 * m + 3) / 5| = 5 * m - (10 * m + 3) / 5 :=
    abs_of_nonneg (by linarith)
  have a3 : |1 - (10 * (m : ℚ) + 3) / 5| = (10 * m + 3) / 5 - 1 := by
    rw [abs_of_nonpos (by linarith)]; ring
  have a4 : |1 - (5 * (m : ℚ) + 4) / 5| = (5 * m + 4) / 5 - 1 := by
    rw [abs_of_nonpos (by linarith)]; ring
  rw [l1dist, sum_pl]
  simp [X, zH, Lval]
  rw [hw, a1, a2, a3, a4, dlt]
  field_simp
  ring

/-- **Proposition (a).** `ρ(v_m) = 14(5m-1)/(5(9m+4))`. -/
theorem rhoH (hm : 1 ≤ m) :
    l1dist (X m) (zH m) / vH m univ = 14 * (5 * m - 1) / (5 * (9 * m + 4)) := by
  rw [distH m hm, vH_total]
  have : (9 * m + 4 : ℚ) ≠ 0 := by positivity
  field_simp

/-- The seven-player game `H_7 = v_1`: `ρ = 56/65`. -/
theorem rhoH7 : l1dist (X 1) (zH 1) / vH 1 univ = 56 / 65 := by
  rw [rhoH 1 le_rfl]; norm_num

/-- Remark `rem:moderate`: the values of `ρ(v_m)` for `n = 7, …, 13` (`m = 1, …, 7`). -/
theorem rhoH_table :
    l1dist (X 1) (zH 1) / vH 1 univ = 56 / 65 ∧ l1dist (X 2) (zH 2) / vH 2 univ = 63 / 55 ∧
    l1dist (X 3) (zH 3) / vH 3 univ = 196 / 155 ∧ l1dist (X 4) (zH 4) / vH 4 univ = 133 / 100 ∧
    l1dist (X 5) (zH 5) / vH 5 univ = 48 / 35 ∧ l1dist (X 6) (zH 6) / vH 6 univ = 7 / 5 ∧
    l1dist (X 7) (zH 7) / vH 7 univ = 476 / 335 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [rhoH _ (by norm_num)] <;> norm_num

/-- Summary for `n = m + 6 ≥ 7` players: an exact game with zero singleton worths
whose leximin and leximax core allocations are at relative `ℓ¹` distance
`14(5m-1)/(5(9m+4))`, i.e. `14(5n-31)/(5(9n-50))`. -/
theorem family_summary (hm : 1 ≤ m) :
    Fintype.card (Pl m) = m + 6 ∧ IsExact (vH m) ∧ (∀ i, vH m {i} = 0) ∧
    IsLeximin (core (vH m)) (X m) ∧ IsLeximax (core (vH m)) (zH m) ∧
    l1dist (X m) (zH m) / vH m univ = 14 * (5 * m - 1) / (5 * (9 * m + 4)) :=
  ⟨by simp, vH_exact m, vH_singleton m, X_leximin m hm, zH_leximax m hm, rhoH m hm⟩

end LexCore.Hm
