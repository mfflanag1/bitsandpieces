import ExactGamesLeximin.ExactGames.Basic

/-!
# The leximin core allocation and Lemma 3.3 (stage-by-stage verification)

`theta x` lists the coordinates of `x` in nondecreasing order; lists are compared in the
lexicographic order `<` of `List ℝ` (`List.Lex (· < ·)`).  `IsLmin v ψ` says that `ψ` is
the leximin core allocation: `ψ ∈ Core(v)` and `θ(x) <_lex θ(ψ)` for every other core
allocation `x` (so `θ(ψ)` is the unique lexicographic maximum).
-/

namespace ExactGames

open Finset

variable {n : ℕ}

/-- `θ(x)`: the coordinates of `x` in nondecreasing order. -/
noncomputable def theta (x : Fin n → ℝ) : List ℝ := (List.ofFn x).mergeSort (fun a b => decide (a ≤ b))

/-- `ψ = Lmin(v)`. -/
def IsLmin (v : Finset (Fin n) → ℝ) (ψ : Fin n → ℝ) : Prop :=
  ψ ∈ Core v ∧ ∀ x ∈ Core v, x ≠ ψ → theta x < theta ψ

lemma theta_sorted (x : Fin n → ℝ) : (theta x).Pairwise (· ≤ ·) := by
  have := List.pairwise_mergeSort (le := fun a b : ℝ => decide (a ≤ b))
    (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; exact le_trans hab hbc)
    (fun a b => by simpa using le_total a b) (List.ofFn x)
  exact this.imp (fun h => by simpa using h)

lemma theta_perm (x : Fin n → ℝ) : (theta x).Perm (List.ofFn x) := List.mergeSort_perm _ _

lemma theta_length (x : Fin n → ℝ) : (theta x).length = n := by
  rw [(theta_perm x).length_eq, List.length_ofFn]

/-- In a sorted list, the `j`-th entry is `< c` iff fewer than ... i.e. iff `j` is below
the number of entries `< c`. -/
lemma sorted_getElem_lt_iff : ∀ (l : List ℝ), l.Pairwise (· ≤ ·) → ∀ (c : ℝ) (j : ℕ)
    (hj : j < l.length), l[j] < c ↔ j < l.countP (fun a => decide (a < c))
  | [], _, _, _, hj => absurd hj (by simp)
  | a :: l, h, c, j, hj => by
    rw [List.pairwise_cons] at h
    by_cases ha : a < c
    · rw [List.countP_cons_of_pos (by simpa using ha)]
      cases j with
      | zero => simp [ha]
      | succ j =>
        simp only [List.getElem_cons_succ]
        rw [sorted_getElem_lt_iff l h.2 c j (by simpa using hj)]
        omega
    · have h0 : l.countP (fun b => decide (b < c)) = 0 := by
        rw [List.countP_eq_zero]
        intro b hb
        have := h.1 b hb
        simp only [decide_eq_true_eq]
        intro hbc; exact ha (lt_of_le_of_lt this hbc)
      rw [List.countP_cons_of_neg (by simpa using ha), h0]
      cases j with
      | zero => simp [ha]
      | succ j =>
        have hjl : j < l.length := by simp at hj; omega
        simp only [List.getElem_cons_succ]
        have hmem : l[j]'hjl ∈ l := List.getElem_mem _
        have := h.1 _ hmem
        simp only [Nat.not_lt_zero, iff_false, not_lt]
        exact le_trans (not_lt.mp ha) this

lemma countP_theta (x : Fin n → ℝ) (p : ℝ → Bool) :
    (theta x).countP p = (List.ofFn x).countP p := (theta_perm x).countP_eq p

lemma countP_ofFn_le {x y : Fin n → ℝ} {p q : ℝ → Bool} (h : ∀ i, p (x i) → q (y i)) :
    (List.ofFn x).countP p ≤ (List.ofFn y).countP q := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.countP_cons, List.countP_cons]
    have := ih (x := fun i => x i.succ) (y := fun i => y i.succ) (fun i => h i.succ)
    have h0 := h 0
    cases hp : p (x 0) <;> cases hq : q (y 0) <;> simp only [Bool.false_eq_true,
      if_false, if_true, add_zero] <;> first | omega | (have := h0 hp; simp_all)

lemma countP_ofFn_lt {x y : Fin n → ℝ} {p q : ℝ → Bool} (h : ∀ i, p (x i) → q (y i))
    (c : Fin n) (hc1 : p (x c) = false) (hc2 : q (y c)) :
    (List.ofFn x).countP p < (List.ofFn y).countP q := by
  induction n with
  | zero => exact c.elim0
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.countP_cons, List.countP_cons]
    have hle := countP_ofFn_le (x := fun i => x i.succ) (y := fun i => y i.succ)
      (p := p) (q := q) (fun i => h i.succ)
    cases c using Fin.cases with
    | zero =>
      simp [hc1, hc2]
      omega
    | succ c =>
      have := ih (x := fun i => x i.succ) (y := fun i => y i.succ) (fun i => h i.succ) c hc1 hc2
      have h0 := h 0
      cases hp : p (x 0) <;> cases hq : q (y 0) <;> simp only [Bool.false_eq_true,
        if_false, if_true, add_zero] <;> first | omega | (have := h0 hp; simp_all)

/-- First-difference criterion for the lexicographic order. -/
lemma lex_of_first_diff : ∀ (l₁ l₂ : List ℝ) (k : ℕ) (h₁ : k < l₁.length) (h₂ : k < l₂.length),
    (∀ j (hj₁ : j < l₁.length) (hj₂ : j < l₂.length), j < k → l₁[j] = l₂[j]) →
    l₁[k] < l₂[k] → List.Lex (· < ·) l₁ l₂
  | [], _, _, h₁, _, _, _ => absurd h₁ (by simp)
  | _ :: _, [], _, _, h₂, _, _ => absurd h₂ (by simp)
  | a :: l₁, b :: l₂, 0, _, _, _, hk => List.Lex.rel (by simpa using hk)
  | a :: l₁, b :: l₂, k + 1, h₁, h₂, heq, hk => by
    have hab : a = b := heq 0 (by simp) (by simp) (by omega)
    subst hab
    apply List.Lex.cons
    apply lex_of_first_diff l₁ l₂ k (by simpa using h₁) (by simpa using h₂)
    · intro j hj₁ hj₂ hjk
      exact heq (j + 1) (by simpa using hj₁) (by simpa using hj₂) (by omega)
    · exact hk

/-- The key step of Lemma 3.3: if `x = ψ` on `{ψ < μ}` and some `c` with `ψ_c ≥ μ` has
`x_c < μ`, then `θ(x) <_lex θ(ψ)`. -/
theorem theta_lt_of_drop {x ψ : Fin n → ℝ} {μ : ℝ} (hlow : ∀ i, ψ i < μ → x i = ψ i)
    {c : Fin n} (hc1 : μ ≤ ψ c) (hc2 : x c < μ) : theta x < theta ψ := by
  set lx := theta x with hlx
  set lψ := theta ψ with hlψ
  have sx := theta_sorted x
  have sψ := theta_sorted ψ
  have Lx : lx.length = n := theta_length x
  have Lψ : lψ.length = n := theta_length ψ
  set a := (List.ofFn ψ).countP (fun t => decide (t < μ)) with ha
  have hax : a < (List.ofFn x).countP (fun t => decide (t < μ)) := by
    apply countP_ofFn_lt (c := c)
    · intro i hi
      simp only [decide_eq_true_eq] at hi ⊢
      rw [hlow i hi]; exact hi
    · simpa using hc1
    · simpa using hc2
  have hcount_le : (List.ofFn x).countP (fun t => decide (t < μ)) ≤ n := by
    simpa using List.countP_le_length (l := List.ofFn x) (p := fun t => decide (t < μ))
  have han : a < n := lt_of_lt_of_le hax hcount_le
  -- entries of `lx` with index ≤ a are `< μ`
  have hxlt : ∀ j (hj : j < lx.length), j ≤ a → lx[j] < μ := by
    intro j hj hja
    rw [sorted_getElem_lt_iff lx sx μ j hj, hlx, countP_theta]
    omega
  -- entry `a` of `lψ` is `≥ μ`
  have hψa : ∀ (hj : a < lψ.length), μ ≤ lψ[a] := by
    intro hj
    by_contra hlt
    rw [not_le, sorted_getElem_lt_iff lψ sψ μ a hj, hlψ, countP_theta] at hlt
    omega
  -- order statistics below `a`
  have hle : ∀ j (hj₁ : j < lx.length) (hj₂ : j < lψ.length), j < a → lx[j] ≤ lψ[j] := by
    intro j hj₁ hj₂ hja
    by_contra hlt
    rw [not_le] at hlt
    set c' := lx[j]
    have hc'μ : c' < μ := hxlt j hj₁ hja.le
    have h1 : j < lψ.countP (fun t => decide (t < c')) :=
      (sorted_getElem_lt_iff lψ sψ c' j hj₂).mp hlt
    have h2 : lψ.countP (fun t => decide (t < c')) ≤ lx.countP (fun t => decide (t < c')) := by
      rw [hlψ, hlx, countP_theta, countP_theta]
      apply countP_ofFn_le
      intro i hi
      simp only [decide_eq_true_eq] at hi ⊢
      rw [hlow i (lt_trans hi hc'μ)]; exact hi
    have h3 := (sorted_getElem_lt_iff lx sx c' j hj₁).mpr (by omega)
    exact lt_irrefl _ h3
  -- the first index where they differ
  have hex : ∃ k, ∃ (hk₁ : k < lx.length) (hk₂ : k < lψ.length), lx[k] ≠ lψ[k] :=
    ⟨a, by omega, by omega, ne_of_lt (lt_of_lt_of_le (hxlt a (by omega) le_rfl)
      (hψa (by omega)))⟩
  classical
  let k := Nat.find hex
  obtain ⟨hk₁, hk₂, hkne⟩ := Nat.find_spec hex
  have hka : k ≤ a := by
    apply Nat.find_min'
    exact ⟨by omega, by omega, ne_of_lt (lt_of_lt_of_le (hxlt a (by omega) le_rfl)
      (hψa (by omega)))⟩
  have hbefore : ∀ j (hj₁ : j < lx.length) (hj₂ : j < lψ.length), j < k → lx[j] = lψ[j] := by
    intro j hj₁ hj₂ hjk
    by_contra hne
    exact Nat.find_min hex hjk ⟨hj₁, hj₂, hne⟩
  have hklt : lx[k] < lψ[k] := by
    rcases lt_or_eq_of_le hka with hlt | heq
    · exact lt_of_le_of_ne (hle k hk₁ hk₂ hlt) hkne
    · have e1 := hxlt k hk₁ hka
      have e2 : μ ≤ lψ[k] := by
        have := hψa (by omega)
        simp only [heq]; exact this
      exact lt_of_lt_of_le e1 e2
  exact lex_of_first_diff lx lψ k hk₁ hk₂ hbefore hklt

/-- The hypothesis of Lemma 3.3, in threshold form: for every level `μ` of `ψ`, every
core allocation `x` with `x = ψ` on the strata below `μ` and `x ≥ μ` on the strata at or
above `μ` has `x = μ` on the stratum `{ψ = μ}`. -/
def StagedHyp (v : Finset (Fin n) → ℝ) (ψ : Fin n → ℝ) : Prop :=
  ∀ μ ∈ Set.range ψ, ∀ x ∈ Core v, (∀ i, ψ i < μ → x i = ψ i) → (∀ i, μ ≤ ψ i → μ ≤ x i) →
    ∀ i, ψ i = μ → x i = μ

/-- **Lemma 3.3 (stage-by-stage verification).** If `ψ ∈ Core(v)` satisfies the staged
hypothesis, then `ψ = Lmin(v)`. -/
theorem staged {v : Finset (Fin n) → ℝ} {ψ : Fin n → ℝ} (hψ : ψ ∈ Core v)
    (hst : StagedHyp v ψ) : IsLmin v ψ := by
  refine ⟨hψ, fun x hx hne => ?_⟩
  by_contra hnlt
  classical
  -- the poorest level (under ψ) at which x and ψ differ
  set D := univ.filter (fun i => x i ≠ ψ i) with hD
  have hDne : D.Nonempty := by
    by_contra h
    apply hne
    funext i
    by_contra hi
    exact h ⟨i, by simp [hD, hi]⟩
  obtain ⟨i0, hi0D, hi0min⟩ := D.exists_min_image ψ hDne
  set μ := ψ i0
  have hlow : ∀ i, ψ i < μ → x i = ψ i := by
    intro i hi
    by_contra hne'
    exact absurd (hi0min i (by simp [hD, hne'])) (not_le.mpr hi)
  have hup : ∀ i, μ ≤ ψ i → μ ≤ x i := by
    intro i hi
    by_contra hlt
    exact hnlt (theta_lt_of_drop hlow hi (not_le.mp hlt))
  have := hst μ ⟨i0, rfl⟩ x hx hlow hup i0 rfl
  exact (mem_filter.mp hi0D).2 this

/-- The leximin core allocation is unique. -/
theorem IsLmin.unique {v : Finset (Fin n) → ℝ} {ψ ψ' : Fin n → ℝ} (h : IsLmin v ψ)
    (h' : IsLmin v ψ') : ψ = ψ' := by
  by_contra hne
  exact lt_asymm (h'.2 ψ h.1 hne) (h.2 ψ' h'.1 (Ne.symm hne))

end ExactGames
