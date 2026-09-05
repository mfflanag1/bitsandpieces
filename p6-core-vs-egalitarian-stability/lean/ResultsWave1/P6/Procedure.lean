import Mathlib

/-!
# The procedural egalitarian claims (Section 2.2 of the P6 note)

A game on the player set `Fin n` is a function `Finset (Fin n) → K` (the value at `∅`
plays no role in the procedure).  We follow the definition in Section 2.2 verbatim:

* round `k ≥ 1` starts from the set `P^{k-1}` of fixed players and their claims `γ`;
* `χ_i^k(S)` is `γ_i` for `i ∈ S ∩ P^{k-1}` and the equal share
  `(v(S) - Σ_{j ∈ S ∩ P^{k-1}} γ_j) / |S \ P^{k-1}|` for `i ∈ S \ P^{k-1}`;
* `m_i^k = max_{T ∋ i} χ_i^k(T)`;
* `A^k` is the set of nonempty `S` with `Σ_{i∈S} χ_i^k(S) = v(S)` and
  `χ_i^k(S) = m_i^k` for all `i ∈ S`;
* `P^k = ⋃ A^k`, and `γ_i := m_i^k` for `i ∈ P^k \ P^{k-1}`;
* the procedure ends in the first round `k̄ ≥ 1` with `P^{k̄} = N`, the claims are `γ`
  after round `k̄`, and the game is egalitarian stable iff `N ∈ A^{k̄}`.

The definitions are computable, so for rational games every round can be evaluated
by `decide +kernel` (kernel reduction; no `native_decide`).
-/

namespace P6

open Finset

set_option linter.unusedSectionVars false

variable {n : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The state after a round: the fixed players and their claims (entries of `γ`
outside `P` are irrelevant). -/
structure State (n : ℕ) (K : Type*) where
  P : Finset (Fin n)
  γ : Fin n → K

/-- `χ_i(S)` given the state at the start of the round. -/
def chi (v : Finset (Fin n) → K) (st : State n K) (S : Finset (Fin n)) (i : Fin n) : K :=
  if i ∈ st.P then st.γ i
  else (v S - ∑ j ∈ S ∩ st.P, st.γ j) / ((S \ st.P).card : K)

lemma containing_nonempty (i : Fin n) :
    (univ.filter (fun T : Finset (Fin n) => i ∈ T)).Nonempty :=
  ⟨{i}, by simp⟩

/-- `m_i = max_{T ∋ i} χ_i(T)`. -/
def mx (v : Finset (Fin n) → K) (st : State n K) (i : Fin n) : K :=
  (univ.filter (fun T : Finset (Fin n) => i ∈ T)).sup' (containing_nonempty i)
    (fun T => chi v st T i)

/-- The admissible collection of the round. -/
def adm (v : Finset (Fin n) → K) (st : State n K) : Finset (Finset (Fin n)) :=
  univ.filter (fun S => S.Nonempty ∧ ∑ i ∈ S, chi v st S i = v S ∧
    ∀ i ∈ S, chi v st S i = mx v st i)

/-- One round: `P^k = ⋃ A^k`; newly fixed players get `γ_i = m_i`. -/
def step (v : Finset (Fin n) → K) (st : State n K) : State n K :=
  ⟨(adm v st).sup id, fun i =>
    if i ∈ (adm v st).sup id ∧ i ∉ st.P then mx v st i else st.γ i⟩

/-- `P^0 = ∅`. -/
def init : State n K := ⟨∅, fun _ => 0⟩

/-- The state after round `k`. -/
def round (v : Finset (Fin n) → K) : ℕ → State n K
  | 0 => init
  | k + 1 => step v (round v k)

/-- The admissible collection `A^k` of round `k ≥ 1`. -/
def admColl (v : Finset (Fin n) → K) (k : ℕ) : Finset (Finset (Fin n)) :=
  adm v (round v (k - 1))

/-- `k` is the terminal round `k̄`: the first round `k ≥ 1` with `P^k = N`. -/
def IsTerminal (v : Finset (Fin n) → K) (k : ℕ) : Prop :=
  1 ≤ k ∧ (round v k).P = univ ∧ ∀ j, 1 ≤ j → j < k → (round v j).P ≠ univ

/-- Egalitarian stability: the grand coalition is admissible in the terminal round. -/
def EgalitarianStable (v : Finset (Fin n) → K) : Prop :=
  ∃ k, IsTerminal v k ∧ (univ : Finset (Fin n)) ∈ admColl v k

/-- The egalitarian claims `γ̂`, given the terminal round `k`. -/
def claims (v : Finset (Fin n) → K) (k : ℕ) : Fin n → K := (round v k).γ

lemma IsTerminal.unique {v : Finset (Fin n) → K} {k k' : ℕ}
    (h : IsTerminal v k) (h' : IsTerminal v k') : k = k' := by
  rcases lt_trichotomy k k' with hlt | heq | hgt
  · exact absurd h.2.1 (h'.2.2 k h.1 hlt)
  · exact heq
  · exact absurd h'.2.1 (h.2.2 k' h'.1 hgt)

/-- **Lemma 1** (in the sharper form `γ̂(N) ≠ v(N)`): if the claims do not sum to
`v(N)`, the game is not egalitarian stable. -/
theorem not_stable_of_claims_sum_ne {v : Finset (Fin n) → K} {k : ℕ}
    (hk : IsTerminal v k) (hsum : ∑ i, claims v k i ≠ v univ) :
    ¬ EgalitarianStable v := by
  rintro ⟨k', hk', hN⟩
  obtain rfl := hk'.unique hk
  obtain ⟨j, rfl⟩ : ∃ j, k' = j + 1 := ⟨k' - 1, by have := hk'.1; omega⟩
  apply hsum
  simp only [admColl, Nat.add_sub_cancel] at hN
  set st := round v j
  have hN' := (mem_filter.mp hN).2
  have hall : ∀ i, claims v (j + 1) i = chi v st univ i := by
    intro i
    have hiP : i ∈ (adm v st).sup id :=
      (le_sup (f := id) hN : (univ : Finset (Fin n)) ≤ (adm v st).sup id) (mem_univ i)
    have hc : claims v (j + 1) i = (step v st).γ i := rfl
    rw [hc]
    by_cases hi : i ∈ st.P
    · have h1 : (step v st).γ i = st.γ i := if_neg (fun h => h.2 hi)
      rw [h1]
      simp [chi, hi]
    · have h1 : (step v st).γ i = mx v st i := if_pos ⟨hiP, hi⟩
      rw [h1]
      exact (hN'.2.2 i (mem_univ i)).symm
  simp only [hall]
  exact hN'.2.1

/-- **Lemma 1** as stated: `γ̂(N) > v(N)` implies not egalitarian stable. -/
theorem not_stable_of_claims_sum_gt {v : Finset (Fin n) → K} {k : ℕ}
    (hk : IsTerminal v k) (hsum : v univ < ∑ i, claims v k i) :
    ¬ EgalitarianStable v :=
  not_stable_of_claims_sum_ne hk (ne_of_gt hsum)

/-! ## The remark after Corollary 2: `g - x` is egalitarian stable for `x ∈ Core(g)` -/

/-- If every worth is `≤ 0` and `h(N) = 0` (and `n ≥ 1`), the procedure ends after
round 1 with `N` admissible. -/
theorem stable_of_nonpos (hn : 0 < n) (h : Finset (Fin n) → K)
    (hle : ∀ S, h S ≤ 0) (hN : h univ = 0) : EgalitarianStable h := by
  have hchi : ∀ S i, chi h init S i = h S / (S.card : K) := by
    intro S i; simp [chi, init]
  have hmx : ∀ i, mx h init i = 0 := by
    intro i
    apply le_antisymm
    · apply sup'_le
      intro T _
      rw [hchi]
      exact div_nonpos_of_nonpos_of_nonneg (hle T) (Nat.cast_nonneg _)
    · have : chi h init univ i ≤ mx h init i :=
        le_sup' (fun T => chi h init T i) (by simp)
      rw [hchi, hN, zero_div] at this
      exact this
  have hmem : (univ : Finset (Fin n)) ∈ adm h init := by
    refine mem_filter.mpr ⟨mem_univ _, ⟨⟨⟨0, hn⟩, mem_univ _⟩, ?_, ?_⟩⟩
    · simp [hchi, hN]
    · intro i _; rw [hchi, hmx, hN, zero_div]
  have hP1 : (round h 1).P = univ := by
    apply eq_univ_of_forall
    intro i
    exact (le_sup (f := id) hmem : (univ : Finset (Fin n)) ≤ (adm h init).sup id)
      (mem_univ i)
  refine ⟨1, ⟨le_refl 1, hP1, fun j hj hj' => by omega⟩, ?_⟩
  simpa [admColl, round] using hmem

/-! ## Rational games: the procedure commutes with `ℚ → ℝ` -/

/-- A rational game viewed as a real game. -/
def castGame (v : Finset (Fin n) → ℚ) : Finset (Fin n) → ℝ := fun S => (v S : ℝ)

def castState (st : State n ℚ) : State n ℝ := ⟨st.P, fun i => (st.γ i : ℝ)⟩

lemma chi_cast (v : Finset (Fin n) → ℚ) (st : State n ℚ) (S : Finset (Fin n)) (i : Fin n) :
    chi (castGame v) (castState st) S i = ((chi v st S i : ℚ) : ℝ) := by
  unfold chi castGame castState
  split_ifs <;> push_cast <;> rfl

lemma mx_cast (v : Finset (Fin n) → ℚ) (st : State n ℚ) (i : Fin n) :
    mx (castGame v) (castState st) i = ((mx v st i : ℚ) : ℝ) := by
  unfold mx
  rw [Finset.apply_sup'_eq_sup'_comp (containing_nonempty i) (fun q : ℚ => (q : ℝ))
    (fun a b => Monotone.map_sup Rat.cast_mono a b)]
  congr 1
  funext T
  exact chi_cast v st T i

lemma adm_cast (v : Finset (Fin n) → ℚ) (st : State n ℚ) :
    adm (castGame v) (castState st) = adm v st := by
  unfold adm
  apply Finset.filter_congr
  intro S _
  simp only [chi_cast, mx_cast]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_, fun i hi => ?_⟩
    · have : ((∑ i ∈ S, chi v st S i : ℚ) : ℝ) = (v S : ℝ) := by
        push_cast; exact h2
      exact_mod_cast this
    · exact_mod_cast h3 i hi
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_, fun i hi => ?_⟩
    · unfold castGame; rw [← h2]; push_cast; rfl
    · rw [h3 i hi]

lemma step_cast (v : Finset (Fin n) → ℚ) (st : State n ℚ) :
    step (castGame v) (castState st) = castState (step v st) := by
  unfold step
  rw [adm_cast]
  simp only [mx_cast]
  simp only [castState]
  congr 1
  funext i
  split_ifs <;> rfl

lemma round_cast (v : Finset (Fin n) → ℚ) (k : ℕ) :
    round (castGame v) k = castState (round v k) := by
  induction k with
  | zero => simp [round, init, castState]
  | succ k ih => simp only [round, ih, step_cast]

lemma isTerminal_cast (v : Finset (Fin n) → ℚ) (k : ℕ) :
    IsTerminal (castGame v) k ↔ IsTerminal v k := by
  simp [IsTerminal, round_cast, castState]

lemma admColl_cast (v : Finset (Fin n) → ℚ) (k : ℕ) :
    admColl (castGame v) k = admColl v k := by
  simp [admColl, round_cast, adm_cast]

lemma claims_cast (v : Finset (Fin n) → ℚ) (k : ℕ) (i : Fin n) :
    claims (castGame v) k i = ((claims v k i : ℚ) : ℝ) := by
  simp [claims, round_cast, castState]

/-- Egalitarian stability of a rational game is the same whether it is read over `ℚ`
or over `ℝ`. -/
theorem egalitarianStable_cast (v : Finset (Fin n) → ℚ) :
    EgalitarianStable (castGame v) ↔ EgalitarianStable v := by
  simp [EgalitarianStable, isTerminal_cast, admColl_cast]

end P6
