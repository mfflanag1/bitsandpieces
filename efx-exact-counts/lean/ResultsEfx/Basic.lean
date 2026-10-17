import Mathlib

/-!
# Exhaustive EFX checks over labelled allocations

Mathematical definitions (`bundle`, `IsEFX0`, `IsEFXChores`, `IsAlphaEFXChores`) are stated
with `Finset` sums over allocations `A : Fin m → Fin n` (good/chore `g` goes to agent `A g`).

For kernel evaluation we also define Boolean checkers on plain lists of naturals and prove
that they agree with the mathematical definitions (`efxGoods_iff`, `choresBad_sound`,
`choresOK_sound`). Finally `card_filter_eq_countP` and `forall_of_all_codes` transfer a
list-level enumeration (`codes n m`, all owner lists) to statements about all allocations.
-/

namespace ResultsEfx

open Finset

variable {n m : ℕ}

/-! ## Mathematical definitions -/

/-- The bundle of agent `j` under the allocation `A`. -/
def bundle (A : Fin m → Fin n) (j : Fin n) : Finset (Fin m) :=
  univ.filter (fun g => A g = j)

/-- EFX₀ for goods with additive valuations `v i g`: for all agents `i ≠ j` and every good
`g` in `j`'s bundle, agent `i` values `j`'s bundle with `g` removed at most as much as her own
bundle. -/
def IsEFX0 (v : Fin n → Fin m → ℕ) (A : Fin m → Fin n) : Prop :=
  ∀ i j, i ≠ j → ∀ g ∈ bundle A j,
    ∑ h ∈ (bundle A j).erase g, v i h ≤ ∑ h ∈ bundle A i, v i h

instance (v : Fin n → Fin m → ℕ) : DecidablePred (IsEFX0 v) := fun A => by
  unfold IsEFX0; infer_instance

/-- EFX for chores with additive costs `c i g`: for all agents `i ≠ j` and every chore `e`
in `i`'s own bundle, `c_i(X_i \ {e}) ≤ c_i(X_j)`. -/
def IsEFXChores (c : Fin n → Fin m → ℕ) (A : Fin m → Fin n) : Prop :=
  ∀ i j, i ≠ j → ∀ e ∈ bundle A i,
    ∑ h ∈ (bundle A i).erase e, c i h ≤ ∑ h ∈ bundle A j, c i h

/-- `α`-EFX for chores: `c_i(X_i \ {e}) ≤ α · c_i(X_j)` for all `i ≠ j`, `e ∈ X_i`. -/
def IsAlphaEFXChores (c : Fin n → Fin m → ℕ) (α : ℚ) (A : Fin m → Fin n) : Prop :=
  ∀ i j, i ≠ j → ∀ e ∈ bundle A i,
    ((∑ h ∈ (bundle A i).erase e, c i h : ℕ) : ℚ) ≤ α * ((∑ h ∈ bundle A j, c i h : ℕ) : ℚ)

/-! ## List-level checkers -/

/-- All owner lists of length `m` with entries `< n`. -/
def codes (n : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | m + 1 => (List.range n).flatMap (fun a => (codes n m).map (a :: ·))

/-- Sum of the entries `x` of a value row whose owner is `j`. -/
def bsum : List ℕ → List ℕ → ℕ → ℕ
  | x :: xs, o :: os, j => (if o = j then x else 0) + bsum xs os j
  | _, _, _ => 0

/-- `p x` holds for every value `x` whose owner is `j`. -/
def allIn (p : ℕ → Bool) : List ℕ → List ℕ → ℕ → Bool
  | x :: xs, o :: os, j => (!(o == j) || p x) && allIn p xs os j
  | _, _, _ => true

/-- `p x` holds for some value `x` whose owner is `j`. -/
def anyIn (p : ℕ → Bool) : List ℕ → List ℕ → ℕ → Bool
  | x :: xs, o :: os, j => ((o == j) && p x) || anyIn p xs os j
  | _, _, _ => false

/-- Goods: agent `i` (value row `vi`) does not strongly envy agent `j`. -/
def goodsPair (vi os : List ℕ) (i j : ℕ) : Bool :=
  allIn (fun x => Nat.ble (bsum vi os j) (bsum vi os i + x)) vi os j

/-- Goods EFX₀ check of an owner list. -/
def efxGoods (V : List (List ℕ)) (n : ℕ) (os : List ℕ) : Bool :=
  (List.range n).all fun i => (List.range n).all fun j =>
    i == j || goodsPair (V.getD i []) os i j

/-- Chores: some pair `i ≠ j` and chore `e ∈ X_i` with residual `r = c_i(X_i) - c_i(e) > 0`
and `p · c_i(X_j) ≤ q · r`, i.e. the EFX ratio is at least `p/q`. -/
def choresBad (p q : ℕ) (C : List (List ℕ)) (n : ℕ) (os : List ℕ) : Bool :=
  (List.range n).any fun i => (List.range n).any fun j => !(i == j) &&
    anyIn (fun x => Nat.blt x (bsum (C.getD i []) os i) &&
      Nat.ble (p * bsum (C.getD i []) os j) (q * (bsum (C.getD i []) os i - x)))
      (C.getD i []) os i

/-- Chores: the allocation is `p/q`-EFX (`q · r ≤ p · c_i(X_j)` for all pairs and chores). -/
def choresOK (p q : ℕ) (C : List (List ℕ)) (n : ℕ) (os : List ℕ) : Bool :=
  (List.range n).all fun i => (List.range n).all fun j => i == j ||
    allIn (fun x => Nat.ble (q * (bsum (C.getD i []) os i - x)) (p * bsum (C.getD i []) os j))
      (C.getD i []) os i

/-- Owner list of an allocation. -/
def enc (A : Fin m → Fin n) : List ℕ := List.ofFn (fun g => (A g : ℕ))

/-! ## Agreement lemmas -/

theorem bsum_ofFn (f a : Fin m → ℕ) (j : ℕ) :
    bsum (List.ofFn f) (List.ofFn a) j = ∑ g, if a g = j then f g else 0 := by
  induction m with
  | zero => simp [bsum]
  | succ k ih =>
    rw [List.ofFn_succ, List.ofFn_succ, bsum, ih, Fin.sum_univ_succ]

theorem allIn_ofFn (p : ℕ → Bool) (f a : Fin m → ℕ) (j : ℕ) :
    allIn p (List.ofFn f) (List.ofFn a) j = true ↔ ∀ g, a g = j → p (f g) = true := by
  induction m with
  | zero => simp [allIn]
  | succ k ih =>
    rw [List.ofFn_succ, List.ofFn_succ, allIn, Bool.and_eq_true, ih, Fin.forall_fin_succ]
    simp only [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne]
    constructor
    · rintro ⟨h0, h⟩
      refine ⟨fun e => ?_, h⟩
      rcases h0 with h0 | h0
      · exact absurd e h0
      · exact h0
    · rintro ⟨h0, h⟩
      refine ⟨?_, h⟩
      by_cases e : a 0 = j
      · exact Or.inr (h0 e)
      · exact Or.inl e

theorem anyIn_ofFn (p : ℕ → Bool) (f a : Fin m → ℕ) (j : ℕ) :
    anyIn p (List.ofFn f) (List.ofFn a) j = true ↔ ∃ g, a g = j ∧ p (f g) = true := by
  induction m with
  | zero => simp [anyIn]
  | succ k ih =>
    rw [List.ofFn_succ, List.ofFn_succ, anyIn, Bool.or_eq_true, ih, Fin.exists_fin_succ]
    simp only [Bool.and_eq_true, beq_iff_eq]

theorem sum_bundle (A : Fin m → Fin n) (w : Fin m → ℕ) (j : Fin n) :
    (∑ g, if (A g : ℕ) = (j : ℕ) then w g else 0) = ∑ g ∈ bundle A j, w g := by
  rw [bundle, Finset.sum_filter]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp [Fin.val_inj]

theorem mem_bundle {A : Fin m → Fin n} {j : Fin n} {g : Fin m} : g ∈ bundle A j ↔ A g = j := by
  simp [bundle]

theorem all_range_iff (P : ℕ → Bool) : (List.range n).all P = true ↔ ∀ i : Fin n, P i = true := by
  simp only [List.all_eq_true, List.mem_range]
  exact ⟨fun h i => h i i.2, fun h i hi => h ⟨i, hi⟩⟩

theorem any_range_iff (P : ℕ → Bool) : (List.range n).any P = true ↔ ∃ i : Fin n, P i = true := by
  simp only [List.any_eq_true, List.mem_range]
  exact ⟨fun ⟨i, hi, h⟩ => ⟨⟨i, hi⟩, h⟩, fun ⟨i, h⟩ => ⟨i, i.2, h⟩⟩

/-- Rows of the list matrix `V` are the rows of `v`. -/
def RowsMatch (V : List (List ℕ)) (v : Fin n → Fin m → ℕ) : Prop :=
  ∀ i : Fin n, V.getD i [] = List.ofFn (v i)

theorem erase_sum (s : Finset (Fin m)) (w : Fin m → ℕ) {g : Fin m} (hg : g ∈ s) :
    ∑ h ∈ s.erase g, w h + w g = ∑ h ∈ s, w h :=
  Finset.sum_erase_add s w hg

theorem efxGoods_iff (v : Fin n → Fin m → ℕ) (V : List (List ℕ)) (hV : RowsMatch V v)
    (A : Fin m → Fin n) : efxGoods V n (enc A) = true ↔ IsEFX0 v A := by
  have key : ∀ i j : Fin n, goodsPair (V.getD i []) (enc A) i j = true ↔
      ∀ g ∈ bundle A j, ∑ h ∈ (bundle A j).erase g, v i h ≤ ∑ h ∈ bundle A i, v i h := by
    intro i j
    rw [goodsPair, hV, enc, allIn_ofFn, bsum_ofFn, bsum_ofFn, sum_bundle, sum_bundle]
    refine forall_congr' fun g => ?_
    rw [mem_bundle, ← Fin.val_inj, Nat.ble_eq]
    refine imp_congr_right fun hg => ?_
    have := erase_sum (bundle A j) (v i) (mem_bundle.2 (Fin.val_inj.1 hg))
    omega
  rw [efxGoods, all_range_iff]
  refine forall_congr' fun i => ?_
  rw [all_range_iff]
  refine forall_congr' fun j => ?_
  rw [Bool.or_eq_true, beq_iff_eq, Fin.val_inj, key, or_iff_not_imp_left]

theorem choresBad_sound (c : Fin n → Fin m → ℕ) (C : List (List ℕ)) (hC : RowsMatch C c)
    (p q : ℕ) (hq : 0 < q) (A : Fin m → Fin n) (h : choresBad p q C n (enc A) = true) :
    ∀ α : ℚ, α < (p : ℚ) / q → ¬ IsAlphaEFXChores c α A := by
  intro α hα hA
  rw [choresBad, any_range_iff] at h
  obtain ⟨i, h⟩ := h
  rw [any_range_iff] at h
  obtain ⟨j, h⟩ := h
  rw [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, Fin.val_inj, hC, enc,
    anyIn_ofFn, bsum_ofFn, bsum_ofFn, sum_bundle, sum_bundle] at h
  obtain ⟨hij, e, he, hx⟩ := h
  rw [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hx
  obtain ⟨hpos, hle⟩ := hx
  have hmem : e ∈ bundle A i := mem_bundle.2 (Fin.val_inj.1 he)
  have hsum := erase_sum (bundle A i) (c i) hmem
  have key := hA i j hij e hmem
  set R := ∑ h ∈ (bundle A i).erase e, c i h
  set S := ∑ h ∈ bundle A j, c i h
  have hR : R = (∑ h ∈ bundle A i, c i h) - c i e := by omega
  have hRpos : 0 < R := by omega
  rw [← hR] at hle
  have hRq : (0 : ℚ) < R := by exact_mod_cast hRpos
  have hle' : (p : ℚ) * S ≤ q * R := by exact_mod_cast hle
  have hqq : (0 : ℚ) < q := by exact_mod_cast hq
  rcases Nat.eq_zero_or_pos S with hS | hS
  · rw [hS] at key; simp at key; linarith
  · have hSq : (0 : ℚ) < S := by exact_mod_cast hS
    have h1 : α * S < (p : ℚ) / q * S := by nlinarith
    have h2 : (p : ℚ) / q * S ≤ R := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hqq]; linarith
    linarith

theorem choresOK_sound (c : Fin n → Fin m → ℕ) (C : List (List ℕ)) (hC : RowsMatch C c)
    (p q : ℕ) (hq : 0 < q) (A : Fin m → Fin n) (h : choresOK p q C n (enc A) = true) :
    IsAlphaEFXChores c ((p : ℚ) / q) A := by
  intro i j hij e he
  rw [choresOK, all_range_iff] at h
  have h := h i
  rw [all_range_iff] at h
  have h := h j
  rw [Bool.or_eq_true, beq_iff_eq, Fin.val_inj, hC, enc, allIn_ofFn, bsum_ofFn, bsum_ofFn,
    sum_bundle, sum_bundle] at h
  rcases h with h | h
  · exact absurd h hij
  have h := h e (Fin.val_inj.2 (mem_bundle.1 he))
  rw [Nat.ble_eq] at h
  have hsum := erase_sum (bundle A i) (c i) he
  have hR : ∑ h ∈ (bundle A i).erase e, c i h = (∑ h ∈ bundle A i, c i h) - c i e := by omega
  rw [hR]
  have hqq : (0 : ℚ) < q := by exact_mod_cast hq
  have h' : (q : ℚ) * (((∑ h ∈ bundle A i, c i h) - c i e : ℕ) : ℚ) ≤
      p * ((∑ h ∈ bundle A j, c i h : ℕ) : ℚ) := by exact_mod_cast h
  rw [div_mul_eq_mul_div, le_div_iff₀ hqq]
  linarith

/-! ## Enumeration -/

theorem mem_codes {l : List ℕ} : l ∈ codes n m ↔ l.length = m ∧ ∀ x ∈ l, x < n := by
  induction m generalizing l with
  | zero => cases l <;> simp [codes]
  | succ k ih =>
    cases l with
    | nil => simp [codes]
    | cons a t =>
      simp only [codes, List.mem_flatMap, List.mem_range, List.mem_map, List.cons.injEq,
        List.length_cons, List.mem_cons, forall_eq_or_imp, Nat.add_right_cancel_iff]
      constructor
      · rintro ⟨b, hb, t', ht', rfl, rfl⟩
        exact ⟨(ih.1 ht').1, hb, (ih.1 ht').2⟩
      · rintro ⟨hl, ha, ht⟩
        exact ⟨a, ha, t, ih.2 ⟨hl, ht⟩, rfl, rfl⟩

theorem nodup_codes : (codes n m).Nodup := by
  induction m with
  | zero => simp [codes]
  | succ k ih =>
    rw [codes, List.nodup_flatMap]
    refine ⟨fun a _ => ih.map (List.cons_injective), ?_⟩
    refine (List.nodup_range).imp fun {a b} hab => ?_
    simp only [Function.onFun]
    rw [List.disjoint_left]
    intro x hx hy
    simp only [List.mem_map] at hx hy
    obtain ⟨t, _, rfl⟩ := hx
    obtain ⟨t', _, h⟩ := hy
    exact hab (List.cons.inj h).1.symm

theorem enc_injective : Function.Injective (enc : (Fin m → Fin n) → List ℕ) := by
  intro A B h
  have h' := List.ofFn_injective h
  funext g
  exact Fin.ext (congrFun h' g)

theorem enc_mem_codes (A : Fin m → Fin n) : enc A ∈ codes n m := by
  rw [mem_codes, enc]
  refine ⟨by simp, fun x hx => ?_⟩
  rw [List.mem_ofFn] at hx
  obtain ⟨g, rfl⟩ := hx
  exact (A g).2

theorem exists_enc {l : List ℕ} (hl : l ∈ codes n m) : ∃ A : Fin m → Fin n, enc A = l := by
  rw [mem_codes] at hl
  obtain ⟨hlen, hlt⟩ := hl
  refine ⟨fun g => ⟨l.get (g.cast hlen.symm), hlt _ (List.get_mem _ _)⟩, ?_⟩
  apply List.ext_get
  · simp [enc, hlen]
  · intro k h1 h2
    simp [enc]
    try rfl

/-- Transfer of an exact count from owner lists to allocations. -/
theorem card_filter_eq_countP (P : (Fin m → Fin n) → Prop) [DecidablePred P]
    (Q : List ℕ → Bool) (hPQ : ∀ A, P A ↔ Q (enc A) = true) :
    (univ.filter P).card = (codes n m).countP Q := by
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (nodup_codes.filter _),
    ← Finset.card_map ⟨enc, enc_injective⟩]
  congr 1
  ext l
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk, List.mem_toFinset, List.mem_filter]
  constructor
  · rintro ⟨A, hA, rfl⟩
    exact ⟨enc_mem_codes A, (hPQ A).1 hA⟩
  · rintro ⟨hl, hQ⟩
    obtain ⟨A, rfl⟩ := exists_enc hl
    exact ⟨A, (hPQ A).2 hQ, rfl⟩

/-- Transfer of a universal check from owner lists to allocations. -/
theorem forall_of_all_codes (Q : List ℕ → Bool) (h : (codes n m).all Q = true)
    (A : Fin m → Fin n) : Q (enc A) = true := by
  rw [List.all_eq_true] at h
  exact h _ (enc_mem_codes A)

/-! ## Splitting the enumeration into chunks (each chunk is a separate kernel check) -/

/-- Count over all completions of the prefix `pre` by `k` more owners. -/
def chunkCount (n k : ℕ) (Q : List ℕ → Bool) (pre : List ℕ) : ℕ :=
  (codes n k).countP (fun t => Q (pre ++ t))

/-- All completions of the prefix `pre` by `k` more owners pass `Q`. -/
def chunkAll (n k : ℕ) (Q : List ℕ → Bool) (pre : List ℕ) : Bool :=
  (codes n k).all (fun t => Q (pre ++ t))

theorem chunkCount_nil (Q : List ℕ → Bool) : chunkCount n m Q [] = (codes n m).countP Q := by
  simp [chunkCount]

theorem chunkAll_nil (Q : List ℕ → Bool) : chunkAll n m Q [] = (codes n m).all Q := by
  simp [chunkAll]

theorem chunkCount_succ (Q : List ℕ → Bool) (k : ℕ) (pre : List ℕ) :
    chunkCount n (k + 1) Q pre = ((List.range n).map fun a => chunkCount n k Q (pre ++ [a])).sum := by
  simp only [chunkCount, codes, List.countP_flatMap]
  congr 1
  apply List.map_congr_left
  intro a _
  simp [List.countP_map, Function.comp_def]

theorem chunkAll_succ (Q : List ℕ → Bool) (k : ℕ) (pre : List ℕ) :
    chunkAll n (k + 1) Q pre = (List.range n).all fun a => chunkAll n k Q (pre ++ [a]) := by
  simp only [chunkAll, codes, List.all_flatMap, List.all_map]
  simp [Function.comp_def]

end ResultsEfx
