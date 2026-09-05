import ResultsWave1.P6.Game

/-!
# Proposition 1: a non-large core gives a translate that is not egalitarian stable
-/

namespace P6

open Finset

variable {n : ℕ}

lemma isClosed_upperCore (w : Finset (Fin n) → ℝ) : IsClosed (UpperCore w) := by
  have : UpperCore w = ⋂ S, {x : Fin n → ℝ | w S ≤ ∑ i ∈ S, x i} := by
    ext x; simp [UpperCore, xs]
  rw [this]
  exact isClosed_iInter fun S =>
    isClosed_le continuous_const (continuous_finsetSum _ fun i _ => continuous_apply i)

/-- Step 1 of the proof: the minimizer `a` of `a(N)` over `{a ∈ UC(w) : a ≤ y}`. -/
lemma exists_min_point (w : Finset (Fin n) → ℝ) (y : Fin n → ℝ) (hy : y ∈ UpperCore w) :
    ∃ a ∈ UpperCore w, a ≤ y ∧
      ∀ b ∈ UpperCore w, b ≤ y → xs a univ ≤ xs b univ := by
  set K := {a : Fin n → ℝ | a ∈ UpperCore w ∧ a ≤ y}
  have hK : IsCompact K := by
    apply (isCompact_Icc (a := fun i => w {i}) (b := y)).of_isClosed_subset
    · exact (isClosed_upperCore w).inter (isClosed_le continuous_id continuous_const)
    · rintro a ⟨ha, hay⟩
      refine ⟨fun i => ?_, hay⟩
      have := ha {i}; simpa [xs] using this
  have hne : K.Nonempty := ⟨y, hy, le_rfl⟩
  obtain ⟨a, ⟨ha, hay⟩, hmin⟩ := hK.exists_isMinOn hne
    (continuous_finsetSum _ fun i _ => continuous_apply i).continuousOn
  exact ⟨a, ha, hay, fun b hb hby => hmin ⟨hb, hby⟩⟩

/-- **Proposition 1.** Let `w` be a game on `n ≥ 1` players whose core is nonempty and not
large.  Then some translate `q = w + c` is monotone, has `q(N) > 0`, and is not egalitarian
stable; stable cores, exactness and superadditivity carry over from `w` to `q`. -/
theorem existence (hn : 0 < n) (w : Finset (Fin n) → ℝ) (hnl : ¬ LargeCore w) :
    ∃ c : Fin n → ℝ, IsMonotone (translate w c) ∧ 0 < translate w c univ ∧
      ¬ EgalitarianStable (translate w c) ∧
      (HasStableCore w → HasStableCore (translate w c)) ∧
      (IsExact w → IsExact (translate w c)) ∧
      (IsSuperadditive w → IsSuperadditive (translate w c)) := by
  -- a vector of the upper core above no core allocation
  obtain ⟨y, hy, hny⟩ : ∃ y ∈ UpperCore w, ∀ x ∈ Core w, ¬ x ≤ y := by
    by_contra h; push Not at h; exact hnl h
  obtain ⟨a, ha, hay, hmin⟩ := exists_min_point w y hy
  set δ := xs a univ - w univ with hδ
  have hδpos : 0 < δ := by
    rcases lt_or_eq_of_le (ha univ) with h | h
    · linarith
    · exact absurd hay (hny a ⟨ha, h.symm⟩)
  -- every player lies in a tight coalition
  have htight : ∀ i, ∃ S, i ∈ S ∧ xs a S = w S := by
    intro i
    by_contra hcon
    push Not at hcon
    set F := univ.filter (fun S : Finset (Fin n) => i ∈ S)
    have hF : F.Nonempty := ⟨{i}, by simp [F]⟩
    set ε := F.inf' hF (fun S => xs a S - w S)
    have hε : 0 < ε := by
      rw [Finset.lt_inf'_iff]
      intro S hS
      have hiS : i ∈ S := (mem_filter.mp hS).2
      have := ha S
      have := hcon S hiS
      exact sub_pos.mpr (lt_of_le_of_ne (ha S) (Ne.symm this))
    set b : Fin n → ℝ := a - Pi.single i ε
    have hb : b ∈ UpperCore w := by
      intro S
      by_cases hiS : i ∈ S
      · have hle : ε ≤ xs a S - w S := inf'_le _ (by simp [F, hiS])
        have : xs b S = xs a S - ε := by
          simp [b, xs, sum_sub_distrib, Finset.sum_pi_single', hiS]
        rw [this]; linarith
      · have : xs b S = xs a S := by
          simp [b, xs, sum_sub_distrib, Finset.sum_pi_single', hiS]
        rw [this]; exact ha S
    have hby : b ≤ y := by
      intro j
      have := hay j
      by_cases hj : j = i
      · subst hj; simp [b]; linarith
      · simp [b, hj]; exact this
    have := hmin b hb hby
    have : xs b univ = xs a univ - ε := by
      simp [b, xs, sum_sub_distrib, Finset.sum_pi_single']
    linarith
  -- the constant L
  set B := ∑ i : Fin n, ∑ S : Finset (Fin n), |a i - w (insert i S) + w S|
  set L := 1 + δ + B with hL
  have hB : ∀ i S, a i - w (insert i S) + w S ≤ B := by
    intro i S
    calc a i - w (insert i S) + w S ≤ |a i - w (insert i S) + w S| := le_abs_self _
      _ ≤ ∑ S' : Finset (Fin n), |a i - w (insert i S') + w S'| :=
          single_le_sum (f := fun S' => |a i - w (insert i S') + w S'|)
            (fun _ _ => abs_nonneg _) (mem_univ S)
      _ ≤ B := single_le_sum (f := fun i' => ∑ S' : Finset (Fin n),
            |a i' - w (insert i' S') + w S'|)
            (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ i)
  have hB0 : 0 ≤ B := sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  set c : Fin n → ℝ := fun i => L - a i
  set q := translate w c
  have hq : ∀ S, q S = w S - xs a S + L * S.card := by
    intro S
    simp only [q, translate, xs, c, sum_sub_distrib, sum_const, nsmul_eq_mul]
    ring
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨c, ?_, ?_, ?_, fun h => hasStableCore_translate c h,
    fun h => isExact_translate c h, fun h => ?_⟩
  · -- monotone
    have hstep : ∀ S i, i ∉ S → q S ≤ q (insert i S) := by
      intro S i hi
      rw [hq, hq, card_insert_of_notMem hi]
      simp only [xs, sum_insert hi]
      have := hB i S
      push_cast
      nlinarith
    have hD : ∀ S D : Finset (Fin n), Disjoint S D → q S ≤ q (S ∪ D) := by
      intro S D
      induction D using Finset.induction_on with
      | empty => intro _; simp
      | insert j D hj ih =>
        intro hdisj
        have hjS : j ∉ S := fun h => disjoint_left.mp hdisj h (mem_insert_self j D)
        have h1 := ih (disjoint_of_subset_right (subset_insert j D) hdisj)
        have h2 := hstep (S ∪ D) j (by simp [hjS, hj])
        rw [union_insert]
        linarith
    intro S T hST
    have := hD S (T \ S) disjoint_sdiff
    rwa [union_sdiff_of_subset hST] at this
  · -- q(N) = nL - δ > 0
    show 0 < q univ
    rw [hq, card_univ, Fintype.card_fin]
    have : δ < n * L := by
      have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    linarith
  · -- not egalitarian stable: one round, claims all equal to L
    have hchi : ∀ S i, chi q init S i = q S / (S.card : ℝ) := by
      intro S i; simp [chi, init]
    have hchiL : ∀ S, S.Nonempty → ∀ i, chi q init S i ≤ L := by
      intro S hS i
      rw [hchi, hq, div_le_iff₀ (by exact_mod_cast hS.card_pos)]
      have := ha S
      linarith
    have hchiEq : ∀ S, S.Nonempty → ∀ i, (chi q init S i = L ↔ xs a S = w S) := by
      intro S hS i
      have hc : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
      rw [hchi, hq, div_eq_iff hc.ne']
      constructor <;> intro h <;> linarith
    have hmx : ∀ i, mx q init i = L := by
      intro i
      apply le_antisymm
      · apply sup'_le
        intro T hT
        exact hchiL T ⟨i, (mem_filter.mp hT).2⟩ i
      · obtain ⟨T, hiT, hT⟩ := htight i
        have : chi q init T i ≤ mx q init i := le_sup' (fun T => chi q init T i) (by simp [hiT])
        rw [(hchiEq T ⟨i, hiT⟩ i).mpr hT] at this
        exact this
    have hP1 : (round q 1).P = univ := by
      apply eq_univ_of_forall
      intro i
      obtain ⟨T, hiT, hT⟩ := htight i
      have hTmem : T ∈ adm q init := by
        refine mem_filter.mpr ⟨mem_univ _, ⟨i, hiT⟩, ?_, ?_⟩
        · simp only [hchi, sum_const, nsmul_eq_mul]
          have hc : (T.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr ⟨i, hiT⟩).ne'
          field_simp
        · intro j hj
          rw [hmx, hchiEq T ⟨i, hiT⟩ j]; exact hT
      exact (le_sup (f := id) hTmem : T ≤ (adm q init).sup id) hiT
    have hT1 : IsTerminal q 1 := ⟨le_rfl, hP1, fun j hj hj' => by omega⟩
    apply not_stable_of_claims_sum_gt hT1
    have hcl : ∀ i, claims q 1 i = L := by
      intro i
      have : claims q 1 i = (step q init).γ i := rfl
      rw [this]
      have hi : i ∈ (adm q init).sup id := by
        have h : (adm q init).sup id = univ := hP1
        rw [h]; exact mem_univ i
      simp only [step]
      rw [if_pos ⟨hi, by simp [init]⟩, hmx]
    simp only [hcl, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hq, card_univ, Fintype.card_fin]
    linarith
  · -- superadditive
    intro S T hST
    have := h S T hST
    simp only [translate, xs, sum_union hST]
    linarith

end P6
