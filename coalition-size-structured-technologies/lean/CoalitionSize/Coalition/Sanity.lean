import CoalitionSize.Coalition.Defs
import CoalitionSize.Coalition.DefsLadder

/-!
# Coalition skeleton: sanity checks (fully proved, not for the swarm)

1. The hypotheses of the main theorems are satisfiable: the rule that pays every owner `F(C)`
   is nonnegative, covers every coalition, has factor `5`, and is `s`-destruction-proof for
   every `s` (so `RAdmissible y κ ∧ DP s y` is not vacuous, and the lower bounds `11/10`,
   `13/9` sit between `1` and `5`); §3 shows the same rule is `s`-withholding-proof.
2. The definitions behave as expected on small inputs (`decide`): the identity is a
   collineation and lies in `collSet`, the Fano lines have three points,
   `ladderVal s s = B s` for small `s`, and the ladder hypotheses are satisfiable.
-/

namespace Coalition.Sanity

open Finset Coalition

/-! ## 1. A rule satisfying all hypotheses (factor 5) -/

/-- One point on each Fano line. -/
def pt : Fin 7 → Fin 7 := ![0, 0, 0, 1, 1, 2, 2]

theorem pt_on : ∀ l, FanoK3.onLine l (pt l) = true := by decide

theorem le_load {x : Fin 7 → ℝ} (hx : ∀ l, 0 ≤ x l) (l : Fin 7) : x l ≤ load x (pt l) := by
  unfold load
  have := Finset.single_le_sum (f := fun l' => if FanoK3.onLine l' (pt l) then x l' else 0)
    (fun l' _ => by split_ifs <;> simp [hx]) (Finset.mem_univ l)
  simpa [pt_on l] using this

theorem sum_le_of_feasible {c x : Fin 7 → ℝ} (hx : Feasible c x) : ∑ l, x l ≤ ∑ l, c (pt l) :=
  Finset.sum_le_sum fun l _ => (le_load hx.1 l).trans (hx.2 _)

theorem bdd (c : Fin 7 → ℝ) : BddAbove ((fun x : Fin 7 → ℝ => ∑ l, x l) '' {x | Feasible c x}) :=
  ⟨∑ l, c (pt l), by rintro _ ⟨x, hx, rfl⟩; exact sum_le_of_feasible hx⟩

theorem feasible_zero {c : Fin 7 → ℝ} (hc : ∀ r, 0 ≤ c r) : Feasible c 0 :=
  ⟨fun _ => le_rfl, fun r => by simp [load, hc r]⟩

theorem F_nonneg' {c : Fin 7 → ℝ} (hc : ∀ r, 0 ≤ c r) : 0 ≤ F c := by
  have := le_csSup (bdd c) ⟨0, feasible_zero hc, rfl⟩
  unfold F
  simpa using this

theorem F_mono' {c c' : Fin 7 → ℝ} (hc : ∀ r, 0 ≤ c r) (hcc : ∀ r, c r ≤ c' r) : F c ≤ F c' :=
  csSup_le_csSup (bdd c') ⟨_, 0, feasible_zero hc, rfl⟩ (by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, ⟨hx.1, fun r => (hx.2 r).trans (hcc r)⟩, rfl⟩)

theorem F_zero : F (fun _ => 0) = 0 := by
  refine le_antisymm (csSup_le ⟨_, 0, feasible_zero (fun _ => le_rfl), rfl⟩ ?_)
    (F_nonneg' fun _ => le_rfl)
  rintro _ ⟨x, hx, rfl⟩
  simpa using sum_le_of_feasible hx

/-- The rule that pays every owner the grand-coalition output `F(C)`. -/
noncomputable def yS (b : RProfile) (_ : Fin 5) : ℝ := F (agg b univ)

theorem agg_nonneg {b : RProfile} (hb : InBox b) (S : Finset (Fin 5)) (r : Fin 7) :
    0 ≤ agg b S r :=
  sum_nonneg fun i _ => (hb i r).1

theorem agg_le {b : RProfile} (hb : InBox b) (S : Finset (Fin 5)) (r : Fin 7) :
    agg b S r ≤ agg b univ r :=
  sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun i _ _ => (hb i r).1)

theorem yS_admissible : RAdmissible yS 5 where
  nonneg b hb _ := F_nonneg' (agg_nonneg hb univ)
  cover b hb S := by
    rcases S.eq_empty_or_nonempty with rfl | hS
    · have : agg b ∅ = fun _ => 0 := by funext r; simp [agg]
      rw [this, F_zero]
      simp
    · have h1 := F_mono' (agg_nonneg hb S) (agg_le hb S)
      have h2 := F_nonneg' (agg_nonneg hb univ)
      have h3 : (1 : ℝ) ≤ S.card := by exact_mod_cast hS.card_pos
      simp only [yS, sum_const, nsmul_eq_mul]
      nlinarith
  budget b _ := by
    simp only [yS, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num

theorem yS_dp (s : ℕ) : DP s yS := by
  intro b δ S hb _ hδ _
  refine sum_le_sum fun i _ => F_mono' (fun r => ?_) (fun r => ?_)
  · exact sum_nonneg fun j _ => by simp only [Pi.sub_apply]; linarith [(hδ j r).2]
  · exact sum_le_sum fun j _ => by simp only [Pi.sub_apply]; linarith [(hδ j r).1]

/-- The hypotheses of the Fano lower bounds are satisfiable, for every coalition size. -/
theorem hypotheses_satisfiable : ∃ (y : RProfile → Fin 5 → ℝ) (κ : ℝ), RAdmissible y κ ∧ ∀ s, DP s y :=
  ⟨yS, 5, yS_admissible, yS_dp⟩

/-! ## 2. Small decidable checks -/

theorem coll_one : FanoK3.IsColl 1 := by decide

theorem one_mem_collSet : (1 : Equiv.Perm (Fin 7)) ∈ collSet := by decide

theorem lines_have_three_points : ∀ l, (univ.filter fun r => FanoK3.onLine l r = true).card = 3 := by
  decide

theorem points_on_three_lines : ∀ r, (univ.filter fun l => FanoK3.onLine l r = true).card = 3 := by
  decide

theorem ladderVal_diag_small :
    ladderVal 1 1 = B 1 ∧ ladderVal 2 2 = B 2 ∧ ladderVal 3 3 = B 3 ∧ ladderVal 6 6 = B 6 ∧
      ladderVal 12 12 = B 12 := by
  decide +kernel

/-- The ladder maximum is at `M = s` on a small grid (the brute force of `ladder_table.py`). -/
theorem ladder_max_small :
    ∀ s ∈ Icc 1 6, ∀ M ∈ Icc 1 12, ladderVal M s ≤ B s := by
  decide +kernel

theorem Q_small : Q 1 = 1 ∧ Q 2 = 4 / 3 ∧ Q 3 = 8 / 5 := by decide +kernel

/-- The scalar ladder hypotheses are satisfiable (`q ≡ 1`, `z = 0`, `κ = 2M`). -/
theorem ladder_hyps_satisfiable (s M : ℕ) :
    1 ≤ 3 * (1 : ℝ) ∧
      (∀ m, 2 ≤ m → m ≤ M → (lad s m : ℝ) * 1 ≤ ((lad s m : ℝ) + 1) * 1) ∧
        1 ≤ (0 : ℝ) + 2 * 1 ∧ (0 : ℝ) + 2 * (M : ℝ) * 1 ≤ 2 * M := by
  refine ⟨by norm_num, fun m _ _ => by linarith, by norm_num, by linarith⟩

/-- The new Fano bounds exceed the ladder at `s = 1, 2` and not at `s = 3, 4, 5`
(the "new bound?" column of the table in note.tex l. 283–289). -/
theorem fano_vs_ladder :
    B 1 < 11 / 10 ∧ B 2 < 13 / 9 ∧ (163253 / 104806 : ℚ) < B 3 ∧ (5 / 3 : ℚ) < B 4 ∧
      (5 / 3 : ℚ) < B 5 := by
  decide +kernel

/-! ## 3. A rule satisfying the WP hypotheses (factor 5)

`F` is superadditive on nonnegative capacities, so the rule `yS` is `s`-withholding-proof for
every `s` (added after the statement review, which found no WP witness). -/

theorem F_superadd {c c' : Fin 7 → ℝ} (hc : ∀ r, 0 ≤ c r) (hc' : ∀ r, 0 ≤ c' r) :
    F c + F c' ≤ F (c + c') := by
  have hne : ∀ {d : Fin 7 → ℝ}, (∀ r, 0 ≤ d r) →
      ((fun x : Fin 7 → ℝ => ∑ l, x l) '' {x | Feasible d x}).Nonempty :=
    fun hd => ⟨_, 0, feasible_zero hd, rfl⟩
  have key : ∀ x x', Feasible c x → Feasible c' x' → ∑ l, x l + ∑ l, x' l ≤ F (c + c') := by
    intro x x' hx hx'
    have hf : Feasible (c + c') (x + x') :=
      ⟨fun l => add_nonneg (hx.1 l) (hx'.1 l), fun r => by
        have e : load (x + x') r = load x r + load x' r := by
          unfold load; rw [← sum_add_distrib]; congr 1; funext l; split_ifs <;> simp
        rw [e, Pi.add_apply]; exact add_le_add (hx.2 r) (hx'.2 r)⟩
    have := le_csSup (bdd (c + c')) ⟨x + x', hf, rfl⟩
    simp only [Pi.add_apply, sum_add_distrib] at this
    exact this
  have h1 : F c ≤ F (c + c') - F c' := by
    apply csSup_le (hne hc)
    rintro _ ⟨x, hx, rfl⟩
    have : F c' ≤ F (c + c') - ∑ l, x l := by
      apply csSup_le (hne hc')
      rintro _ ⟨x', hx', rfl⟩
      linarith [key x x' hx hx']
    linarith
  linarith

theorem yS_wp (s : ℕ) : WP s yS := by
  intro b δ S hb _ hδ hout
  have hC : ∀ r, 0 ≤ agg (b - δ) univ r := fun r =>
    sum_nonneg fun j _ => by simp only [Pi.sub_apply]; linarith [(hδ j r).2]
  have hD : ∀ r, 0 ≤ agg δ S r := fun r => sum_nonneg fun j _ => (hδ j r).1
  have hsplit : agg (b - δ) univ + agg δ S = agg b univ := by
    funext r
    simp only [agg, Pi.add_apply, Pi.sub_apply, sum_sub_distrib]
    have : ∑ i ∈ S, δ i r = ∑ i, δ i r :=
      sum_subset (subset_univ S) (fun i _ hi => hout i hi r)
    rw [this]; ring
  have hsup := F_superadd hC hD
  rw [hsplit] at hsup
  have hmono : F (agg (b - δ) univ) ≤ F (agg b univ) := by linarith [F_nonneg' hD]
  simp only [yS, sum_const, nsmul_eq_mul]
  rcases S.eq_empty_or_nonempty with rfl | hS
  · have : agg δ ∅ = fun _ => 0 := by funext r; simp [agg]
    rw [this, F_zero]; simp
  · have h1 : (1 : ℝ) ≤ S.card := by exact_mod_cast hS.card_pos
    nlinarith

/-- The hypotheses of the WP lower bounds are satisfiable, for every coalition size. -/
theorem wp_hypotheses_satisfiable :
    ∃ (y : RProfile → Fin 5 → ℝ) (κ : ℝ), RAdmissible y κ ∧ ∀ s, WP s y :=
  ⟨yS, 5, yS_admissible, yS_wp⟩

end Coalition.Sanity
