import Mathlib

/-!
# Pivots of pendant trees: Lemmas 4.1, 4.2 and 4.3 of the paper

A pendant tree hanging from the cycle is a rooted tree; a rooted tree is a node with a list of
child subtrees (`RTree`). For a vertex `v` off the cycle with `j` children, `d(v) = 1 + j`, and
the paper's pivot (equation (6)) is

  `a(v) = d(v) - 2 - ∑_c 1 / a(c) = (j - 1) - ∑_c 1 / a(c)`.

* `piv_oddQuot` / `piv_ne_zero`: Lemma 4.1 (from Paone and Paone), `a(v)` is a quotient of two
  odd integers, so `a(v) ≠ 0`.
* `branch`: Lemma 4.2, `N_v - P_v ≥ σ(a(v))`, with `N_v`, `P_v` the numbers of vertices `u` of the
  subtree with `a(u) < 0`, `a(u) > 0`.
* `trees_vertex`, `trees`: Lemma 4.3, `D₊ ≤ -d_T`, where a cycle vertex `vᵢ` with child subtrees
  `csᵢ` has `αᵢ = kᵢ - ∑_c 1 / a(c)` (equation (7); `kᵢ` the number of children) and contributes
  `dᵢ = ∑_c (P_c - N_c)` to `d_T`.

These statements concern the recursively defined numbers only. That they are the pivots of the
symmetric elimination of `Q(G) - 2I`, and the identity (8) `s(L(G)) = d_T + s(N)`, are not
formalized here.
-/

namespace AkbariPivots

/-- Rooted trees: a node with a list of children. -/
inductive RTree where
  | node : List RTree → RTree

open RTree

mutual
/-- The pivot `a(v)` of equation (6). -/
def piv : RTree → ℚ
  | node cs => (cs.length : ℚ) - 1 - invSum cs
/-- `∑_c 1 / a(c)` over a list of child subtrees. -/
def invSum : List RTree → ℚ
  | [] => 0
  | c :: cs => (piv c)⁻¹ + invSum cs
end

theorem piv_node (cs : List RTree) : piv (node cs) = (cs.length : ℚ) - 1 - invSum cs := by
  rw [piv]

theorem invSum_cons (c : RTree) (cs : List RTree) :
    invSum (c :: cs) = (piv c)⁻¹ + invSum cs := by
  rw [invSum]

/-- `x` is a quotient of two odd integers. -/
def OddQuot (x : ℚ) : Prop := ∃ p q : ℤ, Odd p ∧ Odd q ∧ x = p / q

mutual
/-- **Lemma 4.1.** Every pivot is a quotient of two odd integers. -/
theorem piv_oddQuot : ∀ t : RTree, OddQuot (piv t)
  | node cs => by
    obtain ⟨N, D, hD, hN, hs⟩ := invSum_parity cs
    refine ⟨(cs.length - 1) * D - N, D, ?_, hD, ?_⟩
    · -- `(k - 1) D - N ≡ (k - 1) - k (mod 2)`
      obtain ⟨u, hu⟩ := hD
      obtain ⟨w, hw⟩ := hN
      refine ⟨u * (cs.length - 1) - w - 1, ?_⟩
      rw [hu]; linear_combination -hw
    · have hD0 : (D : ℚ) ≠ 0 := by
        have : D ≠ 0 := by rintro rfl; simp at hD
        exact_mod_cast this
      rw [piv_node, hs]; push_cast; field_simp
/-- The parity invariant for sums of reciprocals: `∑ 1/a(c) = N / D` with `D` odd and
`N ≡ k (mod 2)`, `k` the number of terms. -/
theorem invSum_parity : ∀ cs : List RTree,
    ∃ N D : ℤ, Odd D ∧ Even (N - cs.length) ∧ invSum cs = N / D
  | [] => ⟨0, 1, odd_one, by simp, by simp [invSum]⟩
  | c :: cs => by
    obtain ⟨p, q, hp, hq, hc⟩ := piv_oddQuot c
    obtain ⟨N, D, hD, hN, hs⟩ := invSum_parity cs
    have hp0 : (p : ℚ) ≠ 0 := by
      have : p ≠ 0 := by rintro rfl; simp at hp
      exact_mod_cast this
    have hq0 : (q : ℚ) ≠ 0 := by
      have : q ≠ 0 := by rintro rfl; simp at hq
      exact_mod_cast this
    have hD0 : (D : ℚ) ≠ 0 := by
      have : D ≠ 0 := by rintro rfl; simp at hD
      exact_mod_cast this
    refine ⟨q * D + p * N, p * D, hp.mul hD, ?_, ?_⟩
    · obtain ⟨u, hu⟩ := hp
      obtain ⟨v, hv⟩ := hq
      obtain ⟨w, hw⟩ := hD
      obtain ⟨z, hz⟩ := hN
      simp only [List.length_cons, Nat.cast_succ]
      refine ⟨2 * v * w + v + w + 2 * u * z + z + u * cs.length, ?_⟩
      rw [hu, hv, hw]; linear_combination (2 * u + 1) * hz
    · rw [invSum_cons, hs, hc]; push_cast; field_simp
end

theorem piv_ne_zero (t : RTree) : piv t ≠ 0 := by
  obtain ⟨p, q, hp, hq, h⟩ := piv_oddQuot t
  rw [h]
  have hp0 : (p : ℚ) ≠ 0 := by
    have : p ≠ 0 := by rintro rfl; simp at hp
    exact_mod_cast this
  have hq0 : (q : ℚ) ≠ 0 := by
    have : q ≠ 0 := by rintro rfl; simp at hq
    exact_mod_cast this
  exact div_ne_zero hp0 hq0

/-- `σ` of equation (9) (the value at `0` is never used, since pivots are nonzero). -/
def sigma (a : ℚ) : ℤ :=
  if a ≤ -1 then 1 else if a < 0 then 2 else if a ≤ 1 then 0 else 1

theorem sigma_nonneg (a : ℚ) : 0 ≤ sigma a := by
  unfold sigma; split_ifs <;> norm_num

/-- Per child: if `σ(a) ≤ 1` then `t = -1/a ≤ -1 + 2σ(a)`. -/
theorem neg_inv_le (a : ℚ) (ha : a ≠ 0) (hs : sigma a ≤ 1) : -a⁻¹ ≤ -1 + 2 * sigma a := by
  unfold sigma at hs ⊢
  split_ifs at hs ⊢ with h1 h2 h3
  · -- a ≤ -1: -1/a ∈ (0, 1]
    have : -1 ≤ a⁻¹ := by
      rw [show a⁻¹ = 1 / a by ring, le_div_iff_of_neg (by linarith)]; linarith
    push_cast; linarith
  · norm_num at hs
  · -- 0 < a ≤ 1: 1/a ≥ 1
    have hpos : 0 < a := lt_of_le_of_ne (not_lt.mp h2) (Ne.symm ha)
    have : 1 ≤ a⁻¹ := one_le_inv₀ hpos |>.mpr h3
    push_cast; linarith
  · have hpos : 0 < a := by linarith [not_le.mp h3]
    have : 0 < a⁻¹ := inv_pos.mpr hpos
    push_cast; linarith

/-- Sum of `σ` over the children. -/
def sigmaSum (cs : List RTree) : ℤ := (cs.map (fun c => sigma (piv c))).sum

theorem sigmaSum_nonneg (cs : List RTree) : 0 ≤ sigmaSum cs := by
  unfold sigmaSum
  exact List.sum_nonneg (by simp only [List.mem_map]; rintro _ ⟨c, -, rfl⟩; exact sigma_nonneg _)

/-- If every child has `σ ≤ 1`, then `-∑ 1/a(c) ≤ -k + 2 ∑ σ`. -/
theorem neg_invSum_le (cs : List RTree) (h : ∀ c ∈ cs, sigma (piv c) ≤ 1) :
    -invSum cs ≤ -(cs.length : ℚ) + 2 * (sigmaSum cs : ℚ) := by
  induction cs with
  | nil => simp [invSum, sigmaSum]
  | cons c cs ih =>
    have hc := neg_inv_le (piv c) (piv_ne_zero c) (h c (by simp))
    have ih' := ih (fun x hx => h x (by simp [hx]))
    rw [invSum_cons]
    simp only [sigmaSum, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ,
      Int.cast_add] at ih' ⊢
    linarith

/-- Each `σ(child) ≤ sigmaSum`. -/
theorem sigma_le_sigmaSum (cs : List RTree) (c : RTree) (hc : c ∈ cs) :
    sigma (piv c) ≤ sigmaSum cs := by
  unfold sigmaSum
  have hnn : ∀ x ∈ cs.map (fun c => sigma (piv c)), 0 ≤ x := by
    intro x hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
    exact sigma_nonneg _
  exact List.single_le_sum hnn _ (List.mem_map.mpr ⟨c, hc, rfl⟩)

/-- Claims (i) and (ii) of the proof of Lemma 4.2, for `a = (k - 1) - ∑ 1/a(c)`. -/
theorem claim_i (cs : List RTree) (h : sigmaSum cs = 0) :
    (cs.length : ℚ) - 1 - invSum cs ≤ -1 := by
  have := neg_invSum_le cs (fun c hc => by
    have := sigma_le_sigmaSum cs c hc; omega)
  rw [h] at this; push_cast at this; linarith

theorem claim_ii (cs : List RTree) (h : sigmaSum cs ≤ 1) :
    (cs.length : ℚ) - 1 - invSum cs ≤ 1 := by
  have := neg_invSum_le cs (fun c hc => by
    have := sigma_le_sigmaSum cs c hc; omega)
  have h' : (sigmaSum cs : ℚ) ≤ 1 := by exact_mod_cast h
  linarith

mutual
/-- `N_v`: vertices `u` of the subtree with `a(u) < 0`. -/
def negCount : RTree → ℤ
  | node cs => (if piv (node cs) < 0 then 1 else 0) + negCountL cs
def negCountL : List RTree → ℤ
  | [] => 0
  | c :: cs => negCount c + negCountL cs
end

mutual
/-- `P_v`: vertices `u` of the subtree with `a(u) > 0`. -/
def posCount : RTree → ℤ
  | node cs => (if 0 < piv (node cs) then 1 else 0) + posCountL cs
def posCountL : List RTree → ℤ
  | [] => 0
  | c :: cs => posCount c + posCountL cs
end

mutual
/-- **Lemma 4.2.** `N_v - P_v ≥ σ(a(v))` for every vertex `v` off the cycle. -/
theorem branch : ∀ t : RTree, sigma (piv t) ≤ negCount t - posCount t
  | node cs => by
    have ih := branchL cs
    have hS := sigmaSum_nonneg cs
    have hne := piv_ne_zero (node cs)
    rw [negCount, posCount]
    have hp := piv_node cs
    unfold sigma
    by_cases h1 : piv (node cs) ≤ -1
    · have : piv (node cs) < 0 := by linarith
      simp only [h1, this, if_true, not_lt.mpr this.le, if_false]; omega
    · by_cases h2 : piv (node cs) < 0
      · -- then `sigmaSum ≥ 1` by claim (i)
        have hS1 : 1 ≤ sigmaSum cs := by
          by_contra hc
          have := claim_i cs (by omega); rw [← hp] at this; exact h1 this
        simp only [h1, h2, if_true, if_false, not_lt.mpr h2.le]; omega
      · have hpos : 0 < piv (node cs) := lt_of_le_of_ne (not_lt.mp h2) (Ne.symm hne)
        by_cases h3 : piv (node cs) ≤ 1
        · have hS1 : 1 ≤ sigmaSum cs := by
            by_contra hc
            have := claim_i cs (by omega); rw [← hp] at this; linarith
          simp only [h1, h2, h3, hpos, if_true, if_false]; omega
        · have hS2 : 2 ≤ sigmaSum cs := by
            by_contra hc
            have := claim_ii cs (by omega); rw [← hp] at this; exact h3 this
          simp only [h1, h2, h3, hpos, if_true, if_false]; omega
/-- List form: `∑ σ(a(c)) ≤ ∑ (N_c - P_c)`. -/
theorem branchL : ∀ cs : List RTree, sigmaSum cs ≤ negCountL cs - posCountL cs
  | [] => by simp [sigmaSum, negCountL, posCountL]
  | c :: cs => by
    have h1 := branch c
    have h2 := branchL cs
    simp only [sigmaSum, List.map_cons, List.sum_cons] at h2 ⊢
    rw [negCountL, posCountL]
    omega
end

/-- `αᵢ = kᵢ - ∑_c 1/a(c)` for a cycle vertex with child subtrees `cs` (equation (7)). -/
def alpha (cs : List RTree) : ℚ := (cs.length : ℚ) - invSum cs

/-- The contribution `dᵢ = ∑_c (P_c - N_c)` of a cycle vertex to `d_T`. -/
def dContrib (cs : List RTree) : ℤ := posCountL cs - negCountL cs

/-- **Lemma 4.3, one cycle vertex.** `dᵢ ≤ 0`, and `dᵢ ≤ -1` whenever `αᵢ > 0`. -/
theorem trees_vertex (cs : List RTree) :
    dContrib cs ≤ 0 ∧ (0 < alpha cs → dContrib cs ≤ -1) := by
  have h := branchL cs
  have hS := sigmaSum_nonneg cs
  unfold dContrib
  refine ⟨by omega, fun ha => ?_⟩
  have hS1 : 1 ≤ sigmaSum cs := by
    by_contra hc
    have := claim_i cs (by omega)
    unfold alpha at ha; linarith
  omega

/-- **Lemma 4.3.** Over the cycle vertices `v₁, …, v_L` with child lists `css`,
`D₊ = #{i : αᵢ > 0} ≤ -d_T = -∑ᵢ dᵢ`. -/
theorem trees (css : List (List RTree)) :
    ((css.filter (fun cs => decide (0 < alpha cs))).length : ℤ) ≤
      -(css.map dContrib).sum := by
  induction css with
  | nil => simp
  | cons cs css ih =>
    obtain ⟨h1, h2⟩ := trees_vertex cs
    by_cases ha : 0 < alpha cs
    · simp only [List.filter_cons, ha, decide_true, if_true, List.length_cons, Nat.cast_succ,
        List.map_cons, List.sum_cons]
      have := h2 ha; omega
    · simp only [List.filter_cons, ha, decide_false, Bool.false_eq_true, if_false,
        List.map_cons, List.sum_cons]
      omega

end AkbariPivots
