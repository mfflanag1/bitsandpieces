import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.DefsWP
import WithholdingNetworks.Skel.L95_binP_facts
import WithholdingNetworks.Skel.L94_tot_sym

/-!
# Lemma L99: `wp_step`

Group: wp. Difficulty guess: hard. Uses: `binP_facts` (L95_binP_facts), `tot_sym` (L94_tot_sym).
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- The withholding inequality along the diagonal (paper l. 1726–1734, discrete form): a coalition holding all `B+1` units of the short resource, one unit of the long resource and one unit of each extra resource withdraws one unit of each; its unreported resources produce `1`.

**Proof hint.** High profile `binP (cvec (A+1) (B+1) (M+1))`; coalition `S = {(0,A)} ∪ {(1,o) | o ≤ B} ∪ {(j,M) | j ≥ 2}`; `δ` is `1` at `(0,A)`, `(1,B)`, `(j,M)` and `0` elsewhere; `b - δ = binP (cvec A B M)`. `leoS δ S = 1` (every resource sum is `1`). By `hy.wp`, `Σ_S y(low) + 1 ≤ Σ_S y(high)`. High side: `y(0,A) = tot_0/(A+1)`, `Σ_{o≤B} y(1,o) = tot_1`, `y(j,M) = tot_j/(M+1)` (`tot_sym`). Low side `≥ tot_1(low)` (other members have nonnegative payments). -/
theorem wp_step {n n0 : ℕ} (y : (WOwner n n0 → ℝ) → WOwner n n0 → ℝ) (κ : ℝ) (hy : WPAdm y κ)
    (hs : IsSym y) (A B M : ℕ) (hA : A + 1 ≤ n0) (hB : B + 1 ≤ n0) (hM : M + 1 ≤ n0) :
    tot y (cvec A B M) 1 + 1 ≤
      tot y (cvec (A + 1) (B + 1) (M + 1)) 1 + tot y (cvec (A + 1) (B + 1) (M + 1)) 0 / (A + 1) +
        ∑ j ∈ univ.filter (fun j : Fin (n + 2) => 2 ≤ j.val),
          tot y (cvec (A + 1) (B + 1) (M + 1)) j / (M + 1) := by
  have hAn : A < n0 := by omega
  have hBn : B < n0 := by omega
  have hMn : M < n0 := by omega
  have cv0 : ∀ A' B' M' : ℕ, cvec (n := n) A' B' M' 0 = A' := fun A' B' M' => by simp [cvec]
  have cv1 : ∀ A' B' M' : ℕ, cvec (n := n) A' B' M' 1 = B' := fun A' B' M' => by simp [cvec]
  have cvj : ∀ (A' B' M' : ℕ) (j : Fin (n + 2)), 2 ≤ j.val → cvec (n := n) A' B' M' j = M' := by
    intro A' B' M' j hj
    have h0 : j ≠ 0 := by
      rintro rfl
      simp at hj
    have h1 : j ≠ 1 := by
      rintro rfl
      simp at hj
    simp [cvec, h0, h1]
  have hcH : ∀ j, cvec (n := n) (A + 1) (B + 1) (M + 1) j ≤ n0 := by
    intro j
    unfold cvec
    split_ifs <;> omega
  have hcL : ∀ j, cvec (n := n) A B M j ≤ n0 := by
    intro j
    unfold cvec
    split_ifs <;> omega
  have hH : InUnit (binP (n0 := n0) (cvec (n := n) (A + 1) (B + 1) (M + 1))) :=
    (binP_facts (n0 := n0) _ hcH).1
  have hL : InUnit (binP (n0 := n0) (cvec (n := n) A B M)) := (binP_facts (n0 := n0) _ hcL).1
  have hres : ∀ (j : Fin (n + 2)) (c : ℕ) (f : WOwner n n0 → ℝ),
      ∑ o ∈ univ.filter (fun o : WOwner n n0 => o.1 = j ∧ o.2.val < c), f o
        = ∑ b ∈ univ.filter (fun b : Fin n0 => b.val < c), f (j, b) := by
    intro j c f
    rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single j, Finset.sum_filter]
    · apply Finset.sum_congr rfl
      intro b _
      simp
    · intro a' _ ha'
      simp [ha']
    · intro h
      exact absurd (mem_univ _) h
  have hone : ∀ (j : Fin (n + 2)) (m : ℕ) (hm : m < n0) (f : WOwner n n0 → ℝ),
      ∑ o ∈ univ.filter (fun o : WOwner n n0 => o.1 = j ∧ o.2.val = m), f o
        = f (j, ⟨m, hm⟩) := by
    intro j m hm f
    rw [Finset.sum_filter, Finset.sum_eq_single (j, ⟨m, hm⟩)]
    · simp
    · rintro ⟨a', b'⟩ _ hne
      rw [if_neg (fun h => hne (Prod.ext h.1 (Fin.ext h.2)))]
    · intro h
      exact absurd (mem_univ _) h
  have hP2 : ∀ f : WOwner n n0 → ℝ,
      ∑ o ∈ univ.filter (fun o : WOwner n n0 => 2 ≤ o.1.val ∧ o.2.val = M), f o
        = ∑ j ∈ univ.filter (fun j : Fin (n + 2) => 2 ≤ j.val), f (j, ⟨M, hMn⟩) := by
    intro f
    rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : 2 ≤ a.val
    · simp only [ha, true_and, if_true]
      rw [Finset.sum_eq_single ⟨M, hMn⟩]
      · simp
      · intro b _ hb
        rw [if_neg (fun h => hb (Fin.ext h))]
      · intro h
        exact absurd (mem_univ _) h
    · simp [ha]
  obtain ⟨S, hS⟩ : ∃ S : Finset (WOwner n n0), S = univ.filter (fun o : WOwner n n0 =>
      (o.1 = 0 ∧ o.2.val = A) ∨ (o.1 = 1 ∧ o.2.val < B + 1) ∨ (2 ≤ o.1.val ∧ o.2.val = M)) :=
    ⟨_, rfl⟩
  obtain ⟨δ, hδdef⟩ : ∃ δ : WOwner n n0 → ℝ, ∀ o : WOwner n n0,
      δ o = if (o.1 = 0 ∧ o.2.val = A) ∨ (o.1 = 1 ∧ o.2.val = B) ∨ (2 ≤ o.1.val ∧ o.2.val = M)
        then 1 else 0 :=
    ⟨fun o => if (o.1 = 0 ∧ o.2.val = A) ∨ (o.1 = 1 ∧ o.2.val = B) ∨ (2 ≤ o.1.val ∧ o.2.val = M)
        then 1 else 0, fun o => rfl⟩
  have hδnn : ∀ o, 0 ≤ δ o := by
    intro o
    rw [hδdef]
    split_ifs <;> norm_num
  have hδle : ∀ o, δ o ≤ binP (n0 := n0) (cvec (n := n) (A + 1) (B + 1) (M + 1)) o := by
    rintro ⟨a, b⟩
    rw [hδdef]
    simp only [binP]
    by_cases hc : (a = 0 ∧ b.val = A) ∨ (a = 1 ∧ b.val = B) ∨ (2 ≤ a.val ∧ b.val = M)
    · have hlt : b.val < cvec (n := n) (A + 1) (B + 1) (M + 1) a := by
        rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, cv0]
          omega
        · rw [h1, cv1]
          omega
        · rw [cvj (A + 1) (B + 1) (M + 1) a h1]
          omega
      rw [if_pos hc, if_pos hlt]
    · rw [if_neg hc]
      split_ifs <;> norm_num
  have hδS : ∀ o, o ∉ S → δ o = 0 := by
    intro o ho
    rw [hδdef]
    split_ifs with hc
    · exfalso
      apply ho
      rw [hS, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr (Or.inl ⟨h1, by omega⟩)
      · exact Or.inr (Or.inr ⟨h1, h2⟩)
    · rfl
  have hLH : binP (n0 := n0) (cvec (n := n) (A + 1) (B + 1) (M + 1)) - δ = binP (n0 := n0) (cvec (n := n) A B M) := by
    funext o
    obtain ⟨a, b⟩ := o
    rw [Pi.sub_apply, hδdef]
    simp only [binP]
    by_cases ha0 : a = 0
    · subst ha0
      rw [cv0, cv0]
      by_cases hb : b.val = A
      · simp [hb]
      · have e : b.val < A + 1 ↔ b.val < A := by omega
        simp [hb, e]
    · by_cases ha1 : a = 1
      · subst ha1
        rw [cv1, cv1]
        by_cases hb : b.val = B
        · simp [hb]
        · have e : b.val < B + 1 ↔ b.val < B := by omega
          simp [hb, e]
      · have h2 : 2 ≤ a.val := by
          have h0 : a.val ≠ 0 := fun h => ha0 (Fin.ext (by rw [Fin.val_zero]; exact h))
          have h1 : a.val ≠ 1 := fun h => ha1 (Fin.ext (by rw [Fin.val_one]; exact h))
          omega
        rw [cvj (A + 1) (B + 1) (M + 1) a h2, cvj A B M a h2]
        by_cases hb : b.val = M
        · simp [hb, h2, ha0, ha1]
        · have e : b.val < M + 1 ↔ b.val < M := by omega
          simp [hb, e, h2, ha0, ha1]
  have hsplit : ∀ f : WOwner n n0 → ℝ, ∑ o ∈ S, f o
      = f (0, ⟨A, hAn⟩) + ∑ b ∈ univ.filter (fun b : Fin n0 => b.val < B + 1), f (1, b)
        + ∑ j ∈ univ.filter (fun j : Fin (n + 2) => 2 ≤ j.val), f (j, ⟨M, hMn⟩) := by
    intro f
    rw [hS, Finset.sum_filter]
    have hpt : ∀ o : WOwner n n0,
        (if (o.1 = 0 ∧ o.2.val = A) ∨ (o.1 = 1 ∧ o.2.val < B + 1) ∨ (2 ≤ o.1.val ∧ o.2.val = M)
          then f o else 0)
          = (if o.1 = 0 ∧ o.2.val = A then f o else 0)
            + (if o.1 = 1 ∧ o.2.val < B + 1 then f o else 0)
            + (if 2 ≤ o.1.val ∧ o.2.val = M then f o else 0) := by
      intro o
      obtain ⟨a, b⟩ := o
      dsimp only
      by_cases hX : a = 0 ∧ b.val = A
      · have hY' : ¬ (a = 1 ∧ b.val < B + 1) := fun h => zero_ne_one (hX.1.symm.trans h.1)
        have hZ' : ¬ (2 ≤ a.val ∧ b.val = M) := fun h => by
          have h2 := h.1
          rw [hX.1, Fin.val_zero] at h2
          omega
        simp only [if_pos (Or.inl hX), if_pos hX, if_neg hY', if_neg hZ', zero_add, add_zero]
      · by_cases hY : a = 1 ∧ b.val < B + 1
        · have hX' : ¬ (a = 0 ∧ b.val = A) := fun h => zero_ne_one (h.1.symm.trans hY.1)
          have hZ' : ¬ (2 ≤ a.val ∧ b.val = M) := fun h => by
            have h2 := h.1
            rw [hY.1, Fin.val_one] at h2
            omega
          simp only [if_pos (Or.inr (Or.inl hY)), if_neg hX', if_pos hY, if_neg hZ', zero_add,
            add_zero]
        · by_cases hZ : 2 ≤ a.val ∧ b.val = M
          · have hX' : ¬ (a = 0 ∧ b.val = A) := fun h => by
              have h2 := hZ.1
              rw [h.1, Fin.val_zero] at h2
              omega
            have hY' : ¬ (a = 1 ∧ b.val < B + 1) := fun h => by
              have h2 := hZ.1
              rw [h.1, Fin.val_one] at h2
              omega
            simp only [if_pos (Or.inr (Or.inr hZ)), if_neg hX', if_neg hY', if_pos hZ, zero_add,
              add_zero]
          · have hnone : ¬ ((a = 0 ∧ b.val = A) ∨ (a = 1 ∧ b.val < B + 1)
                ∨ (2 ≤ a.val ∧ b.val = M)) := by
              rintro (h | h | h)
              · exact hX h
              · exact hY h
              · exact hZ h
            simp only [if_neg hnone, if_neg hX, if_neg hY, if_neg hZ, zero_add, add_zero]
    rw [Finset.sum_congr rfl (fun o _ => hpt o), Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_filter, hone 0 A hAn f,
      hres 1 (B + 1) f, hP2 f]
  have hdl : ∀ j : Fin (n + 2), ∃ o0 : WOwner n n0, o0.1 = j ∧
      ((o0.1 = 0 ∧ o0.2.val = A) ∨ (o0.1 = 1 ∧ o0.2.val = B) ∨ (2 ≤ o0.1.val ∧ o0.2.val = M)) := by
    intro j
    by_cases hj0 : j = 0
    · exact ⟨(j, ⟨A, hAn⟩), rfl, Or.inl ⟨hj0, rfl⟩⟩
    · by_cases hj1 : j = 1
      · exact ⟨(j, ⟨B, hBn⟩), rfl, Or.inr (Or.inl ⟨hj1, rfl⟩)⟩
      · have h2 : 2 ≤ j.val := by
          have h0 : j.val ≠ 0 := fun h => hj0 (Fin.ext (by rw [Fin.val_zero]; exact h))
          have h1 : j.val ≠ 1 := fun h => hj1 (Fin.ext (by rw [Fin.val_one]; exact h))
          omega
        exact ⟨(j, ⟨M, hMn⟩), rfl, Or.inr (Or.inr ⟨h2, rfl⟩)⟩
  have hleo1 : 1 ≤ leoS δ S := by
    unfold leoS
    apply Finset.le_inf'
    intro j _
    obtain ⟨o0, h1, h2⟩ := hdl j
    have hmem : o0 ∈ S.filter (fun o => o.1 = j) := by
      rw [Finset.mem_filter, hS, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, ?_⟩, h1⟩
      rcases h2 with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩
      · exact Or.inl ⟨a1, a2⟩
      · exact Or.inr (Or.inl ⟨a1, by omega⟩)
      · exact Or.inr (Or.inr ⟨a1, a2⟩)
    have hval : δ o0 = 1 := by
      rw [hδdef, if_pos h2]
    have := Finset.single_le_sum (f := δ) (fun o _ => hδnn o) hmem
    linarith
  have hwp := hy.wp (binP (n0 := n0) (cvec (n := n) (A + 1) (B + 1) (M + 1))) hH S δ
    (fun o => ⟨hδnn o, hδle o⟩) hδS
  rw [hLH] at hwp
  have hcH0 : (cvec (n := n) (A + 1) (B + 1) (M + 1) 0 : ℝ) = (A : ℝ) + 1 := by
    rw [cv0]
    push_cast
    ring
  have hT0 : tot y (cvec (n := n) (A + 1) (B + 1) (M + 1)) 0 / ((A : ℝ) + 1)
      = y (binP (n0 := n0) (cvec (n := n) (A + 1) (B + 1) (M + 1))) (0, ⟨A, hAn⟩) := by
    have ht := tot_sym y hs (cvec (n := n) (A + 1) (B + 1) (M + 1)) 0 (hcH 0) ⟨A, hAn⟩
      (by rw [cv0]; show A < A + 1; omega)
    rw [ht, hcH0]
    field_simp
  have hYH : ∑ j ∈ univ.filter (fun j : Fin (n + 2) => 2 ≤ j.val),
      y (binP (n0 := n0) (cvec (n := n) (A + 1) (B + 1) (M + 1))) (j, ⟨M, hMn⟩)
      = ∑ j ∈ univ.filter (fun j : Fin (n + 2) => 2 ≤ j.val),
          tot y (cvec (n := n) (A + 1) (B + 1) (M + 1)) j / ((M : ℝ) + 1) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hj2 := (Finset.mem_filter.mp hj).2
    have ht := tot_sym y hs (cvec (n := n) (A + 1) (B + 1) (M + 1)) j (hcH j) ⟨M, hMn⟩
      (by show M < cvec (n := n) (A + 1) (B + 1) (M + 1) j; rw [cvj (A + 1) (B + 1) (M + 1) j hj2]; omega)
    rw [cvj (A + 1) (B + 1) (M + 1) j hj2] at ht
    rw [ht]
    push_cast
    field_simp
  have hTL : tot y (cvec (n := n) A B M) 1 ≤
      ∑ b ∈ univ.filter (fun b : Fin n0 => b.val < B + 1), y (binP (n0 := n0) (cvec (n := n) A B M)) (1, b) := by
    unfold tot
    rw [cv1]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun b hb => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have := (Finset.mem_filter.mp hb).2
        omega⟩)
      (fun b _ _ => hy.nonneg _ hL _)
  have hTH1 : tot y (cvec (n := n) (A + 1) (B + 1) (M + 1)) 1
      = ∑ b ∈ univ.filter (fun b : Fin n0 => b.val < B + 1),
          y (binP (n0 := n0) (cvec (n := n) (A + 1) (B + 1) (M + 1))) (1, b) := by
    unfold tot
    rw [cv1]
  have hSL := hsplit (fun o => y (binP (n0 := n0) (cvec (n := n) A B M)) o)
  have hSH := hsplit (fun o => y (binP (n0 := n0) (cvec (n := n) (A + 1) (B + 1) (M + 1))) o)
  have hnn0 : 0 ≤ y (binP (n0 := n0) (cvec (n := n) A B M)) (0, ⟨A, hAn⟩) := hy.nonneg _ hL _
  have hnnM : 0 ≤ ∑ j ∈ univ.filter (fun j : Fin (n + 2) => 2 ≤ j.val),
      y (binP (n0 := n0) (cvec (n := n) A B M)) (j, ⟨M, hMn⟩) :=
    Finset.sum_nonneg (fun j _ => hy.nonneg _ hL _)
  linarith [hwp, hSL, hSH, hTL, hTH1, hT0, hYH, hleo1, hnn0, hnnM]

end Withholding.Skel
