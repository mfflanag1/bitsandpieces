import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.DefsDag
import WithholdingNetworks.Skel.L67_dag_inout_lu
import WithholdingNetworks.Skel.L68_dag_inout_vr
import WithholdingNetworks.Skel.L69_dag_inout_s

/-!
# Lemma L72: `propFlow_flow`

Group: dag. Difficulty guess: hard. Uses: `dag_inout_lu` (L67_dag_inout_lu), `dag_inout_vr` (L68_dag_inout_vr), `dag_inout_s` (L69_dag_inout_s).
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

private lemma aux_l_in {k m R : ℕ} (f : DE k m R → ℝ) (i : Fin k) (σ : Fin R) :
    ∑ e ∈ univ.filter (fun e => dhd e = Sum.inr (i, MV.l σ)), f e = f (i, .sl σ) := by
  have hA : univ.filter (fun e : DE k m R => dhd e = Sum.inr (i, MV.l σ)) = {(i, ME.sl σ)} := by
    ext ⟨i', a⟩
    rcases a with _ | _ | _ | _ | _ <;> simp [dhd, eq_comm]
  rw [hA, sum_singleton]

private lemma aux_l_out {k m R : ℕ} (f : DE k m R → ℝ) (i : Fin k) (σ : Fin R) :
    ∑ e ∈ univ.filter (fun e => dtl e = Sum.inr (i, MV.l σ)), f e = ∑ j', f (i, .lu σ j') := by
  have hB : univ.filter (fun e : DE k m R => dtl e = Sum.inr (i, MV.l σ)) =
      univ.image (fun j' => (i, ME.lu σ j')) := by
    ext ⟨i', a⟩
    rcases a with _ | _ | _ | _ | _ <;> simp [dtl, eq_comm]
  rw [hB, sum_image]
  all_goals first | (intro a _ b _ h; simpa using h) | (intro a b h; simpa using h)

private lemma aux_u_in {k m R : ℕ} (f : DE k m R → ℝ) (i : Fin k) (j : Fin m) :
    ∑ e ∈ univ.filter (fun e => dhd e = Sum.inr (i, MV.u j)), f e = ∑ σ', f (i, .lu σ' j) := by
  have hC : univ.filter (fun e : DE k m R => dhd e = Sum.inr (i, MV.u j)) =
      univ.image (fun σ' => (i, ME.lu σ' j)) := by
    ext ⟨i', a⟩
    rcases a with _ | _ | _ | _ | _ <;> simp [dhd, eq_comm]
  rw [hC, sum_image]
  all_goals first | (intro a _ b _ h; simpa using h) | (intro a b h; simpa using h)

private lemma aux_u_out {k m R : ℕ} (f : DE k m R → ℝ) (i : Fin k) (j : Fin m) :
    ∑ e ∈ univ.filter (fun e => dtl e = Sum.inr (i, MV.u j)), f e = f (i, .uv j) := by
  have hD : univ.filter (fun e : DE k m R => dtl e = Sum.inr (i, MV.u j)) = {(i, ME.uv j)} := by
    ext ⟨i', a⟩
    rcases a with _ | _ | _ | _ | _ <;> simp [dtl, eq_comm]
  rw [hD, sum_singleton]

private lemma aux_v_in {k m R : ℕ} (f : DE k m R → ℝ) (i : Fin k) (j : Fin m) :
    ∑ e ∈ univ.filter (fun e => dhd e = Sum.inr (i, MV.v j)), f e = f (i, .uv j) := by
  have hA : univ.filter (fun e : DE k m R => dhd e = Sum.inr (i, MV.v j)) = {(i, ME.uv j)} := by
    ext ⟨i', a⟩
    rcases a with _ | _ | _ | _ | _ <;> simp [dhd, eq_comm]
  rw [hA, sum_singleton]

private lemma aux_v_out {k m R : ℕ} (f : DE k m R → ℝ) (i : Fin k) (j : Fin m) :
    ∑ e ∈ univ.filter (fun e => dtl e = Sum.inr (i, MV.v j)), f e = ∑ τ', f (i, .vr j τ') := by
  have hB : univ.filter (fun e : DE k m R => dtl e = Sum.inr (i, MV.v j)) =
      univ.image (fun τ' => (i, ME.vr j τ')) := by
    ext ⟨i', a⟩
    rcases a with _ | _ | _ | _ | _ <;> simp [dtl, eq_comm]
  rw [hB, sum_image]
  all_goals first | (intro a _ b _ h; simpa using h) | (intro a b h; simpa using h)

private lemma aux_r_in {k m R : ℕ} (f : DE k m R → ℝ) (i : Fin k) (τ : Fin R) :
    ∑ e ∈ univ.filter (fun e => dhd e = Sum.inr (i, MV.r τ)), f e = ∑ j', f (i, .vr j' τ) := by
  have hC : univ.filter (fun e : DE k m R => dhd e = Sum.inr (i, MV.r τ)) =
      univ.image (fun j' => (i, ME.vr j' τ)) := by
    ext ⟨i', a⟩
    rcases a with _ | _ | _ | _ | _ <;> simp [dhd, eq_comm]
  rw [hC, sum_image]
  all_goals first | (intro a _ b _ h; simpa using h) | (intro a b h; simpa using h)

private lemma aux_r_out {k m R : ℕ} (f : DE k m R → ℝ) (i : Fin k) (τ : Fin R) :
    ∑ e ∈ univ.filter (fun e => dtl e = Sum.inr (i, MV.r τ)), f e = f (i, .rs τ) := by
  have hD : univ.filter (fun e : DE k m R => dtl e = Sum.inr (i, MV.r τ)) = {(i, ME.rs τ)} := by
    ext ⟨i', a⟩
    rcases a with _ | _ | _ | _ | _ <;> simp [dtl, eq_comm]
  rw [hD, sum_singleton]

private lemma aux_frac {c V : ℝ} (hV0 : 0 ≤ V) (hVc : V ≤ c) : c * (V / c) = V := by
  rcases eq_or_ne c 0 with h | h
  · have hV : V = 0 := by linarith
    simp [h, hV]
  · field_simp

private lemma aux_sumfrac {m : ℕ} (J : Finset (Fin m)) (g : Fin m → ℝ) {V : ℝ} (hV0 : 0 ≤ V)
    (hVc : V ≤ ∑ j ∈ J, g j) : ∑ j ∈ J, g j * V / ∑ j' ∈ J, g j' = V := by
  simp_rw [mul_div_assoc]
  rw [← sum_mul]
  exact aux_frac hV0 hVc

private lemma aux_div_le {a V c : ℝ} (ha : 0 ≤ a) (hV0 : 0 ≤ V) (hVc : V ≤ c) :
    a * V / c ≤ a := by
  rcases eq_or_ne c 0 with h | h
  · have hV : V = 0 := by linarith
    simp [h, hV, ha]
  · have hpos : 0 < c := lt_of_le_of_ne (hV0.trans hVc) (Ne.symm h)
    rw [div_le_iff₀ hpos]
    nlinarith

/-- The coalition flow of Appendix E (paper l. 2054–2061): routing `V` through one left fan, the middle edges `J i` and one right fan of each module is a feasible flow of value `V`.

**Proof hint.** Nonnegativity and capacities from `hV`, `haux`, `hb` (`b(i,uv j) V/Σ ≤ b(i,uv j)` since `V ≤ Σ_{J i} b`; if the sum is `0` then `V = 0`). Off-coalition edges carry `0` (`hS`). Conservation, by vertex kind with `dag_inout_*`: at `l_σ` both sides are `V` (or `0`), using `Σ_{j∈J i} b(i,uv j) V/Σ = V` (`Finset.sum_div`, `div_self`); at `u_j`, `v_j` both sides are the `uv` flow; at `r_τ` both sides are `V` or `0`; at a middle terminal `s_{i+1}`, `V = V`. Value: `Σ_σ f(0, sl σ) = V`. -/
theorem propFlow_flow {k m R : ℕ} (hk : 0 < k) (b : DE k m R → ℝ) (hb : ∀ e, 0 ≤ b e)
    (σ τ : Fin k → Fin R) (J : Fin k → Finset (Fin m)) (S : Finset (DE k m R))
    (hS : ∀ i, (i, ME.sl (σ i)) ∈ S ∧ (i, ME.rs (τ i)) ∈ S ∧
      ∀ j ∈ J i, (i, ME.lu (σ i) j) ∈ S ∧ (i, ME.uv j) ∈ S ∧ (i, ME.vr j (τ i)) ∈ S)
    (V : ℝ) (hV0 : 0 ≤ V) (hV : ∀ i, V ≤ ∑ j ∈ J i, b (i, .uv j))
    (haux : ∀ i, V ≤ b (i, .sl (σ i)) ∧ V ≤ b (i, .rs (τ i)) ∧
      ∀ j ∈ J i, b (i, .uv j) ≤ b (i, .lu (σ i) j) ∧ b (i, .uv j) ≤ b (i, .vr j (τ i))) :
    IsFlowOn dtl dhd dsrc dsnk b S (propFlow b σ τ J V) ∧
      flowVal dtl dhd dsrc (propFlow b σ τ J V) = V := by
  have hfj : ∀ i, univ.filter (fun j : Fin m => j ∈ J i) = J i := fun i => by ext; simp
  have hnn : ∀ e, 0 ≤ propFlow b σ τ J V e := by
    rintro ⟨i, _ | _ | _ | _ | _⟩ <;> simp only [propFlow] <;> split_ifs <;>
      first | exact hV0 | exact le_rfl | exact div_nonneg (mul_nonneg (hb _) hV0) (sum_nonneg fun j _ => hb _)
  have hle : ∀ e, propFlow b σ τ J V e ≤ b e := by
    rintro ⟨i, _ | _ | _ | _ | _⟩ <;> simp only [propFlow]
    · split_ifs with h
      · subst h; exact (haux i).1
      · exact hb _
    · split_ifs with h
      · obtain ⟨rfl, hj⟩ := h
        exact (aux_div_le (hb _) hV0 (hV i)).trans ((haux i).2.2 _ hj).1
      · exact hb _
    · split_ifs with h
      · exact aux_div_le (hb _) hV0 (hV i)
      · exact hb _
    · split_ifs with h
      · obtain ⟨rfl, hj⟩ := h
        exact (aux_div_le (hb _) hV0 (hV i)).trans ((haux i).2.2 _ hj).2
      · exact hb _
    · split_ifs with h
      · subst h; exact (haux i).2.1
      · exact hb _
  have hoff : ∀ e ∉ S, propFlow b σ τ J V e = 0 := by
    intro e he
    rcases e with ⟨i, _ | _ | _ | _ | _⟩ <;> simp only [propFlow]
    · split_ifs with h
      · subst h; exact absurd (hS i).1 he
      · rfl
    · split_ifs with h
      · obtain ⟨rfl, hj⟩ := h
        exact absurd ((hS i).2.2 _ hj).1 he
      · rfl
    · split_ifs with h
      · exact absurd ((hS i).2.2 _ h).2.1 he
      · rfl
    · split_ifs with h
      · obtain ⟨rfl, hj⟩ := h
        exact absurd ((hS i).2.2 _ hj).2.2 he
      · rfl
    · split_ifs with h
      · subst h; exact absurd (hS i).2.1 he
      · rfl
  have hcons : ∀ v : DV k m R, v ≠ dsrc → v ≠ dsnk →
      ∑ e ∈ univ.filter (fun e => dhd e = v), propFlow b σ τ J V e =
        ∑ e ∈ univ.filter (fun e => dtl e = v), propFlow b σ τ J V e := by
    rintro (x | ⟨i, a⟩) hv1 hv2
    · by_cases h0 : x = 0
      · exact (hv1 (by simp [dsrc, h0])).elim
      by_cases hl : x = Fin.last k
      · exact (hv2 (by simp [dsnk, hl])).elim
      have hxv : x.val ≠ 0 := fun h => h0 (Fin.ext (by simpa using h))
      have hxk : x.val ≠ k := fun h => hl (Fin.ext (by simpa using h))
      have hxlt := x.isLt
      obtain ⟨i', hi'⟩ : ∃ i' : Fin k, x = i'.succ :=
        ⟨⟨x.val - 1, by omega⟩, Fin.ext (by simp; omega)⟩
      obtain ⟨i, hi⟩ : ∃ i : Fin k, x = i.castSucc :=
        ⟨⟨x.val, by omega⟩, Fin.ext (by simp)⟩
      have hA : ∑ e ∈ univ.filter (fun e => dhd e = (Sum.inl x : DV k m R)),
          propFlow b σ τ J V e = ∑ τ', propFlow b σ τ J V (i', .rs τ') := by
        rw [hi']; exact (dag_inout_s (propFlow b σ τ J V) i').2.1
      have hB : ∑ e ∈ univ.filter (fun e => dtl e = (Sum.inl x : DV k m R)),
          propFlow b σ τ J V e = ∑ σ', propFlow b σ τ J V (i, .sl σ') := by
        rw [hi]; exact (dag_inout_s (propFlow b σ τ J V) i).1
      rw [hA, hB]
      simp [propFlow]
    · rcases a with s' | j | j | t'
      · rw [aux_l_in, aux_l_out]
        simp only [propFlow]
        by_cases hs : s' = σ i
        · simp only [hs, true_and, if_true]
          rw [← sum_filter, hfj i]
          exact (aux_sumfrac (J i) (fun j => b (i, .uv j)) hV0 (hV i)).symm
        · simp [hs]
      · rw [aux_u_in, aux_u_out]
        simp only [propFlow]
        by_cases hj : j ∈ J i
        · simp [hj]
        · simp [hj]
      · rw [aux_v_in, aux_v_out]
        simp only [propFlow]
        by_cases hj : j ∈ J i
        · simp [hj]
        · simp [hj]
      · rw [aux_r_in, aux_r_out]
        simp only [propFlow]
        by_cases ht : t' = τ i
        · simp only [ht, true_and, if_true]
          rw [← sum_filter, hfj i]
          exact aux_sumfrac (J i) (fun j => b (i, .uv j)) hV0 (hV i)
        · simp [ht]
  have hdh : univ.filter (fun e : DE k m R => dhd e = dsrc) = ∅ := by
    ext ⟨i', a⟩
    rcases a with _ | _ | _ | _ | _ <;> simp [dhd, dsrc]
  have hsrcEq : (dsrc : DV k m R) = Sum.inl (⟨0, hk⟩ : Fin k).castSucc := by
    unfold dsrc; congr 1 <;> simp
  have hfv : flowVal dtl dhd dsrc (propFlow b σ τ J V) = V := by
    unfold flowVal
    rw [hdh, sum_empty, sub_zero, hsrcEq, (dag_inout_s (propFlow b σ τ J V) ⟨0, hk⟩).1]
    simp [propFlow]
  exact ⟨{ nonneg := hnn, le_cap := hle, off := hoff, cons := fun v h1 h2 => hcons v h1 h2 }, hfv⟩

end Withholding.Skel
