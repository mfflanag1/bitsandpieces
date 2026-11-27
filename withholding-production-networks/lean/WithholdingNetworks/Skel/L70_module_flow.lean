import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.DefsDag
import WithholdingNetworks.Skel.L67_dag_inout_lu
import WithholdingNetworks.Skel.L68_dag_inout_vr
import WithholdingNetworks.Skel.L69_dag_inout_s

/-!
# Lemma L70: `module_flow`

Group: dag. Difficulty guess: medium. Uses: `dag_inout_lu` (L67_dag_inout_lu), `dag_inout_vr` (L68_dag_inout_vr), `dag_inout_s` (L69_dag_inout_s).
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

private lemma aux_hne {k m R : ℕ} (i : Fin k) (v : MV m R) :
    (Sum.inr (i, v) : DV k m R) ≠ dsrc ∧ (Sum.inr (i, v) : DV k m R) ≠ dsnk :=
  ⟨by simp [dsrc], by simp [dsnk]⟩

private lemma aux_AM {k m R : ℕ} (cap : DE k m R → ℝ) (S : Finset (DE k m R))
    (f : DE k m R → ℝ) (hf : IsFlowOn dtl dhd dsrc dsnk cap S f) (i : Fin k) :
    ∑ σ, f (i, .sl σ) = ∑ j, f (i, .uv j) := by
  have hl : ∀ σ, f (i, .sl σ) = ∑ j, f (i, .lu σ j) := by
    intro σ
    have h := hf.cons (Sum.inr (i, MV.l σ)) (aux_hne i _).1 (aux_hne i _).2
    rw [aux_l_in, aux_l_out] at h
    exact h
  have hu : ∀ j, ∑ σ, f (i, .lu σ j) = f (i, .uv j) := by
    intro j
    have h := hf.cons (Sum.inr (i, MV.u j)) (aux_hne i _).1 (aux_hne i _).2
    rw [aux_u_in, aux_u_out] at h
    exact h
  calc ∑ σ, f (i, .sl σ) = ∑ σ, ∑ j, f (i, .lu σ j) := sum_congr rfl fun σ _ => hl σ
    _ = ∑ j, ∑ σ, f (i, .lu σ j) := sum_comm
    _ = ∑ j, f (i, .uv j) := sum_congr rfl fun j _ => hu j

private lemma aux_MB {k m R : ℕ} (cap : DE k m R → ℝ) (S : Finset (DE k m R))
    (f : DE k m R → ℝ) (hf : IsFlowOn dtl dhd dsrc dsnk cap S f) (i : Fin k) :
    ∑ j, f (i, .uv j) = ∑ τ, f (i, .rs τ) := by
  have hv : ∀ j, f (i, .uv j) = ∑ τ, f (i, .vr j τ) := by
    intro j
    have h := hf.cons (Sum.inr (i, MV.v j)) (aux_hne i _).1 (aux_hne i _).2
    rw [aux_v_in, aux_v_out] at h
    exact h
  have hr : ∀ τ, ∑ j, f (i, .vr j τ) = f (i, .rs τ) := by
    intro τ
    have h := hf.cons (Sum.inr (i, MV.r τ)) (aux_hne i _).1 (aux_hne i _).2
    rw [aux_r_in, aux_r_out] at h
    exact h
  calc ∑ j, f (i, .uv j) = ∑ j, ∑ τ, f (i, .vr j τ) := sum_congr rfl fun j _ => hv j
    _ = ∑ τ, ∑ j, f (i, .vr j τ) := sum_comm
    _ = ∑ τ, f (i, .rs τ) := sum_congr rfl fun τ _ => hr τ

/-- Every feasible flow carries its whole value through the middle edges of every module.

**Proof hint.** Conservation at `l_σ`, `u_j`, `v_j`, `r_τ` (`hf.cons`, with `dag_inout_*`; internal vertices differ from `dsrc`, `dsnk`) gives `Σ_σ f(i, sl σ) = Σ_j f(i, uv j) = Σ_τ f(i, rs τ)` (`Finset.sum_comm`). Conservation at `s_{i+1}` for `i + 1 < k` links module `i`'s `rs` edges to module `i+1`'s `sl` edges. `flowVal = Σ_σ f(0, sl σ)` (`dag_inout_s`). Induct on `i` (`Fin.induction`). -/
theorem module_flow {k m R : ℕ} (cap : DE k m R → ℝ) (S : Finset (DE k m R)) (f : DE k m R → ℝ)
    (hf : IsFlowOn dtl dhd dsrc dsnk cap S f) (i : Fin k) :
    flowVal dtl dhd dsrc f = ∑ j, f (i, .uv j) := by
  have key : ∀ n (hn : n < k), flowVal dtl dhd dsrc f = ∑ σ, f (⟨n, hn⟩, ME.sl σ) := by
    intro n
    induction n with
    | zero =>
      intro hn
      have h0 : ((⟨0, hn⟩ : Fin k).castSucc : Fin (k + 1)) = 0 := Fin.ext (by simp)
      have hsrcEq : (dsrc : DV k m R) = Sum.inl (⟨0, hn⟩ : Fin k).castSucc := by
        unfold dsrc; rw [h0]
      have hdh : univ.filter (fun e : DE k m R => dhd e = dsrc) = ∅ := by
        ext ⟨i', a⟩
        rcases a with _ | _ | _ | _ | _ <;> simp [dhd, dsrc]
      unfold flowVal
      rw [hdh, sum_empty, sub_zero, hsrcEq, (dag_inout_s f ⟨0, hn⟩).1]
    | succ n ih =>
      intro hn
      have ih' := ih (by omega)
      have hne1 : (Sum.inl (⟨n, by omega⟩ : Fin k).succ : DV k m R) ≠ dsrc := by
        intro h; simp [dsrc] at h
      have hne2 : (Sum.inl (⟨n, by omega⟩ : Fin k).succ : DV k m R) ≠ dsnk := by
        intro h
        simp [dsnk, Fin.ext_iff] at h
        omega
      have hc := hf.cons _ hne1 hne2
      rw [(dag_inout_s f ⟨n, by omega⟩).2.1] at hc
      have e1 : (⟨n, by omega⟩ : Fin k).succ = (⟨n + 1, hn⟩ : Fin k).castSucc := Fin.ext (by simp)
      rw [e1, (dag_inout_s f ⟨n + 1, hn⟩).1] at hc
      exact ih'.trans ((aux_AM cap S f hf ⟨n, by omega⟩).trans
        ((aux_MB cap S f hf ⟨n, by omega⟩).trans hc))
  have := key i.val i.isLt
  rw [this]
  exact aux_AM cap S f hf i

end Withholding.Skel
