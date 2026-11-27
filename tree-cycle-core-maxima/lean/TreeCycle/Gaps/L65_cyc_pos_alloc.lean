import TreeCycle.Gaps.DefsGraph
import TreeCycle.Gaps.DefsSimplex
import TreeCycle.Pilot.Main
import TreeCycle.Gaps.L19_coreR_of_core
import TreeCycle.Gaps.L47_gm_mem_core_iff
import TreeCycle.Gaps.L51_gm_shift_mem_core
import TreeCycle.Gaps.L58_cyc_lift_apply
import TreeCycle.Gaps.L62_cyc_T

/-!
# Gaps lemma L65: `cyc_pos_alloc`

Group: cycle. Difficulty guess: medium. Uses: `coreR_of_core` (L19_coreR_of_core), `gm_mem_core_iff` (L47_gm_mem_core_iff), `gm_shift_mem_core` (L51_gm_shift_mem_core), `cyc_lift_apply` (L58_cyc_lift_apply), `cyc_T` (L62_cyc_T).

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `GAPS/check_lemma.sh` compares it with `GAPS/frozen/L65_cyc_pos_alloc.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Gaps

open Finset TriMarket TriMarket.Pilot

/-- `lem:transfer`(b), iterated (paper l. 690–692, 718–722, 760–765): `M_(G,q)` has a core allocation with all coordinates at least `1/[K(q+1)]`, in particular positive.

**Proof hint.** Let `τ = 1/(3(q+1))`, `σ = 1/(K(q+1))`, `K = Fintype.card V ≥ 3` (`Fintype.card_le_of_injective c hc`). Start from `z₀ = cycLift q n c (castR (phi q)) ∈ core` (`cyc_T`, `coreR_of_core`, `Pilot.Main.triangle_phi_mem`). Shift by `δ u = -(τ - σ)` if `u ∈ {c 0, c 1, c 2}` and `δ u = σ` otherwise (`gm_shift_mem_core`): `∑ δ = -3(τ-σ) + (K-3)σ = 0` (`Finset.sum_ite`, card of `{c 0, c 1, c 2}` is 3 by `hc`). On `c 0, c 1, c 2` the lift equals `φ ≥ τ` (`cyc_lift_apply`, cast of `Pilot.Main.triangle_phi_ge`), so the shifted value is `≥ σ`; elsewhere it is `≥ 0 + σ` (lift ≥ 0 from `cyc_lift_covers` or `cyc_T`). -/
theorem cyc_pos_alloc {V : Type*} [Fintype V] [DecidableEq V] {q n : ℕ} {c : Fin (n + 3) → V} (hc : Function.Injective c) :
    ∃ z ∈ (Mcyc q n c).core, ∀ i, 1 / ((Fintype.card V : ℝ) * ((q : ℝ) + 1)) ≤ z i := by
  classical
  obtain ⟨τ, hτdef⟩ : ∃ τ : ℝ, τ = 1 / (3 * ((q : ℝ) + 1)) := ⟨_, rfl⟩
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℝ, σ = 1 / ((Fintype.card V : ℝ) * ((q : ℝ) + 1)) := ⟨_, rfl⟩
  rw [← hσdef]
  have hK : 3 ≤ Fintype.card V := by
    have := Fintype.card_le_of_injective c hc
    simp only [Fintype.card_fin] at this
    omega
  have hKpos : (0 : ℝ) < Fintype.card V := by exact_mod_cast (by omega : 0 < Fintype.card V)
  have hq1 : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  have hσnn : 0 ≤ σ := by rw [hσdef]; positivity
  -- the three sectors c 0, c 1, c 2 and their count
  obtain ⟨S, hSdef⟩ : ∃ S : Finset V, S = {c 0, c 1, c 2} := ⟨_, rfl⟩
  have hcardS : S.card = 3 := by
    rw [hSdef, Finset.card_eq_three]
    refine ⟨c 0, c 1, c 2, ?_, ?_, ?_, rfl⟩
    · intro h
      have h' := congrArg Fin.val (hc h)
      change 0 % (n + 3) = 1 % (n + 3) at h'
      rw [Nat.mod_eq_of_lt (by omega : 0 < n + 3), Nat.mod_eq_of_lt (by omega : 1 < n + 3)] at h'
      omega
    · intro h
      have h' := congrArg Fin.val (hc h)
      change 0 % (n + 3) = 2 % (n + 3) at h'
      rw [Nat.mod_eq_of_lt (by omega : 0 < n + 3), Nat.mod_eq_of_lt (by omega : 2 < n + 3)] at h'
      omega
    · intro h
      have h' := congrArg Fin.val (hc h)
      change 1 % (n + 3) = 2 % (n + 3) at h'
      rw [Nat.mod_eq_of_lt (by omega : 1 < n + 3), Nat.mod_eq_of_lt (by omega : 2 < n + 3)] at h'
      omega
  -- the triangle allocation phi lifted to the cycle, and its lower bound
  have hz0 : cycLift q n c (castR (phi q)) ∈ (Mcyc q n c).core :=
    (cyc_T q n c).2 _ (coreR_of_core (Mq q) (Pilot.Main.triangle_phi_mem q))
  obtain ⟨hnn0, -, -⟩ := (gm_mem_core_iff _ _).1 hz0
  have hge : ∀ (a : Fin 3) (j : Lab q), τ ≤ castR (phi q) (a, j) := by
    intro a j
    rw [hτdef]
    have h := Pilot.Main.triangle_phi_ge q (a, j)
    have h' : ((1 / (3 * ((q : ℚ) + 1)) : ℚ) : ℝ) ≤ ((phi q (a, j) : ℚ) : ℝ) := by exact_mod_cast h
    unfold castR
    push_cast at h' ⊢
    exact h'
  have hlift : ∀ (k : Fin (n + 3)) (j : Lab q), k.val < 3 →
      τ ≤ cycLift q n c (castR (phi q)) (c k, j) := by
    intro k j hk
    rw [(cyc_lift_apply hc _).1 k j, dif_pos hk]
    exact hge _ _
  -- the shift
  have hδsum : ∑ u : V, (σ - if u ∈ S then τ else 0) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Finset.sum_ite_mem,
      Finset.univ_inter, Finset.sum_const, hcardS, nsmul_eq_mul, nsmul_eq_mul, hσdef, hτdef]
    field_simp
    ring
  have hb : ∀ i : V × Lab q, σ ≤ cycLift q n c (castR (phi q)) i + (σ - if i.1 ∈ S then τ else 0) := by
    rintro ⟨u, j⟩
    by_cases hu : u ∈ S
    · rw [if_pos hu]
      rw [hSdef] at hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · have := hlift 0 j (by change 0 % (n + 3) < 3; rw [Nat.zero_mod]; omega)
        linarith
      · have := hlift 1 j (by change 1 % (n + 3) < 3; rw [Nat.mod_eq_of_lt (by omega : 1 < n + 3)]; omega)
        linarith
      · have := hlift 2 j (by change 2 % (n + 3) < 3; rw [Nat.mod_eq_of_lt (by omega : 2 < n + 3)]; omega)
        linarith
    · rw [if_neg hu]
      have := hnn0 (u, j)
      linarith
  refine ⟨fun i => cycLift q n c (castR (phi q)) i + (σ - if i.1 ∈ S then τ else 0), ?_, ?_⟩
  · exact gm_shift_mem_core (Mcyc q n c) hz0 (fun u => σ - if u ∈ S then τ else 0) hδsum
      (fun i => by linarith [hb i, hσnn])
  · intro i
    exact hb i

end TriMarket.Gaps
