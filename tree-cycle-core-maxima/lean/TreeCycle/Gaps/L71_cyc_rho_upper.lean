import TreeCycle.Gaps.DefsGraph
import TreeCycle.Gaps.DefsSimplex
import TreeCycle.Pilot.Main
import TreeCycle.Gaps.L49_gm_unmatched_le
import TreeCycle.Gaps.L62_cyc_T
import TreeCycle.Gaps.L66_cyc_matching
import TreeCycle.Gaps.L67_cyc_unmatched
import TreeCycle.Gaps.L69_cyc_coreMax_cL0
import TreeCycle.Gaps.L70_cyc_attain_one

/-!
# Gaps lemma L71: `cyc_rho_upper`

Group: cycle. Difficulty guess: medium. Uses: `gm_unmatched_le` (L49_gm_unmatched_le), `cyc_T` (L62_cyc_T), `cyc_matching` (L66_cyc_matching), `cyc_unmatched` (L67_cyc_unmatched), `cyc_coreMax_cL0` (L69_cyc_coreMax_cL0), `cyc_attain_one` (L70_cyc_attain_one).

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `GAPS/check_lemma.sh` compares it with `GAPS/frozen/L71_cyc_rho_upper.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Gaps

open Finset TriMarket TriMarket.Pilot

/-- Cardinality of the set `W` of the proof of `cyc_rho_upper`: `2q+2` distinct players. -/
private lemma cycW_card {V : Type*} [DecidableEq V] (q : ℕ) (a b : V) (hab : a ≠ b) :
    (({(a, Lab.L 0), (b, Lab.L (Fin.last q))} : Finset (V × Lab q)) ∪
        univ.image (fun k : Fin q => (b, Lab.O k)) ∪
          univ.image (fun k : Fin q => (a, Lab.R k))).card = 2 * q + 2 := by
  have hA : ({(a, Lab.L 0), (b, Lab.L (Fin.last q))} : Finset (V × Lab q)).card = 2 :=
    Finset.card_pair (by simp [hab])
  have hO : (univ.image (fun k : Fin q => (b, Lab.O k))).card = q := by
    rw [Finset.card_image_of_injective _ (fun x y h => by simpa using h)]
    simp
  have hR : (univ.image (fun k : Fin q => (a, Lab.R k))).card = q := by
    rw [Finset.card_image_of_injective _ (fun x y h => by simpa using h)]
    simp
  have d1 : Disjoint ({(a, Lab.L 0), (b, Lab.L (Fin.last q))} : Finset (V × Lab q))
      (univ.image (fun k : Fin q => (b, Lab.O k))) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
      true_and] at hx1 hx2
    obtain ⟨k, rfl⟩ := hx2
    simp [hab, hab.symm] at hx1
  have d2 : Disjoint ({(a, Lab.L 0), (b, Lab.L (Fin.last q))} ∪
      univ.image (fun k : Fin q => (b, Lab.O k))) (univ.image (fun k : Fin q => (a, Lab.R k))) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and] at hx1 hx2
    obtain ⟨k, rfl⟩ := hx2
    simp [hab, hab.symm] at hx1
  rw [Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1, hA, hO, hR]
  ring

/-- thm:class(a) (paper l. 769–774, `lem:partial`(ii)): `ρ(M_(G,q)) ≤ 1/(2q+2)`.

**Proof hint.** If `θ ≤ 0` done (`1/(2q+2) > 0`). Otherwise let `W = {(c 2, L 0), (c 1, L last)} ∪ (univ.image fun k => (c 1, O k)) ∪ (univ.image fun k => (c 2, R k))`, a set of `2q+2` distinct players (`hc`) inside `U` (`cyc_unmatched`). `H i ≥ 1` on `W` (`hH i`.2 applied to the witnesses of `cyc_coreMax_cL0` and `cyc_attain_one`). Then `θ (2q+2) ≤ ∑_W θ H_i ≤ ∑_W p ≤ ∑_U p ≤ η = 1` (`Finset.sum_le_sum`, `Finset.sum_le_sum_of_subset_of_nonneg`, `gm_unmatched_le`, `cyc_T`, `cyc_matching`); `le_div_iff₀`. It is fine to avoid the Finset `W` and bound the four groups of terms separately, as in `tri_rho_upper` (L26). -/
theorem cyc_rho_upper {V : Type*} [Fintype V] [DecidableEq V] {q n : ℕ} {c : Fin (n + 3) → V} (hc : Function.Injective c)
    (H : V × Lab q → ℝ) (hH : ∀ i, IsCoreMaxIn (Mcyc q n c).core i (H i)) (θ : ℝ)
    (p : V × Lab q → ℝ) (hp : p ∈ (Mcyc q n c).core) (hθ : ProtectedR H θ p) :
    θ ≤ 1 / (2 * (q : ℝ) + 2) := by
  classical
  have hM := cyc_matching (q := q) hc
  have hTv := (cyc_T q n c).1
  have hun := gm_unmatched_le (Mcyc q n c) hM.1 hp
  rw [hTv, hM.2.2] at hun
  have hη : ∑ i ∈ univ \ (cycP q n c).biUnion gmembers, p i ≤ 1 := by linarith
  have hnn : ∀ i, 0 ≤ p i := ((gm_mem_core_iff (Mcyc q n c) p).1 hp).1
  have hU := cyc_unmatched (q := q) hc
  have hH1 : ∀ i, (∃ p' ∈ (Mcyc q n c).core, p' i = 1) → 1 ≤ H i := by
    rintro i ⟨p', hp', hpi⟩
    have := (hH i).2 p' hp'
    linarith
  obtain ⟨W, hWdef⟩ : ∃ W : Finset (V × Lab q), W =
      ({(c 2, Lab.L 0), (c 1, Lab.L (Fin.last q))} : Finset (V × Lab q)) ∪
        univ.image (fun k : Fin q => (c 1, Lab.O k)) ∪
          univ.image (fun k : Fin q => (c 2, Lab.R k)) := ⟨_, rfl⟩
  have hWU : W ⊆ univ \ (cycP q n c).biUnion gmembers := by
    intro x hx
    rw [hWdef] at hx
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and] at hx
    rcases hx with ((hx | hx) | ⟨k, hk⟩) | ⟨k, hk⟩
    · rw [hx]; exact hU.2.1
    · rw [hx]; exact hU.2.2.1
    · rw [← hk]; exact (hU.2.2.2 k).1
    · rw [← hk]; exact (hU.2.2.2 k).2
  have hWH : ∀ i ∈ W, 1 ≤ H i := by
    intro i hi
    rw [hWdef] at hi
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and] at hi
    rcases hi with ((hi | hi) | ⟨k, hk⟩) | ⟨k, hk⟩
    · rw [hi]; exact hH1 _ (cyc_coreMax_cL0 (q := q) hc).1
    · rw [hi]; exact hH1 _ (cyc_attain_one (q := q) hc).1
    · rw [← hk]; exact hH1 _ ((cyc_attain_one (q := q) hc).2 k).1
    · rw [← hk]; exact hH1 _ ((cyc_attain_one (q := q) hc).2 k).2
  have hcard : W.card = 2 * q + 2 := by
    have h21 : c 2 ≠ c 1 := by
      intro h
      have h' := congrArg Fin.val (hc h)
      simp [Nat.mod_eq_of_lt (show 2 < n + 3 by omega)] at h'
    rw [hWdef]
    exact cycW_card q (c 2) (c 1) h21
  have hsumW : 0 ≤ θ → ∑ i ∈ W, θ ≤ ∑ i ∈ W, p i := fun hθ0 =>
    Finset.sum_le_sum fun i hi => le_trans (le_mul_of_one_le_right hθ0 (hWH i hi)) (hθ i)
  rcases le_or_gt θ 0 with hθ0 | hθ0
  · have : (0 : ℝ) < 1 / (2 * (q : ℝ) + 2) := by positivity
    linarith
  have hmain : θ * (2 * (q : ℝ) + 2) ≤ 1 := by
    calc θ * (2 * (q : ℝ) + 2) = ∑ i ∈ W, θ := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]; push_cast; ring
      _ ≤ ∑ i ∈ W, p i := hsumW hθ0.le
      _ ≤ ∑ i ∈ univ \ (cycP q n c).biUnion gmembers, p i :=
          Finset.sum_le_sum_of_subset_of_nonneg hWU (fun i _ _ => hnn i)
      _ ≤ 1 := hη
  exact (le_div_iff₀ (by positivity)).2 hmain

end TriMarket.Gaps
