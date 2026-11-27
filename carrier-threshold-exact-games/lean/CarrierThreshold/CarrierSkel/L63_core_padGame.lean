import CarrierThreshold.CarrierSkel.DefsCommon
import CarrierThreshold.CarrierSkel.DefsPad
import CarrierThreshold.CarrierSkel.L61_restr_facts
import CarrierThreshold.CarrierSkel.L62_sum_padAlloc

/-!
# Lemma L63: `core_padGame`

Group: pad. Difficulty guess: hard. Uses: `restr_facts` (L61_restr_facts), `sum_padAlloc` (L62_sum_padAlloc).
-/

namespace CarrierSkel

open Finset
open Carrier (Core Exact slack carrierDiffs etaSet)

/-- Core of the null-padded game: new players get `0` and old players form a core point (note.md l.
71: `Core(v) × {0}`).

**Proof hint.** (→) For new `j`, the constraint at `{j}` reads `w ∅ = 0 ≤ y j` (`restr h {j} = ∅`). The
constraint at `padSet h univ` reads `w univ ≤ ∑_{old} y` (`restr_facts`), and efficiency is `∑ y
= w univ`; so `∑_{new} y ≤ 0` (`Finset.sum_compl_add_sum`), whence every new `y j = 0`
(`Finset.sum_eq_zero_iff_of_nonneg`). Then `y = padAlloc (fun i => y (Fin.castLE h i))`
(`funext`, split on `j.val < m`), and `sum_padAlloc` with `restr_facts` gives the core
conditions of `w` (coalition `U` ↦ `padSet h U`). (←) Same identity `y = padAlloc …`, then `∑_T
y = ∑_{restr T} x ≥ w (restr T)` and `restr h univ = univ`. -/
theorem core_padGame {m n : ℕ} (h : m ≤ n) {w : Finset (Fin m) → ℝ} (hw0 : w ∅ = 0) (y : Fin n → ℝ) :
    y ∈ Core (padGame h w) ↔
      (∀ j : Fin n, m ≤ j.val → y j = 0) ∧ (fun i => y (Fin.castLE h i)) ∈ Core w := by
  obtain ⟨hR, -, hR2, -, -⟩ := restr_facts h
  have hRj : ∀ j : Fin n, m ≤ j.val → restr h ({j} : Finset (Fin n)) = ∅ := by
    intro j hj
    rw [Finset.eq_empty_iff_forall_notMem]
    intro i hi
    simp only [restr, mem_filter, mem_univ, true_and, mem_singleton] at hi
    have hv := congrArg Fin.val hi
    have hl := i.isLt
    simp only [Fin.coe_castLE] at hv
    omega
  have hyx : ∀ y : Fin n → ℝ, (∀ j : Fin n, m ≤ j.val → y j = 0) →
      y = padAlloc (fun i => y (Fin.castLE h i)) := by
    intro y hzero
    funext j
    by_cases hj : j.val < m
    · simp only [padAlloc, dif_pos hj]
      exact congrArg y (Fin.ext rfl)
    · simp only [padAlloc, dif_neg hj]
      exact hzero j (not_lt.1 hj)
  constructor
  · rintro ⟨hsum, hT⟩
    have hsum' : ∑ i, y i = w univ := by simpa [padGame, hR] using hsum
    have hnew_nonneg : ∀ j : Fin n, m ≤ j.val → 0 ≤ y j := by
      intro j hj
      have h1 := hT {j}
      simp only [padGame] at h1
      rw [hRj j hj, hw0, Finset.sum_singleton] at h1
      exact h1
    have hold := hT (univ.filter fun j : Fin n => j.val < m)
    have hRold : restr h (univ.filter fun j : Fin n => j.val < m) = univ := by
      ext i
      simp [restr]
    have hold' : w univ ≤ ∑ i ∈ univ.filter (fun j : Fin n => j.val < m), y i := by
      simpa [padGame, hRold] using hold
    have hsplit := Finset.sum_filter_add_sum_filter_not univ (fun j : Fin n => j.val < m) y
    have hnewsum : ∑ j ∈ univ.filter (fun j : Fin n => ¬ j.val < m), y j ≤ 0 := by
      linarith
    have hnn : ∀ k ∈ univ.filter (fun j : Fin n => ¬ j.val < m), 0 ≤ y k := by
      intro k hk
      simp only [mem_filter, mem_univ, true_and] at hk
      exact hnew_nonneg k (not_lt.1 hk)
    have hzero : ∀ j : Fin n, m ≤ j.val → y j = 0 := by
      intro j hj
      have hs0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1
        (le_antisymm hnewsum (Finset.sum_nonneg hnn))
      exact hs0 j (by simp only [mem_filter, mem_univ, true_and]; omega)
    refine ⟨hzero, ?_⟩
    obtain ⟨x, hx⟩ : ∃ x : Fin m → ℝ, x = fun i => y (Fin.castLE h i) := ⟨_, rfl⟩
    have hy : y = padAlloc x := by rw [hx]; exact hyx y hzero
    rw [← hx]
    refine ⟨?_, ?_⟩
    · have e : ∑ j, y j = ∑ j, padAlloc x j := Finset.sum_congr rfl (fun j _ => congrFun hy j)
      have e2 := sum_padAlloc h x univ
      rw [hR] at e2
      rw [← e2, ← e]
      exact hsum'
    · intro T
      have h1 := hT (padSet h T)
      have e1 : ∑ j ∈ padSet h T, y j = ∑ j ∈ padSet h T, padAlloc x j :=
        Finset.sum_congr rfl (fun j _ => congrFun hy j)
      have e2 := sum_padAlloc h x (padSet h T)
      rw [hR2 T] at e2
      have h1' : w T ≤ ∑ j ∈ padSet h T, y j := by
        simpa [padGame, hR2 T] using h1
      linarith
  · rintro ⟨hzero, hxc⟩
    obtain ⟨x, hx⟩ : ∃ x : Fin m → ℝ, x = fun i => y (Fin.castLE h i) := ⟨_, rfl⟩
    have hy : y = padAlloc x := by rw [hx]; exact hyx y hzero
    rw [← hx] at hxc
    obtain ⟨hs, hT⟩ := hxc
    show (∑ i, y i = padGame h w univ) ∧ ∀ T : Finset (Fin n), padGame h w T ≤ ∑ i ∈ T, y i
    refine ⟨?_, ?_⟩
    · have e2 := sum_padAlloc h x univ
      rw [hR] at e2
      have e : ∑ j, y j = ∑ j, padAlloc x j := Finset.sum_congr rfl (fun j _ => congrFun hy j)
      rw [e, e2, hs]
      simp [padGame, hR]
    · intro T
      have e3 := sum_padAlloc h x T
      have e4 : ∑ j ∈ T, y j = ∑ j ∈ T, padAlloc x j :=
        Finset.sum_congr rfl (fun j _ => congrFun hy j)
      show w (restr h T) ≤ ∑ i ∈ T, y i
      rw [e4, e3]
      exact hT (restr h T)

end CarrierSkel
