import TreeCycle.Gaps.PathEntryFlow
import TreeCycle.Gaps.L47_gm_mem_core_iff

open scoped BigOperators
namespace TriMarket.Gaps.PathEntry
open Finset
set_option linter.unusedSectionVars false
variable {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]

theorem matching_pay_le (S : Finset (V × J)) (P : Finset (V → J))
    (hP : P ∈ gmatchingsIn S) (p : V × J → ℝ) (h0 : ∀ x, 0 ≤ p x) :
    (∑ t ∈ P, gpay p t) ≤ ∑ x ∈ S, p x := by
  classical
  obtain ⟨_, hm, hx⟩ := Finset.mem_filter.mp hP
  rw [← (gm_sum_biUnion p).2 P hm]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.biUnion_subset.mpr hx) (fun x _ _ => h0 x)

theorem worth_monotone (M : GMarket V J) {S T : Finset (V × J)} (h : S ⊆ T) :
    M.v S ≤ M.v T := by
  classical
  unfold GMarket.v
  apply Finset.sup'_le
  intro P hP
  obtain ⟨hcard, hmatch, hteam⟩ := Finset.mem_filter.mp hP
  have hp : P ∈ gmatchingsIn T := Finset.mem_filter.mpr ⟨hcard, hmatch, fun t ht => (hteam t ht).trans h⟩
  exact Finset.le_sup' (fun P => ∑ t ∈ P, M.worth t) hp

def lump (e : V × J) (Δ : ℝ) (x : V × J) : ℝ := if x = e then Δ else 0

theorem sum_lump (e : V × J) (Δ : ℝ) : (∑ x, lump e Δ x) = Δ := by
  classical
  unfold lump
  simp

theorem mem_gmembers (t : V → J) (x : V × J) : x ∈ gmembers t ↔ t x.1 = x.2 := by
  rcases x with ⟨i,j⟩
  simp only [gmembers, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
  exact ⟨fun ⟨a,h1,h2⟩ => h1 ▸ h2, fun h => ⟨i,rfl,h⟩⟩

theorem team_lump (e : V × J) (Δ : ℝ) (t : V → J) :
    gpay (lump e Δ) t = if e ∈ gmembers t then Δ else 0 := by
  classical
  rw [← (gm_sum_biUnion (lump e Δ)).1]
  simp [lump]

theorem matching_lump (e : V × J) (Δ : ℝ) (P : Finset (V → J))
    (hP : GIsMatching P) :
    (∑ t ∈ P, gpay (lump e Δ) t) = if e ∈ P.biUnion gmembers then Δ else 0 := by
  classical
  rw [← (gm_sum_biUnion (lump e Δ)).2 P hP]
  simp [lump]

variable {n : ℕ}

theorem pathScore_vertex (B : (Fin n × J) → (Fin n × J) → ℝ)
    (ω : Fin n × J → ℝ) (t : Fin n → J) :
    pathScore B ω t = pathScore B 0 t + gpay ω t := by
  unfold pathScore gpay
  simp only [Finset.sum_add_distrib, Pi.zero_apply, zero_add]
  ring

/-- The last payoff step of entry. It requires only a proved maximum of
the penalized residual matching problem; an old attaining matching that
omits the entrant forces the entrant's residual price to be exactly zero. -/
theorem protected_entry_from_residual (hn : 0 < n) (M : GMarket (Fin n) J)
    (B : (Fin n × J) → (Fin n × J) → ℝ) (hW : ∀ t, M.worth t = pathScore B 0 t)
    (e : Fin n × J) (off : Fin n × J → ℝ) (h0 : ∀ x, 0 ≤ off x) (he : off e = 0)
    (Δ : ℝ) (hnΔ : 0 ≤ Δ)
    (hbound : ∀ P ∈ gmatchingsIn Finset.univ,
      (∑ t ∈ P, (M.worth t - gpay off t - gpay (lump e Δ) t)) ≤ M.v univ - (∑ x, off x) - Δ)
    (hatt : ∃ P ∈ gmatchingsIn (Finset.univ.erase e),
      (∑ t ∈ P, (M.worth t - gpay off t - gpay (lump e Δ) t)) = M.v univ - (∑ x, off x) - Δ) :
    ∃ y ∈ M.core, y e = Δ ∧ ∀ x, off x ≤ y x := by
  classical
  let s : (Fin n → J) → ℝ := fun t => M.worth t - gpay off t - gpay (lump e Δ) t
  let ω : Fin n × J → ℝ := fun x => -off x - lump e Δ x
  have hs (t : Fin n → J) : pathScore B ω t = s t := by
    rw [pathScore_vertex, ← hW]
    simp only [s, gpay, ω, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    ring
  obtain ⟨q,P,hP,hq,_,hcover,hval⟩ := exists_signed_path_cover hn Finset.univ B ω
  simp only [Finset.subset_univ, forall_const, hs] at hcover hval
  have hT : (∑ x, q x) ≤ M.v univ - (∑ x, off x) - Δ := hval ▸ hbound P hP
  obtain ⟨Q,hQ,hvalQ⟩ := hatt
  have hQ' : (∑ t ∈ Q, s t) = M.v univ - (∑ x, off x) - Δ := hvalQ
  have hl : M.v univ - (∑ x, off x) - Δ ≤ ∑ x ∈ Finset.univ.erase e, q x := by
    rw [← hQ']
    exact (Finset.sum_le_sum (s := Q) (fun t _ => hcover t)).trans (matching_pay_le _ Q hQ q hq)
  have hqsum := Finset.sum_erase_add (Finset.univ : Finset (Fin n × J)) q (Finset.mem_univ e)
  have hqe : q e = 0 := by linarith [hq e]
  have hqexact : (∑ x, q x) = M.v univ - (∑ x, off x) - Δ := by linarith
  let y : Fin n × J → ℝ := fun x => q x + off x + lump e Δ x
  have hB (x : Fin n × J) : 0 ≤ lump e Δ x := by
    unfold lump
    split <;> simp [hnΔ]
  refine ⟨y, (gm_mem_core_iff M y).mpr ⟨fun x => by dsimp [y]; linarith [hq x, h0 x, hB x], ?_, ?_⟩,
    by simp [y, hqe, he, lump], fun x => by dsimp [y]; linarith [hq x, hB x]⟩
  · intro t
    have hw := hcover t
    simp only [s] at hw
    simp only [gpay, y, Finset.sum_add_distrib] at hw ⊢
    linarith
  · simp only [y, Finset.sum_add_distrib, sum_lump, hqexact]
    ring

end TriMarket.Gaps.PathEntry
#print axioms TriMarket.Gaps.PathEntry.protected_entry_from_residual
