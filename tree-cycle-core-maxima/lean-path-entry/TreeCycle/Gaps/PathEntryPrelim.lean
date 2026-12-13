import TreeCycle.Gaps.PathEntryPayoff

open scoped BigOperators
namespace TriMarket.Gaps.PathEntry
open Finset
set_option linter.unusedSectionVars false
variable {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]

/-- Equivalent team inequalities for the subgame; the total is on S only. -/
def TeamCore (M : GMarket V J) (S : Finset (V × J)) (p : V × J → ℝ) : Prop :=
  (∀ x ∈ S, 0 ≤ p x) ∧ (∀ t, gmembers t ⊆ S → M.worth t ≤ gpay p t) ∧
  (∑ x ∈ S, p x) = M.v S

theorem teamCore_subgame_iff (M : GMarket V J) (S : Finset (V × J)) (p : V × J → ℝ) :
    TeamCore M S p ↔ (∑ x ∈ S, p x) = M.v S ∧
      ∀ T ⊆ S, M.v T ≤ ∑ x ∈ T, p x := by
  classical
  constructor
  · rintro ⟨h0,hcover,hval⟩
    refine ⟨hval, fun T hTS => ?_⟩
    unfold GMarket.v
    apply Finset.sup'_le
    intro P hP
    obtain ⟨_, hm, hteams⟩ := Finset.mem_filter.mp hP
    calc
      _ ≤ ∑ t ∈ P, gpay p t := Finset.sum_le_sum (fun t ht => hcover t ((hteams t ht).trans hTS))
      _ = ∑ x ∈ P.biUnion gmembers, p x := ((gm_sum_biUnion p).2 P hm).symm
      _ ≤ ∑ x ∈ T, p x :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.biUnion_subset.mpr hteams)
          (fun x hx _ => h0 x (hTS hx))
  · rintro ⟨hval,hcoal⟩
    refine ⟨?_, fun t ht => ?_, hval⟩
    · intro x hx
      have h := hcoal {x} (Finset.singleton_subset_iff.mpr hx)
      rw [Finset.sum_singleton] at h
      exact le_trans ((gm_worth_le_v M).1 _) h
    · have h := hcoal (gmembers t) ht
      rw [(gm_sum_biUnion p).1] at h
      apply le_trans ?_ h
      have hsing : GIsMatching ({t} : Finset (V → J)) := by
        intro a ha b hb hab
        rw [Finset.mem_singleton] at ha hb
        exact absurd (ha.trans hb.symm) hab
      simpa only [Finset.sum_singleton] using (gm_worth_le_v M).2 {t} (gmembers t) hsing
        (fun a ha => by rw [Finset.mem_singleton.mp ha])

/-- A matching attaining the coalition optimum is tight team by team.
All players of the coalition omitted by it have zero payoff. -/
theorem optimal_matching_tight (M : GMarket V J) (S : Finset (V × J)) (z : V × J → ℝ)
    (hz : TeamCore M S z) (P : Finset (V → J)) (hP : P ∈ gmatchingsIn S)
    (hv : (∑ t ∈ P, M.worth t) = M.v S) :
    (∀ t ∈ P, gpay z t = M.worth t) ∧
      ∀ x ∈ S, x ∉ P.biUnion gmembers → z x = 0 := by
  classical
  obtain ⟨_, hm, hc⟩ := Finset.mem_filter.mp hP
  let U := P.biUnion gmembers
  have hU : U ⊆ S := Finset.biUnion_subset.mpr hc
  have hTeam (t : V → J) (ht : t ∈ P) : M.worth t ≤ gpay z t := hz.2.1 _ (hc t ht)
  have hh : (∑ t ∈ P, M.worth t) ≤ ∑ t ∈ P, gpay z t := Finset.sum_le_sum hTeam
  have hs := Finset.sum_le_sum_of_subset_of_nonneg hU (fun x hx _ => hz.1 x hx)
  rw [(gm_sum_biUnion z).2 P hm] at hs
  have hEq : (∑ t ∈ P, gpay z t) = M.v S := le_antisymm (hs.trans_eq hz.2.2) (hv ▸ hh)
  constructor
  · intro t ht
    have hsum : (∑ u ∈ P, (gpay z u - M.worth u)) = 0 := by
      rw [Finset.sum_sub_distrib, hEq, hv, sub_self]
    have hx := Finset.single_le_sum (f := fun u => gpay z u - M.worth u)
      (fun u hu => sub_nonneg.mpr (hTeam u hu)) ht
    linarith [hTeam t ht]
  · intro x hx hxu
    have hsub : U ⊆ S.erase x := fun a ha =>
      Finset.mem_erase.mpr ⟨fun eq => hxu (eq ▸ ha), hU ha⟩
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun a ha _ => hz.1 a (Finset.mem_of_mem_erase ha))
    have hadd := Finset.sum_erase_add S z hx
    rw [show (∑ a ∈ U, z a) = M.v S from ((gm_sum_biUnion z).2 P hm).trans hEq] at hle
    linarith [hz.1 x hx, hz.2.2]

theorem perfect_matching_pay (P : Finset (V → J)) (hP : GIsMatching P)
    (hp : P.card = Fintype.card J) (p : V × J → ℝ) :
    (∑ t ∈ P, gpay p t) = ∑ x, p x := by
  classical
  rw [← (gm_sum_biUnion p).2 P hP]
  have eq : P.biUnion gmembers = Finset.univ := by
    apply Finset.eq_univ_iff_forall.mpr
    rintro ⟨i,j⟩
    have hinj : Set.InjOn (fun t : V → J => t i) (↑P : Set (V → J)) := by
      intro t ht u hu h
      by_contra hh
      exact hP t ht u hu hh i h
    have himage : P.image (fun t => t i) = (Finset.univ : Finset J) :=
      Finset.eq_univ_of_card _ (by rw [Finset.card_image_of_injOn hinj, hp])
    have hj : j ∈ P.image (fun t => t i) := himage ▸ Finset.mem_univ j
    obtain ⟨t, ht, hj⟩ := Finset.mem_image.mp hj
    exact Finset.mem_biUnion.mpr ⟨t, ht, (mem_gmembers t (i,j)).mpr hj⟩
  rw [eq]

/-- Maximum total worth in the original game is attained by a perfect matching
as soon as a reference sector exists. -/
theorem exists_perfect_optimum (M : GMarket V J) (hn : ∀ t, 0 ≤ M.worth t) (d : V) :
    ∃ P : Finset (V → J), P ∈ gmatchingsIn Finset.univ ∧ P.card = Fintype.card J ∧
      (∑ t ∈ P, M.worth t) = M.v Finset.univ := by
  have h := exists_saturated_value M hn d Finset.univ
  simpa only [Finset.mem_univ, implies_true, Finset.filter_true, Finset.card_univ] using
    (show ∃ P ∈ gmatchingsIn (Finset.univ.filter (fun x : V × J => x.1 = d → x.2 ∈ (Finset.univ : Finset J))),
      P.card = Finset.univ.card ∧ (∑ t ∈ P, M.worth t) =
          M.v (Finset.univ.filter (fun x : V × J => x.1 = d → x.2 ∈ (Finset.univ : Finset J))) from
      by obtain ⟨P,hP,hs,_,hw⟩ := h; exact ⟨P,hP,hs,hw⟩)

end TriMarket.Gaps.PathEntry
