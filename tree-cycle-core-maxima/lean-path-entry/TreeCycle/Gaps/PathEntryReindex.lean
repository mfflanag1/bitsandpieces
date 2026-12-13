import TreeCycle.Gaps.PathEntryGraph

open scoped BigOperators
namespace TriMarket.Gaps.PathEntry
open Finset
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {U V J : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
variable [Fintype J] [DecidableEq J]

def reindexMarket (η : U ≃ V) (M : GMarket V J) : GMarket U J where
  A i j := M.A (η i) (η j)

def reindexPlayers (η : U ≃ V) : (U × J) ≃ (V × J) :=
  Equiv.prodCongr η (Equiv.refl J)

def reindexTeams (η : U ≃ V) : (U → J) ≃ (V → J) where
  toFun t v := t (η.symm v)
  invFun t u := t (η u)
  left_inv t := by funext u; simp
  right_inv t := by funext v; simp

theorem payoff_reindex (η : U ≃ V) (z : V × J → ℝ) (t : U → J) :
    gpay (fun x => z (reindexPlayers η x)) t = gpay z (reindexTeams η t) := by
  unfold gpay
  have he := Equiv.sum_comp η (fun v => z (v,reindexTeams η t v))
  simpa [reindexTeams,reindexPlayers] using he

theorem worth_reindex (η : U ≃ V) (M : GMarket V J) (t : U → J) :
    (reindexMarket η M).worth t = M.worth (reindexTeams η t) := by
  unfold GMarket.worth reindexMarket
  let T := reindexTeams η t
  have he (u : U) : (∑ v, M.A (η u) (η v) (t u) (t v)) =
      ∑ w, M.A (η u) w (T (η u)) (T w) := by
    simpa [T,reindexTeams] using Equiv.sum_comp η (fun w => M.A (η u) w (T (η u)) (T w))
  simp only [he]
  exact Equiv.sum_comp η (fun u => ∑ v, M.A u v (T u) (T v))

theorem members_reindex (η : U ≃ V) (t : U → J) :
    (gmembers t).map (reindexPlayers η).toEmbedding = gmembers (reindexTeams η t) := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨⟨u,j⟩,hu,rfl⟩ := Finset.mem_map.mp hx
    simpa [mem_gmembers,reindexPlayers,reindexTeams] using hu
  · rintro hx
    rcases x with ⟨v,j⟩
    refine Finset.mem_map.mpr ⟨(η.symm v,j),?_,?_⟩
    · simpa [mem_gmembers,reindexTeams] using hx
    · simp [reindexPlayers]

theorem matching_reindex (η : U ≃ V) (P : Finset (U → J)) (S : Finset (U × J)) :
    P ∈ gmatchingsIn S ↔
      P.map (reindexTeams η).toEmbedding ∈ gmatchingsIn (S.map (reindexPlayers η).toEmbedding) := by
  classical
  rw [show P ∈ gmatchingsIn S ↔ GIsMatching P ∧ ∀ t ∈ P, gmembers t ⊆ S by
    simp [gmatchingsIn]]
  rw [show P.map (reindexTeams η).toEmbedding ∈ gmatchingsIn (S.map (reindexPlayers η).toEmbedding) ↔
    GIsMatching (P.map (reindexTeams η).toEmbedding) ∧
      ∀ t ∈ P.map (reindexTeams η).toEmbedding, gmembers t ⊆ S.map (reindexPlayers η).toEmbedding by
      simp [gmatchingsIn]]
  constructor
  · rintro ⟨hm,hC⟩
    constructor
    · intro t ht u hu hne v eq
      obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp ht
      obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hu
      exact hm a ha b hb (fun h => hne (congrArg (reindexTeams η) h)) (η.symm v) eq
    · intro t ht
      obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp ht
      change gmembers (reindexTeams η a) ⊆ _
      rw [← members_reindex]
      exact Finset.map_subset_map.mpr (hC a ha)
  · rintro ⟨hm,hC⟩
    constructor
    · intro t ht u hu hne v eq
      have ht' : reindexTeams η t ∈ P.map (reindexTeams η).toEmbedding :=
        Finset.mem_map.mpr ⟨t,ht,rfl⟩
      have hu' : reindexTeams η u ∈ P.map (reindexTeams η).toEmbedding :=
        Finset.mem_map.mpr ⟨u,hu,rfl⟩
      have hm' := hm (reindexTeams η t) ht' (reindexTeams η u) hu'
        (fun h => hne ((reindexTeams η).injective h)) (η v)
      apply hm'
      simpa [reindexTeams] using eq
    · intro t ht
      have hd := hC (reindexTeams η t) (Finset.mem_map.mpr ⟨t,ht,rfl⟩)
      rw [← members_reindex] at hd
      exact Finset.map_subset_map.mp hd

theorem value_reindex (η : U ≃ V) (M : GMarket V J) (S : Finset (U × J)) :
    (reindexMarket η M).v S = M.v (S.map (reindexPlayers η).toEmbedding) := by
  classical
  let E := reindexTeams (J := J) η
  have hsum (P : Finset (U → J)) :
      (∑ t ∈ P, (reindexMarket η M).worth t) = ∑ t ∈ P.map E.toEmbedding, M.worth t := by
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl (fun t _ => worth_reindex η M t)
  unfold GMarket.v
  apply le_antisymm
  · apply Finset.sup'_le
    intro P hP
    rw [hsum]
    exact Finset.le_sup' (fun P => ∑ t ∈ P, M.worth t) ((matching_reindex η P S).mp hP)
  · apply Finset.sup'_le
    intro Q hQ
    let P := Q.map E.symm.toEmbedding
    have he : P.map E.toEmbedding = Q := by
      ext t
      constructor
      · intro ht
        obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp ht
        obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hx
        simpa using hu
      · intro ht
        exact Finset.mem_map.mpr ⟨E.symm t, Finset.mem_map.mpr ⟨t,ht,rfl⟩, E.apply_symm_apply t⟩
    have hp : P ∈ gmatchingsIn S := (matching_reindex η P S).mpr (he.symm ▸ hQ)
    rw [← he, ← hsum]
    exact Finset.le_sup' (fun P => ∑ t ∈ P, (reindexMarket η M).worth t) hp

theorem reindex_old (η : U ≃ V) (d : U) (e : J) :
    (oldCoalition d e).map (reindexPlayers η).toEmbedding = oldCoalition (η d) e := by
  classical
  unfold oldCoalition
  rw [Finset.map_erase, Finset.map_univ_equiv]
  rfl

theorem teamCore_reindex (η : U ≃ V) (M : GMarket V J) (S : Finset (U × J))
    (z : V × J → ℝ) (hz : TeamCore M (S.map (reindexPlayers η).toEmbedding) z) :
    TeamCore (reindexMarket η M) S (fun x => z (reindexPlayers η x)) := by
  refine ⟨fun x hx => hz.1 _ (Finset.mem_map.mpr ⟨x,hx,rfl⟩), ?_, ?_⟩
  · intro t ht
    rw [worth_reindex, payoff_reindex]
    exact hz.2.1 _ (by rw [← members_reindex]; exact Finset.map_subset_map.mpr ht)
  · rw [value_reindex]
    exact (Finset.sum_map S (reindexPlayers η).toEmbedding z).symm.trans hz.2.2

theorem core_reindex_back (η : U ≃ V) (M : GMarket V J) (x : U × J → ℝ)
    (hx : x ∈ (reindexMarket η M).core) :
    (fun i => x ((reindexPlayers η).symm i)) ∈ M.core := by
  let y : V × J → ℝ := fun i => x ((reindexPlayers η).symm i)
  have hy : ∀ i, y (reindexPlayers η i) = x i := fun i => congrArg x ((reindexPlayers η).symm_apply_apply i)
  obtain ⟨h0,hc,ht⟩ := (gm_mem_core_iff _ _).mp hx
  refine (gm_mem_core_iff M y).mpr ⟨fun i => h0 _,?_ ,?_⟩
  · intro t
    have hh := hc ((reindexTeams η).symm t)
    rw [worth_reindex, Equiv.apply_symm_apply] at hh
    have he := payoff_reindex η y ((reindexTeams η).symm t)
    simp only [Equiv.apply_symm_apply,hy] at he
    exact hh.trans_eq he
  · have he := Equiv.sum_comp (reindexPlayers η) y
    simp only [hy] at he
    rw [← he, ht, value_reindex, Finset.map_univ_equiv]

/-- The original path theorem on arbitrary finite sector/label types.
The path ordering is an equivalence respecting the graph edges; outside
the entrant's sector all old core payoffs are preserved simultaneously. -/
theorem protected_entry_on_numbered_path {m : ℕ} (η : Fin (m+1) ≃ V)
    (G : SimpleGraph V)
    (hG : ∀ i j, G.Adj (η i) (η j) ↔ (orderedPathGraph m).Adj i j)
    (M : GMarket V J) (hM : M.OnGraph G)
    (d : V) (e : J) (z : V × J → ℝ) (hz : TeamCore M (oldCoalition d e) z) :
    ∃ y ∈ M.core, y (d,e) = M.v univ - M.v (oldCoalition d e) ∧
      ∀ x, x.1 ≠ d → z x ≤ y x := by
  let d' := η.symm d
  let M' := reindexMarket η M
  let z' : Fin (m+1) × J → ℝ := fun x => z (reindexPlayers η x)
  have hM' : M'.OnGraph (orderedPathGraph m) :=
    ⟨fun i j a b h => (hG i j).mp (hM.1 (η i) (η j) a b h),
      fun i j a b => hM.2 (η i) (η j) a b⟩
  have hd : η d' = d := η.apply_symm_apply d
  have hz' : TeamCore M' (oldCoalition d' e) z' := by
    apply teamCore_reindex η M
    rwa [reindex_old, hd]
  obtain ⟨x,hx,hpay,hprotected⟩ := protected_entry_on_path M' hM' d' e z' hz'
  let y : V × J → ℝ := fun i => x ((reindexPlayers η).symm i)
  refine ⟨y,core_reindex_back η M x hx,?_ ,?_⟩
  · change x (d',e) = _
    rw [hpay]
    dsimp [M']
    rw [value_reindex, value_reindex, Finset.map_univ_equiv, reindex_old, hd]
  · intro u hu
    let v := (reindexPlayers η).symm u
    have hv : v.1 ≠ d' := by
      intro h
      have eq := congrArg η h
      exact hu (by simpa [v, reindexPlayers, hd] using eq)
    simpa only [z',y,v, Equiv.apply_symm_apply] using hprotected v hv

/-- Coalitional form, using all subsets of the reduced player set rather
than the equivalent team inequalities. -/
theorem protected_entry_numbered_path_coalitional {m : ℕ} (η : Fin (m+1) ≃ V)
    (G : SimpleGraph V)
    (hG : ∀ i j, G.Adj (η i) (η j) ↔ (orderedPathGraph m).Adj i j)
    (M : GMarket V J) (hM : M.OnGraph G)
    (d : V) (e : J) (z : V × J → ℝ)
    (hvalue : ∑ x ∈ oldCoalition d e, z x = M.v (oldCoalition d e))
    (hcoal : ∀ T ⊆ oldCoalition d e, M.v T ≤ ∑ x ∈ T, z x) :
    ∃ y ∈ M.core, y (d,e) = M.v univ - M.v (oldCoalition d e) ∧
      ∀ x, x.1 ≠ d → z x ≤ y x :=
  protected_entry_on_numbered_path η G hG M hM d e z
    ((teamCore_subgame_iff M _ z).mpr ⟨hvalue,hcoal⟩)

end TriMarket.Gaps.PathEntry
#print axioms TriMarket.Gaps.PathEntry.protected_entry_numbered_path_coalitional
#print axioms TriMarket.Gaps.PathEntry.protected_entry_on_numbered_path
