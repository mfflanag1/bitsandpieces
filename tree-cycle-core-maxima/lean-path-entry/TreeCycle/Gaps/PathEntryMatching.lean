import TreeCycle.Gaps.DefsGraph
import TreeCycle.Gaps.PathEntryCompletion
import Mathlib.Logic.Equiv.Fintype

namespace TriMarket.Gaps.PathEntry
open Finset
open scoped BigOperators

variable {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]

omit [DecidableEq V] [Fintype J] in
private theorem section_injective (P : Finset (V → J)) (hm : GIsMatching P) (v : V) :
    Function.Injective (fun t : P => t.val v) := by
  intro t u htu
  by_contra hne
  apply hm t t.property u u.property (fun eq => hne (Subtype.ext eq)) v htu

omit [DecidableEq V] in
/-- Restrict a partial injection to its actual image, then biject the finite
complements. This keeps the chosen section exactly, not just its cardinality. -/
private theorem extend_between_sections (P : Finset (V → J)) (hm : GIsMatching P)
    (v w : V) : ∃ π : Equiv.Perm J, ∀ t ∈ P, π (t v) = t w := by
  classical
  let ev : P ↪ J := ⟨fun t => t.val v, section_injective P hm v⟩
  let ew : P ↪ J := ⟨fun t => t.val w, section_injective P hm w⟩
  let E := ev.toEquivRange.symm.trans ew.toEquivRange
  refine ⟨E.extendSubtype, fun t ht => ?_⟩
  let x : P := ⟨t, ht⟩
  have hx : t v ∈ Set.range ev := ⟨x, rfl⟩
  have eq := E.extendSubtype_apply_of_mem (t v) hx
  exact eq.trans (show (E (ev.toEquivRange x)).val = ew x by simp [E])

/-- Matchings in existing GMarket coordinates can be indexed by a common
section. Each section permutation extends the actual team labels, and at
the reference sector it is the identity. -/
theorem matching_index_permutations (P : Finset (V → J)) (hm : GIsMatching P) (v : V) :
    ∃ π : V → Equiv.Perm J, (∀ d, π v d = d) ∧
      ∀ t ∈ P, ∀ w, π w (t v) = t w := by
  classical
  choose ρ hρ using fun w => extend_between_sections P hm v w
  refine ⟨fun w => if w = v then Equiv.refl J else ρ w, by simp, ?_⟩
  intro t ht w
  by_cases eq : w = v
  · subst w
    simp
  · simpa [eq] using hρ w t ht

/-- Exact matching completion on any prescribed set of reference-sector
labels, even when one prescribed sector label is prohibited. -/
theorem extend_matching_to_labels (P : Finset (V → J)) (hm : GIsMatching P)
    (v : V) (Q : Finset J) (hQ : ∀ t ∈ P, t v ∈ Q) :
    ∃ P' : Finset (V → J), GIsMatching P' ∧ P ⊆ P' ∧
      P'.image (fun t => t v) = Q ∧ P'.card = Q.card := by
  classical
  obtain ⟨π, hid, hp⟩ := matching_index_permutations P hm v
  let t : J → (V → J) := fun d w => π w d
  have hi : Function.Injective t := fun x y eq => (π v).injective (congrFun eq v)
  refine ⟨Q.image t, ?_, ?_, ?_, Finset.card_image_of_injective Q hi⟩
  · intro x hx y hy hn w hw
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hy
    exact hn (congrArg t ((π w).injective hw))
  · intro x hx
    exact Finset.mem_image.mpr ⟨x v, hQ x hx, funext (hp x hx)⟩
  · rw [Finset.image_image]
    have eq : (fun x => t x v) = id := funext hid
    change Q.image (fun x => t x v) = Q
    rw [eq, Finset.image_id]

omit [DecidableEq V] in
/-- Reindex the projected last-edge weight of a matching by its occupied
terminal labels. The permutation is the predecessor section in this
indexing, so both endpoint labels and the pair score are preserved. -/
theorem matching_project_assignment (g : J → J → ℝ) (P : Finset (V → J))
    (hm : GIsMatching P) (c d : V) :
    ∃ π : Equiv.Perm J,
      (∀ t ∈ P, π (t d) = t c) ∧
      (P.image (fun t => t d)).card = P.card ∧
      (∑ t ∈ P, g (t c) (t d)) =
        ∑ j ∈ P.image (fun t => t d), g (π j) j := by
  classical
  obtain ⟨π, hp⟩ := extend_between_sections P hm d c
  have hinj : Set.InjOn (fun t : V → J => t d) (↑P : Set (V → J)) := by
    intro t ht u hu htu
    exact congrArg Subtype.val (section_injective P hm d
      (a₁ := ⟨t, ht⟩) (a₂ := ⟨u, hu⟩) htu)
  refine ⟨π, hp, Finset.card_image_of_injOn hinj, ?_⟩
  rw [Finset.sum_image hinj]
  exact Finset.sum_congr rfl (fun t ht => by rw [hp t ht])

/-- Appendices Steps 3--4 in the original team coordinates: the
assignment optimizer is lifted back to a genuine perfect matching without
changing the entrant's projected pair. The canonical prefix chart need
not cover payoff and is not an assumed optimizer. -/
theorem lift_completion_to_matching (g : J → J → ℝ) (residual : (V → J) → ℝ)
    (P : Finset (V → J)) (hm : GIsMatching P) (c d : V) (hcd : c ≠ d)
    (row : Equiv.Perm J) (e : J) (old : V → J) (hold : old ∈ P) (he : old d = e)
    (hp : P.card < Fintype.card J)
    (h : ℝ) (hdom : ∀ a b, b ≠ e → g a b ≤ g b b)
    (hdiag : ∀ b, b ≠ e → h ≤ g b b) (hfree : ∀ b, b ≠ e → h ≤ g e b)
    (hh : 0 ≤ h)
    (pref : J → (V → J)) (hc : ∀ j, row (pref j c) = j)
    (hi : ∀ v, v ≠ d → Function.Injective (fun j => pref j v))
    (loss : J → ℝ) (hloss : (∑ j, loss j) ≤ h)
    (hproj : ∀ t ∈ P, residual t ≤ g (row (t c)) (t d))
    (hscore : ∀ a b, residual (fun v => if v = d then b else pref a v) = g a b - loss a) :
    ∃ Q : Finset (V → J), GIsMatching Q ∧ Q.card = Fintype.card J ∧
      (∃ new ∈ Q, new d = old d ∧ new c = old c) ∧
      (∑ t ∈ P, residual t) ≤ ∑ t ∈ Q, residual t := by
  classical
  obtain ⟨σ₀, hσ₀, hcard, hsum⟩ := matching_project_assignment (fun a b => g (row a) b) P hm c d
  let σ : Equiv.Perm J := σ₀.trans row
  have hσ (t) (ht : t ∈ P) : σ (t d) = row (t c) := congrArg row (hσ₀ t ht)
  let S := P.image (fun t => t d)
  have hmem : e ∈ S := Finset.mem_image.mpr ⟨old, hold, he⟩
  obtain ⟨τ, hτ, hopt⟩ := completion_pays_prefix_loss g e h (∑ j, loss j)
    hdom hdiag hfree hh hloss S σ hmem (by rwa [hcard])
  let team : J → (V → J) := fun b v => if v = d then b else pref (τ b) v
  have hd : ∀ b, team b d = b := fun _ => if_pos rfl
  have hct : ∀ b, row (team b c) = τ b := by intro b; simp [team, hcd, hc]
  have hinj : Function.Injective team := by
    intro a b hab
    simpa only [hd] using congrFun hab d
  refine ⟨Finset.univ.image team, ?_, by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ],
    ?_, ?_⟩
  · intro t ht u hu hne v eq
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hu
    apply hne
    by_cases hv : v = d
    · subst v
      exact congrArg team (by simpa only [hd] using eq)
    · exact congrArg team (τ.injective (hi v hv (by simpa only [team, if_neg hv] using eq)))
  · exact ⟨team e, Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩, by rw [hd, he],
      by apply row.injective; rw [hct, hτ, ← he, hσ old hold]⟩
  · calc
      (∑ t ∈ P, residual t) ≤ (∑ t ∈ P, g (row (t c)) (t d)) := Finset.sum_le_sum hproj
      _ = ∑ b ∈ S, g (σ b) b := hsum
      _ ≤ (∑ b, g (τ b) b) - ∑ j, loss j := hopt
      _ = ∑ t ∈ Finset.univ.image team, residual t := by
        rw [Finset.sum_image (fun _ _ _ _ e => hinj e)]
        simp only [team, hscore, Finset.sum_sub_distrib]
        rw [Equiv.sum_comp τ loss]

/-- The actual GMarket coalition value is attained by a matching saturating
any allowed set of labels of a single sector (all other sectors unrestricted).
Nonnegative worth makes arbitrary completion of the optimizer harmless. -/
theorem exists_saturated_value (M : GMarket V J) (hnn : ∀ t, 0 ≤ M.worth t)
    (d : V) (L : Finset J) :
    let S : Finset (V × J) := Finset.univ.filter (fun x => x.1 = d → x.2 ∈ L)
    ∃ P ∈ gmatchingsIn S, P.card = L.card ∧ P.image (fun t => t d) = L ∧
      (∑ t ∈ P, M.worth t) = M.v S := by
  classical
  dsimp only
  let S : Finset (V × J) := Finset.univ.filter (fun x => x.1 = d → x.2 ∈ L)
  change ∃ P ∈ gmatchingsIn S, P.card = L.card ∧ P.image (fun t => t d) = L ∧
    (∑ t ∈ P, M.worth t) = M.v S
  let f : Finset (V → J) → ℝ := fun P => ∑ t ∈ P, M.worth t
  obtain ⟨P, hP, hval⟩ := Finset.exists_mem_eq_sup' (s := gmatchingsIn S) ⟨∅, gempty_mem S⟩ f
  have hs : GIsMatching P ∧ ∀ t ∈ P, gmembers t ⊆ S :=
    (Finset.mem_filter.mp hP).2
  have hLab : ∀ t ∈ P, t d ∈ L := by
    intro t ht
    have hx : (d, t d) ∈ gmembers t := Finset.mem_image.mpr ⟨d, Finset.mem_univ _, rfl⟩
    exact (Finset.mem_filter.mp (hs.2 t ht hx)).2 rfl
  obtain ⟨R, hR, hPR, hRL, hcard⟩ := extend_matching_to_labels P hs.1 d L hLab
  have hr : R ∈ gmatchingsIn S := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hR, ?_⟩
    intro t ht x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, fun eq => ?_⟩
    change i = d at eq
    subst i
    have hi : t d ∈ R.image (fun t => t d) := Finset.mem_image.mpr ⟨t, ht, rfl⟩
    rwa [hRL] at hi
  refine ⟨R, hr, hcard, hRL, le_antisymm ?_ ?_⟩
  · exact Finset.le_sup' f hr
  · change (gmatchingsIn S).sup' _ f ≤ f R
    rw [hval]
    exact Finset.sum_le_sum_of_subset_of_nonneg hPR (fun t _ _ => hnn t)

end TriMarket.Gaps.PathEntry
#print axioms TriMarket.Gaps.PathEntry.exists_saturated_value

#print axioms TriMarket.Gaps.PathEntry.extend_matching_to_labels
#print axioms TriMarket.Gaps.PathEntry.lift_completion_to_matching

