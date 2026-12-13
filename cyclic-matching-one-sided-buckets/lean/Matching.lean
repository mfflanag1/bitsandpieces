import Plan

open Function
namespace CyclicBuckets
noncomputable section
variable {d : ℕ} {Agent : Type*} [Fintype Agent] [DecidableEq Agent]

theorem PeelPlan.exists_tuple {rank : Fin (d+1) → Agent → Agent → ℕ}
    {act : Fin (d+1) → Finset Agent} (P : PeelPlan rank act)
    (s : Fin (d+1)) (a : Agent) (ha : a ∈ act s) :
    ∃ v : Fin (d+1) → Agent, v s = a ∧ (∀ j, v j ∈ act j) ∧
      (∀ j, P.partner j (v j) = v (nextSide j)) := by
  induction P with
  | done empty => simp [empty] at ha
  | peel stage rest ih =>
    by_cases hr : a ∈ stage.removed s
    · let b := stage.blockAt hr
      refine ⟨stage.person b,stage.blockAt_person hr,stage.in_active b,?_⟩
      intro j
      have hj := stage.person_mem_removed b j
      have he := stage.injective_side j (stage.blockAt_person hj)
      simp only [partner,dif_pos hj,he]
    · obtain ⟨v,hv,hAct,hArc⟩ := ih (Finset.mem_sdiff.mpr ⟨ha,hr⟩)
      refine ⟨v,hv,fun j => (Finset.mem_sdiff.mp (hAct j)).1,?_⟩
      intro j
      have hj := (Finset.mem_sdiff.mp (hAct j)).2
      simpa only [partner,dif_neg hj] using hArc j

def PeelPlan.toMarket (rank : Fin (d+1) → Agent → Agent → ℕ) (bucket : Agent → ℕ)
    (P : PeelPlan rank (fun _ => Finset.univ)) : Market d Agent :=
  ⟨rank, P.partner, P.time, bucket⟩

theorem PeelPlan.toMarket_certificate (rank : Fin (d+1) → Agent → Agent → ℕ) (bucket : Agent → ℕ)
    (P : PeelPlan rank (fun _ => Finset.univ))
    (priority : ∀ a b c, bucket b < bucket c → rank (Fin.last d) a b < rank (Fin.last d) a c)
    (width : ∀ b, (Finset.univ.filter (fun a => bucket a = b)).card ≤ d+1) :
    Certificate (P.toMarket rank bucket) := by
  constructor
  · exact fun i a b => P.nonclosing_top i a b (Finset.mem_univ _) (Finset.mem_univ _)
  · intro a
    simpa only [toMarket,nextSide_last] using (P.partner_same_time (Fin.last d) a (Finset.mem_univ _)).2
  · exact priority
  · exact fun a b => P.bucket_order bucket priority a b (Finset.mem_univ _) (Finset.mem_univ _)
  · intro t a ht
    obtain ⟨b,_,hb⟩ := P.occupied_steps (First d) t a (Finset.mem_univ _) ht
    exact ⟨b,hb⟩
  · intro a
    simpa only [toMarket,peeledAt,bucketSet,atBucket,Finset.filter_filter,and_comm,Finset.mem_univ,true_implies]
      using P.closing_top_or_two bucket priority a (Finset.mem_univ _)
  · exact width

/-- The all-stage contiguous peel supplies a stable cyclic matching. The witness
records an assigned directed tuple containing every agent on every side. -/
theorem exists_weakly_stable_cyclic_matching (hd : 1 ≤ d)
    (rank : Fin (d+1) → Agent → Agent → ℕ) (bucket : Agent → ℕ)
    (priority : ∀ a b c, bucket b < bucket c → rank (Fin.last d) a b < rank (Fin.last d) a c)
    (width : ∀ b, (Finset.univ.filter (fun a => bucket a = b)).card ≤ d+1) :
    ∃ P : PeelPlan rank (fun _ => Finset.univ),
      WeaklyStable (P.toMarket rank bucket) ∧
      ∀ s a, ∃ v : Fin (d+1) → Agent, v s = a ∧
        ∀ j, P.partner j (v j) = v (nextSide j) := by
  obtain ⟨P⟩ := exists_peel_plan rank (fun _ => Finset.univ) (fun _ => rfl)
  refine ⟨P,certificate_weakly_stable (P.toMarket rank bucket) (P.toMarket_certificate rank bucket priority width) hd,?_⟩
  intro s a
  obtain ⟨v,hv,_,hV⟩ := P.exists_tuple s a (Finset.mem_univ _)
  exact ⟨v,hv,hV⟩

end
end CyclicBuckets

#print axioms CyclicBuckets.PeelPlan.closing_top_or_two
#print axioms CyclicBuckets.PeelPlan.exists_tuple
#print axioms CyclicBuckets.PeelPlan.toMarket_certificate
#print axioms CyclicBuckets.exists_weakly_stable_cyclic_matching
