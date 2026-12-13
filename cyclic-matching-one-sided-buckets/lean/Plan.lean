import Stage

open Function
namespace CyclicBuckets
noncomputable section

variable {d : ℕ} {Agent : Type*} [Fintype Agent] [DecidableEq Agent]

def Stage.remainder {rank : Fin (d+1) → Agent → Agent → ℕ} {act : Fin (d+1) → Finset Agent}
    (stage : Stage rank act) (s : Fin (d+1)) : Finset Agent := act s \ stage.removed s

/-- Finite sequence of stages removing the entire residual market. -/
inductive PeelPlan (rank : Fin (d+1) → Agent → Agent → ℕ) : (Fin (d+1) → Finset Agent) → Type _
  | done {act} (empty : ∀ s, act s = ∅) : PeelPlan rank act
  | peel {act} (head : Stage rank act) (rest : PeelPlan rank head.remainder) : PeelPlan rank act

theorem exists_peel_plan (rank : Fin (d+1) → Agent → Agent → ℕ) (act : Fin (d+1) → Finset Agent)
    (heq : ∀ s, (act s).card = (act (First d)).card) : Nonempty (PeelPlan rank act) := by
  suffices he : ∀ n (A : Fin (d+1) → Finset Agent), (A (First d)).card = n →
      (∀ s, (A s).card = n) → Nonempty (PeelPlan rank A) from he _ _ rfl heq
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A hCard hall
    by_cases hn : n=0
    · exact ⟨.done fun s => Finset.card_eq_zero.mp ((hall s).trans hn)⟩
    · have ha : ∀ s, (A s).Nonempty := fun s => Finset.card_pos.mp ((hall s).symm ▸ Nat.pos_of_ne_zero hn)
      obtain ⟨stage⟩ := exists_residual_stage rank A ha
      have hEq (s) : (stage.remainder s).card = n-stage.blocks :=
        (stage.residual_card s).trans (congrArg (fun t => t-stage.blocks) (hall s))
      obtain ⟨tail⟩ := ih (n-stage.blocks) (Nat.sub_lt (Nat.pos_of_ne_zero hn) stage.nonempty)
        stage.remainder (hEq _) hEq
      exact ⟨.peel stage tail⟩

def Stage.blockAt {rank : Fin (d+1) → Agent → Agent → ℕ} {act : Fin (d+1) → Finset Agent}
    (stage : Stage rank act) {s : Fin (d+1)} {a : Agent} (ha : a ∈ stage.removed s) :
    Fin stage.blocks := (Finset.mem_image.mp ha).choose

theorem Stage.blockAt_person {rank : Fin (d+1) → Agent → Agent → ℕ} {act : Fin (d+1) → Finset Agent}
    (stage : Stage rank act) {s : Fin (d+1)} {a : Agent} (ha : a ∈ stage.removed s) :
    stage.person (stage.blockAt ha) s = a := (Finset.mem_image.mp ha).choose_spec.2

omit [Fintype Agent] in
theorem Stage.person_mem_removed {rank : Fin (d+1) → Agent → Agent → ℕ} {act : Fin (d+1) → Finset Agent}
    (stage : Stage rank act) (b : Fin stage.blocks) (s : Fin (d+1)) :
    stage.person b s ∈ stage.removed s := Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩

def PeelPlan.time {rank : Fin (d+1) → Agent → Agent → ℕ} :
    {act : Fin (d+1) → Finset Agent} → PeelPlan rank act → Fin (d+1) → Agent → ℕ
  | _, .done _, _, _ => 0
  | _, .peel stage tail, s, a => if a ∈ stage.removed s then 0 else tail.time s a+1

def PeelPlan.partner {rank : Fin (d+1) → Agent → Agent → ℕ} :
    {act : Fin (d+1) → Finset Agent} → PeelPlan rank act → Fin (d+1) → Agent → Agent
  | _, .done _, _, a => a
  | _, .peel stage tail, s, a =>
    if ha : a ∈ stage.removed s then stage.person (stage.blockAt ha) (nextSide s) else tail.partner s a

theorem nextSide_castSucc (s : Fin d) : nextSide s.castSucc = s.succ :=
  Fin.ext (Nat.mod_eq_of_lt s.succ.isLt)

theorem nextSide_last (d : ℕ) : nextSide (Fin.last d) = First d := by
  apply Fin.ext
  simp [First,nextSide]

theorem PeelPlan.partner_same_time {rank : Fin (d+1) → Agent → Agent → ℕ}
    {act : Fin (d+1) → Finset Agent} (P : PeelPlan rank act) (s : Fin (d+1)) (a : Agent)
    (ha : a ∈ act s) : P.partner s a ∈ act (nextSide s) ∧
      P.time (nextSide s) (P.partner s a) = P.time s a := by
  induction P with
  | done empty => simp [empty] at ha
  | peel stage tail ih =>
    by_cases hr : a ∈ stage.removed s
    · have hMem := stage.person_mem_removed (stage.blockAt hr) (nextSide s)
      simp only [partner,dif_pos hr,time,if_pos hr,if_pos hMem]
      exact ⟨stage.in_active _ _,True.intro⟩
    · obtain ⟨hMem,hTime⟩ := ih (Finset.mem_sdiff.mpr ⟨ha,hr⟩)
      obtain ⟨hA,hR⟩ := Finset.mem_sdiff.mp hMem
      simp only [partner,dif_neg hr,time,if_neg hr,if_neg hR,hTime]
      exact ⟨hA,True.intro⟩

theorem PeelPlan.occupied_steps {rank : Fin (d+1) → Agent → Agent → ℕ}
    {act : Fin (d+1) → Finset Agent} (P : PeelPlan rank act) (s : Fin (d+1))
    (t : ℕ) (a : Agent) (ha : a ∈ act s) (ht : t ≤ P.time s a) :
    ∃ b ∈ act s, P.time s b = t := by
  induction P generalizing t with
  | done empty => simp [empty] at ha
  | peel stage tail ih =>
    cases t with
    | zero =>
      let b : Fin stage.blocks := ⟨0,stage.nonempty⟩
      refine ⟨stage.person b s,stage.in_active _ _,?_⟩
      exact if_pos (stage.person_mem_removed b s)
    | succ t =>
      have hna : a ∉ stage.removed s := by
        intro hh
        simp [time,hh] at ht
      have hTail : t ≤ tail.time s a := by simpa [time,hna] using ht
      obtain ⟨b,hb,hbT⟩ := ih t (Finset.mem_sdiff.mpr ⟨ha,hna⟩) hTail
      obtain ⟨hbA,hbR⟩ := Finset.mem_sdiff.mp hb
      exact ⟨b,hbA,by simp [time,hbR,hbT]⟩

theorem PeelPlan.bucket_order {rank : Fin (d+1) → Agent → Agent → ℕ}
    {act : Fin (d+1) → Finset Agent} (P : PeelPlan rank act) (bucket : Agent → ℕ)
    (hPriority : ∀ a b c, bucket b < bucket c → rank (Fin.last d) a b < rank (Fin.last d) a c)
    (a b : Agent) (ha : a ∈ act (First d)) (hb : b ∈ act (First d))
    (ht : P.time (First d) a ≤ P.time (First d) b) : bucket a ≤ bucket b := by
  induction P with
  | done empty => simp [empty] at ha
  | peel stage tail ih =>
    by_cases hr : a ∈ stage.removed (First d)
    · have h := stage.earliest_bucket bucket hPriority (stage.blockAt hr) b hb
      rw [stage.blockAt_person hr] at h
      exact h
    · have hbR : b ∉ stage.removed (First d) := by
        intro hh
        simp [time,hr,hh] at ht
      exact ih (Finset.mem_sdiff.mpr ⟨ha,hr⟩) (Finset.mem_sdiff.mpr ⟨hb,hbR⟩)
        (by simpa [time,hr,hbR] using ht)

theorem PeelPlan.nonclosing_top {rank : Fin (d+1) → Agent → Agent → ℕ}
    {act : Fin (d+1) → Finset Agent} (P : PeelPlan rank act) (s : Fin d)
    (a b : Agent) (ha : a ∈ act s.castSucc) (hb : b ∈ act s.succ)
    (ht : P.time s.castSucc a ≤ P.time s.succ b) :
    rank s.castSucc a (P.partner s.castSucc a) ≤ rank s.castSucc a b := by
  induction P with
  | done empty => simp [empty] at ha
  | peel stage tail ih =>
    by_cases hr : a ∈ stage.removed s.castSucc
    · have h := stage.top_nonclosing (stage.blockAt hr) s b hb
      rw [stage.blockAt_person hr] at h
      simpa only [partner,dif_pos hr,nextSide_castSucc] using h
    · have hbR : b ∉ stage.removed s.succ := by
        intro hh
        simp [time,hr,hh] at ht
      simpa only [partner,dif_neg hr] using
        ih (Finset.mem_sdiff.mpr ⟨ha,hr⟩) (Finset.mem_sdiff.mpr ⟨hb,hbR⟩)
          (by simpa [time,hr,hbR] using ht)

def PeelPlan.atBucket {rank : Fin (d+1) → Agent → Agent → ℕ}
    {act : Fin (d+1) → Finset Agent} (P : PeelPlan rank act) (bucket : Agent → ℕ) (b t : ℕ) :=
  (act (First d)).filter (fun x => bucket x = b ∧ P.time (First d) x = t)

theorem PeelPlan.closing_top_or_two {rank : Fin (d+1) → Agent → Agent → ℕ}
    {act : Fin (d+1) → Finset Agent} (P : PeelPlan rank act) (bucket : Agent → ℕ)
    (hPriority : ∀ a b c, bucket b < bucket c → rank (Fin.last d) a b < rank (Fin.last d) a c)
    (a : Agent) (ha : a ∈ act (Fin.last d)) :
    (∀ b ∈ act (First d), P.time (Fin.last d) a ≤ P.time (First d) b →
      rank (Fin.last d) a (P.partner (Fin.last d) a) ≤ rank (Fin.last d) a b) ∨
    2 ≤ (P.atBucket bucket (bucket (P.partner (Fin.last d) a)) (P.time (Fin.last d) a)).card := by
  induction P with
  | done empty => simp [empty] at ha
  | peel stage tail ih =>
    by_cases hr : a ∈ stage.removed (Fin.last d)
    · let block := stage.blockAt hr
      have hbA : stage.person block (First d) ∈ _ := stage.in_active block (First d)
      by_cases hone : stage.blocks = 1
      · left
        intro b hb _
        have h := stage.top_closing_if_one hone block b hb
        rw [stage.blockAt_person hr] at h
        simpa only [partner,dif_pos hr,nextSide_last] using h
      · right
        have hsubset : stage.removed (First d) ⊆
            (PeelPlan.peel stage tail).atBucket bucket
              (bucket ((PeelPlan.peel stage tail).partner (Fin.last d) a))
              ((PeelPlan.peel stage tail).time (Fin.last d) a) := by
          intro b hb
          have hA := stage.removed_subset _ hb
          have h1 := stage.earliest_bucket bucket hPriority block b hA
          have h2 := stage.earliest_bucket bucket hPriority (stage.blockAt hb) _ hbA
          rw [stage.blockAt_person hb] at h2
          exact Finset.mem_filter.mpr ⟨hA,by
            simpa only [partner,dif_pos hr,nextSide_last,time,if_pos hr,if_pos hb] using
              And.intro (le_antisymm h2 h1) (show (0:ℕ)=0 from rfl)⟩
        have hCard := Finset.card_le_card hsubset
        rw [stage.removed_card] at hCard
        have hp := stage.nonempty
        omega
    · obtain h|h := ih (Finset.mem_sdiff.mpr ⟨ha,hr⟩)
      · left
        intro b hb ht
        have hbR : b ∉ stage.removed (First d) := by
          intro hh
          simp [time,hr,hh] at ht
        simpa only [partner,dif_neg hr] using h b (Finset.mem_sdiff.mpr ⟨hb,hbR⟩)
          (by simpa [time,hr,hbR] using ht)
      · right
        refine h.trans (Finset.card_le_card ?_)
        intro b hb
        obtain ⟨hb,he,hT⟩ := Finset.mem_filter.mp hb
        obtain ⟨hbA,hbR⟩ := Finset.mem_sdiff.mp hb
        exact Finset.mem_filter.mpr ⟨hbA,by simpa only [partner,dif_neg hr,time,if_neg hr,if_neg hbR,hT] using
           (And.intro he True.intro)⟩
end
end CyclicBuckets

#print axioms CyclicBuckets.exists_peel_plan
#print axioms CyclicBuckets.PeelPlan.partner_same_time
#print axioms CyclicBuckets.PeelPlan.occupied_steps
#print axioms CyclicBuckets.PeelPlan.bucket_order
#print axioms CyclicBuckets.PeelPlan.nonclosing_top
