import Mathlib.Tactic

namespace CyclicBuckets

variable {d : ℕ} {Agent : Type*} [Fintype Agent] [DecidableEq Agent]

/-- There are d+1 sides; slot 0 is the side with ordered buckets, and
slot d is the closing side whose preference respects that bucket order.
Rank zero is most preferred. -/
structure Market (d : ℕ) (Agent : Type*) where
  rank : Fin (d+1) → Agent → Agent → ℕ
  partner : Fin (d+1) → Agent → Agent
  time : Fin (d+1) → Agent → ℕ
  bucket : Agent → ℕ

def First (d : ℕ) : Fin (d+1) := ⟨0,Nat.zero_lt_succ _⟩

def Blocking (M : Market d Agent) (v : Fin (d+1) → Agent) : Prop :=
  (∀ i : Fin d, M.rank i.castSucc (v i.castSucc) (v i.succ) <
    M.rank i.castSucc (v i.castSucc) (M.partner i.castSucc (v i.castSucc))) ∧
  M.rank (Fin.last d) (v (Fin.last d)) (v (First d)) <
    M.rank (Fin.last d) (v (Fin.last d)) (M.partner (Fin.last d) (v (Fin.last d)))

def WeaklyStable (M : Market d Agent) : Prop := ∀ v, ¬ Blocking M v

def bucketSet (M : Market d Agent) (b : ℕ) : Finset Agent :=
  Finset.univ.filter (fun a => M.bucket a = b)

def peeledAt (M : Market d Agent) (b t : ℕ) : Finset Agent :=
  (bucketSet M b).filter (fun a => M.time (First d) a = t)

def peeledAfterThrough (M : Market d Agent) (b lo hi : ℕ) : Finset Agent :=
  (bucketSet M b).filter (fun a => lo < M.time (First d) a ∧ M.time (First d) a ≤ hi)

/-- A property bundle about the ranks and timestamped outputs of a peel.
It does not assert existence of such a peel, construct its cycles, or
require arbitrary ranks outside the closing side to follow any master list. -/
structure Certificate (M : Market d Agent) : Prop where
  nonclosing_top : ∀ (i : Fin d) (a b : Agent), M.time i.castSucc a ≤ M.time i.succ b →
    M.rank i.castSucc a (M.partner i.castSucc a) ≤ M.rank i.castSucc a b
  closing_partner_time : ∀ a, M.time (First d) (M.partner (Fin.last d) a) = M.time (Fin.last d) a
  closing_bucket_priority : ∀ a b c, M.bucket b < M.bucket c →
    M.rank (Fin.last d) a b < M.rank (Fin.last d) a c
  peel_bucket_order : ∀ a b, M.time (First d) a ≤ M.time (First d) b → M.bucket a ≤ M.bucket b
  occupied_steps : ∀ t a, t ≤ M.time (First d) a → ∃ b, M.time (First d) b = t
  closing_top_or_two : ∀ a,
    (∀ b, M.time (Fin.last d) a ≤ M.time (First d) b →
      M.rank (Fin.last d) a (M.partner (Fin.last d) a) ≤ M.rank (Fin.last d) a b) ∨
    2 ≤ (peeledAt M (M.bucket (M.partner (Fin.last d) a)) (M.time (Fin.last d) a)).card
  width : ∀ b, (bucketSet M b).card ≤ d+1

theorem chain_time_gap {d : ℕ} (t : Fin (d+1) → ℕ) (h : ∀ i : Fin d, t i.succ < t i.castSucc) :
    t (Fin.last d)+d ≤ t (First d) := by
  have step : ∀ i (hi : i ≤ d), t ⟨i,Nat.lt_succ_of_le hi⟩+i ≤ t (First d) := by
    intro i
    induction i with
    | zero => intro _; simp [First]
    | succ i ih =>
      intro hi
      have hless : i < d := by omega
      have hT := h ⟨i,hless⟩
      have hh := ih (by omega : i ≤ d)
      change t ⟨i+1,Nat.lt_succ_of_le hi⟩ < t ⟨i,Nat.lt_succ_of_le (by omega)⟩ at hT
      omega
  exact step d le_rfl

omit [DecidableEq Agent] in
theorem bucket_later_count (M : Market d Agent) (C : Certificate M) {a b : Agent}
    (_hTime : M.time (First d) a ≤ M.time (First d) b) (hBucket : M.bucket a = M.bucket b) :
    M.time (First d) b-M.time (First d) a ≤
      (peeledAfterThrough M (M.bucket a) (M.time (First d) a) (M.time (First d) b)).card := by
  classical
  let lo := M.time (First d) a
  let hi := M.time (First d) b
  have hSurj : Set.SurjOn (M.time (First d))
      (↑(peeledAfterThrough M (M.bucket a) lo hi) : Set Agent) ↑(Finset.Ioc lo hi) := by
    intro t ht
    obtain ⟨hLt,hLe⟩ := Finset.mem_Ioc.mp ht
    obtain ⟨x,hx⟩ := C.occupied_steps t b hLe
    have ha : M.time (First d) a ≤ M.time (First d) x := by rw [hx]; exact hLt.le
    have hb : M.time (First d) x ≤ M.time (First d) b := by rwa [hx]
    have he : M.bucket x = M.bucket a :=
      le_antisymm ((C.peel_bucket_order x b hb).trans_eq hBucket.symm) (C.peel_bucket_order a x ha)
    exact ⟨x,Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩,by simpa [hx] using And.intro hLt hLe⟩,hx⟩
  have hCard := Finset.card_le_card_of_surjOn (M.time (First d)) hSurj
  simpa only [Nat.card_Ioc,lo,hi] using hCard

theorem bucket_two_plus_later (M : Market d Agent) (C : Certificate M) (b lo hi : ℕ)
    (htwo : 2 ≤ (peeledAt M b lo).card) :
    (peeledAfterThrough M b lo hi).card + 2 ≤ d+1 := by
  classical
  let A := peeledAt M b lo
  let B := peeledAfterThrough M b lo hi
  have hd : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    have hAt := (Finset.mem_filter.mp ha).2
    have hAfter := (Finset.mem_filter.mp hb).2.1
    exact (ne_of_gt hAfter) hAt
  have hs : A ∪ B ⊆ bucketSet M b := by
    intro a ha
    rcases Finset.mem_union.mp ha with h|h
    · exact (Finset.mem_filter.mp h).1
    · exact (Finset.mem_filter.mp h).1
  have hCard := (Finset.card_le_card hs).trans (C.width b)
  rw [Finset.card_union_of_disjoint hd] at hCard
  change 2 ≤ A.card at htwo
  change B.card+2 ≤ d+1
  omega

/-- Elimination-time stability over actual rankings and indexed side data.
A certificate is supplied; construction of such a certificate is not claimed. -/
theorem certificate_weakly_stable (M : Market d Agent) (C : Certificate M) (hd : 1 ≤ d) :
    WeaklyStable M := by
  intro v hv
  have hDec (i : Fin d) : M.time i.succ (v i.succ) < M.time i.castSucc (v i.castSucc) := by
    by_contra! h
    exact (not_lt_of_ge (C.nonclosing_top i _ _ h)) (hv.1 i)
  have hGap := chain_time_gap (fun i => M.time i (v i)) hDec
  let a := v (Fin.last d)
  let b := v (First d)
  let aB := M.partner (Fin.last d) a
  have hA := C.closing_partner_time a
  have ht : M.time (First d) aB + d ≤ M.time (First d) b := by
    rw [hA]
    exact hGap
  have htb : M.time (First d) aB ≤ M.time (First d) b := by omega
  have hb1 := C.peel_bucket_order aB b htb
  have hb2 : M.bucket aB = M.bucket b := by
    by_contra! h
    have hlt := lt_of_le_of_ne hb1 h
    exact (not_lt_of_ge (C.closing_bucket_priority a aB b hlt).le) hv.2
  rcases C.closing_top_or_two a with htop|htwo
  · have ht' : M.time (Fin.last d) a ≤ M.time (First d) b := hA ▸ htb
    exact (not_lt_of_ge (htop b ht')) hv.2
  · have hCard := bucket_later_count M C htb hb2
    have h2 : 2 ≤ (peeledAt M (M.bucket aB) (M.time (First d) aB)).card := by
      rw [hA]
      exact htwo
    have hLimit := bucket_two_plus_later M C (M.bucket aB) (M.time (First d) aB) (M.time (First d) b) h2
    omega

end CyclicBuckets

#print axioms CyclicBuckets.chain_time_gap
#print axioms CyclicBuckets.bucket_later_count
#print axioms CyclicBuckets.bucket_two_plus_later
#print axioms CyclicBuckets.certificate_weakly_stable
