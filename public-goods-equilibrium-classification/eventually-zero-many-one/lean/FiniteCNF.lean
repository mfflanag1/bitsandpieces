import FiniteGraph

namespace FiniteZeroGoods
open CofiniteGoods
open scoped Classical BigOperators
variable {V C : Type*} [Fintype V] [Fintype C]

theorem s_count (Pos Neg : C → V → Prop) (b Q : ℕ) (x : FiniteCoreV V C L P → Bool) (c : C) :
    weightedCount (finiteCore Pos Neg L P) (coreWeight b Q) x (clause c sRole) =
      railReadCount Pos Neg b Q x c + (bonus (x (clause c tRole)) b +
        phaseCount (fun j => x (clause c (fixedRole j)))) := by
  rw [clause_count,clause_role_sum]
  simp [sRole,clause]

theorem t_count (Pos Neg : C → V → Prop) (b Q : ℕ) (x : FiniteCoreV V C L P → Bool) (c : C) :
    weightedCount (finiteCore Pos Neg L P) (coreWeight b Q) x (clause c tRole) =
      bonus (x (clause c sRole)) b + phaseCount (fun j => x (clause c (leafRole j))) := by
  rw [clause_count,clause_role_sum]
  simp [tRole,sRole,clause]

theorem local_leaf_count (Pos Neg : C → V → Prop) (b Q : ℕ) (x : FiniteCoreV V C L P → Bool) (c : C)
    (j : Fin L) :
    weightedCount (finiteCore Pos Neg L P) (coreWeight b Q) x (clause c (leafRole j)) =
      bonus (x (clause c tRole)) b := by
  rw [clause_count,clause_role_sum]
  simp [leafRole,sRole,clause]

theorem local_fixed_count (Pos Neg : C → V → Prop) (b Q : ℕ) (x : FiniteCoreV V C L P → Bool) (c : C)
    (j : Fin P) :
    weightedCount (finiteCore Pos Neg L P) (coreWeight b Q) x (clause c (fixedRole j)) =
      bonus (x (clause c sRole)) b := by
  rw [clause_count,clause_role_sum]
  simp [fixedRole,sRole,clause]

theorem clauses_forced (Pos Neg : C → V → Prop) (T : ℕ → Bool) (b Q L P : ℕ)
    (h0 : T 0=true) (h : NeutralSamples T b L)
    (x : FiniteCoreV V C L P → Bool) (hx : WeightedEq (finiteCore Pos Neg L P) (coreWeight b Q) T x)
    (c : C) :
    x (clause c sRole)=false ∧ x (clause c tRole)=true ∧
      (∀ j, x (clause c (leafRole j))=false) ∧ (∀ j, x (clause c (fixedRole j))=true) := by
  have hb := neutralAnti_from_samples T b L h h0
  have hL : T L = true := h.left.trans h0
  have hR : T (b+L)=true := by rw [Nat.add_comm,h.right,h0]
  have leaf (j : Fin L) : x (clause c (leafRole j)) = T (bonus (x (clause c tRole)) b) := by
    have he := hx (clause c (leafRole j))
    rwa [local_leaf_count] at he
  have ht : x (clause c tRole)=true := by
    by_contra hn
    have hf : x (clause c tRole)=false := Bool.eq_false_iff.mpr hn
    have hLeaf (j : Fin L) : x (clause c (leafRole j))=true := by
      rw [leaf,hf]
      exact h0
    have hPhase : phaseCount (fun j : Fin L => x (clause c (leafRole j)))=L := by
      simp [phaseCount,hLeaf,bit]
    have he := hx (clause c tRole)
    rw [t_count,hPhase,hf] at he
    cases hs : x (clause c sRole) <;> simp [hs,bonus,hL,hR] at he
  have hl (j : Fin L) : x (clause c (leafRole j))=false := by
    rw [leaf,ht]
    exact hb
  have hPhase : phaseCount (fun j : Fin L => x (clause c (leafRole j)))=0 := by
    simp [phaseCount,hl,bit]
  have hs : x (clause c sRole)=false := by
    cases he : x (clause c sRole)
    · rfl
    · have ha := hx (clause c tRole)
      rw [t_count,hPhase,ht,he] at ha
      simp [bonus,hb] at ha
  have hFixed (j : Fin P) : x (clause c (fixedRole j))=true := by
    have he := hx (clause c (fixedRole j))
    rw [local_fixed_count,hs] at he
    exact he.trans h0
  exact ⟨hs,ht,hl,hFixed⟩

theorem no_feedback (Pos Neg : C → V → Prop) (b : ℕ) (x : FiniteCoreV V C L P → Bool)
    (hOff : ∀ c, x (clause c sRole)=false) (q : V × Bool) : feedbackCount Pos Neg b x q = 0 := by
  simp [feedbackCount,hOff]

theorem profile_rails_when_centers_off (Pos Neg : C → V → Prop) (T : ℕ → Bool) (b Q L P r : ℕ)
    (h : EventuallyZeroTop T r) (hB : T b=false) (hQ : r<Q)
    (x : FiniteCoreV V C L P → Bool)
    (hx : WeightedEq (finiteCore Pos Neg L P) (coreWeight b Q) T x)
    (hs : ∀ c, x (clause c sRole)=false) (v : V) : x (rail v true) = !x (rail v false) := by
  have hx0 := hx (rail v false)
  have hx1 := hx (rail v true)
  rw [rail_count,no_feedback Pos Neg b x hs] at hx0 hx1
  have he : RailEq T b Q (x (rail v false)) (x (rail v true)) := by
    exact ⟨by simpa [railWeight] using hx0,by simpa [railWeight] using hx1⟩
  exact (complementary_rails T b Q r h hB hQ _ _).mp he

theorem profile_rails (Pos Neg : C → V → Prop) (T : ℕ → Bool) (b Q L P r : ℕ)
    (h : EventuallyZeroTop T r) (hS : NeutralSamples T b L) (hQ : r<Q)
    (x : FiniteCoreV V C L P → Bool)
    (hx : WeightedEq (finiteCore Pos Neg L P) (coreWeight b Q) T x)
    (v : V) : x (rail v true) = !x (rail v false) := by
  have hs (c : C) := (clauses_forced Pos Neg T b Q L P h.leading_one hS x hx c).1
  have hx0 := hx (rail v false)
  have hx1 := hx (rail v true)
  rw [rail_count,no_feedback Pos Neg b x hs] at hx0 hx1
  have he : RailEq T b Q (x (rail v false)) (x (rail v true)) := by
    exact ⟨by simpa [railWeight] using hx0,by simpa [railWeight] using hx1⟩
  exact (complementary_rails T b Q r h (neutralAnti_from_samples T b L hS h.leading_one) hQ _ _).mp he

theorem positive_read_iff (Pos Neg : C → V → Prop) (b Q : ℕ) (hb : 0<b) (hQ : 0<Q)
    (x : FiniteCoreV V C L P → Bool) (c : C) :
    0 < railReadCount Pos Neg b Q x c ↔ ∃ q : V × Bool, literal Pos Neg q c ∧ x (.inl q)=true := by
  classical
  constructor
  · intro hp
    by_contra hn
    have hTerm (q : V × Bool) : ¬ (literal Pos Neg q c ∧ x (.inl q)=true) := fun he => hn ⟨q,he⟩
    simp [railReadCount,hTerm] at hp
  · rintro ⟨q,hq⟩
    have hw : 0 < railWeight b Q q.2 := by cases q.2 <;> assumption
    have he : railWeight b Q q.2 ≤ railReadCount Pos Neg b Q x c := by
      unfold railReadCount
      have ht := Finset.single_le_sum
        (f := fun w : V × Bool => if literal Pos Neg w c ∧ x (.inl w)=true then railWeight b Q w.2 else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)
      simpa only [if_pos hq] using ht
    exact hw.trans_le he

def SatisfiesCNF (Pos Neg : C → V → Prop) (y : V → Bool) : Prop :=
  ∀ c, ∃ q : V × Bool, literal Pos Neg q c ∧ (if q.2 then !y q.1 else y q.1)=true

noncomputable def encode (y : V → Bool) : FiniteCoreV V C L P → Bool
  | .inl (v,t) => if t then !y v else y v
  | .inr (_,r) =>
    match r with
    | .inl i => i=1
    | .inr (.inl _) => false
    | .inr (.inr _) => true

def ForcedClause (x : FiniteCoreV V C L P → Bool) (c : C) : Prop :=
  x (clause c sRole)=false ∧ x (clause c tRole)=true ∧
  (∀ j, x (clause c (leafRole j))=false) ∧ (∀ j, x (clause c (fixedRole j))=true)

theorem weighted_forced_cnf_iff (Pos Neg : C → V → Prop) (T : ℕ → Bool) (b Q L r : ℕ)
    (hb0 : 0<b) (hbr : b≤r) (hQ : r<Q) (h : EventuallyZeroTop T r) (hB : T b=false) :
    (∃ x, WeightedEq (finiteCore Pos Neg L (r-b)) (coreWeight b Q) T x ∧ ∀ c, ForcedClause x c) ↔
      ∃ y, SatisfiesCNF Pos Neg y := by
  have hQ0 : 0<Q := by omega
  constructor
  · rintro ⟨x,hx,hF⟩
    let y := fun v : V => x (rail v false)
    refine ⟨y,fun c => ?_⟩
    obtain ⟨hs,ht,_,hf⟩ := hF c
    have hPhase : phaseCount (fun j : Fin (r-b) => x (clause c (fixedRole j)))=r-b := by
      simp [phaseCount,hf,bit]
    have he := hx (clause c sRole)
    rw [s_count,hs,ht,hPhase] at he
    change false = T (railReadCount Pos Neg b Q x c+(b+(r-b))) at he
    rw [Nat.add_comm (railReadCount _ _ _ _ _ _)] at he
    have hp := (realize_or T r b _ hbr h).mp he.symm
    obtain ⟨⟨v,t⟩,hh,hBit⟩ := (positive_read_iff Pos Neg b Q hb0 hQ0 x c).mp hp
    refine ⟨(v,t),hh,?_⟩
    cases t
    · exact hBit
    · have hRel := profile_rails_when_centers_off Pos Neg T b Q L (r-b) r h hB hQ x hx (fun c => (hF c).1) v
      exact hRel ▸ hBit
  · rintro ⟨y,hy⟩
    let x : FiniteCoreV V C L (r-b) → Bool := encode y
    have hS0 (c : C) : x (clause c sRole)=false := rfl
    have hT1 (c : C) : x (clause c tRole)=true := rfl
    have hL0 (c : C) (j : Fin L) : x (clause c (leafRole j))=false := rfl
    have hF1 (c : C) (j : Fin (r-b)) : x (clause c (fixedRole j))=true := rfl
    have hb := hB
    have hr (v : V) : RailEq T b Q (x (rail v false)) (x (rail v true)) :=
      (complementary_rails T b Q r h hb hQ _ _).mpr rfl
    have hp (c : C) : 0<railReadCount Pos Neg b Q x c := by
      obtain ⟨q,hq,hB⟩ := hy c
      exact (positive_read_iff Pos Neg b Q hb0 hQ0 x c).mpr ⟨q,hq,hB⟩
    refine ⟨x,?_,fun c => ⟨hS0 c,hT1 c,hL0 c,hF1 c⟩⟩
    rintro (⟨v,t⟩|⟨c,i|(j|j)⟩)
    · change x (rail v t) = T (weightedCount _ _ _ (rail v t))
      rw [rail_count,no_feedback Pos Neg b x hS0,add_zero]
      cases t
      · exact (hr v).1
      · exact (hr v).2
    · rcases stage_fin2_eq i with (rfl|rfl)
      · change x (clause c sRole) = T (weightedCount _ _ _ (clause c sRole))
        rw [s_count,hS0,hT1]
        have hPhase : phaseCount (fun j : Fin (r-b) => x (clause c (fixedRole j)))=r-b := by
          simp [phaseCount,hF1,bit]
        rw [hPhase]
        change false = T (railReadCount Pos Neg b Q x c+(b+(r-b)))
        rw [Nat.add_comm (railReadCount _ _ _ _ _ _)]
        exact ((realize_or T r b _ hbr h).mpr (hp c)).symm
      · change x (clause c tRole) = T (weightedCount _ _ _ (clause c tRole))
        rw [t_count,hT1,hS0]
        simpa [phaseCount,hL0,bit,bonus] using h.leading_one.symm
    · change x (clause c (leafRole j)) = T (weightedCount _ _ _ (clause c (leafRole j)))
      rw [local_leaf_count,hL0,hT1]
      exact hb.symm
    · change x (clause c (fixedRole j)) = T (weightedCount _ _ _ (clause c (fixedRole j)))
      rw [local_fixed_count,hF1,hS0]
      exact h.leading_one.symm

theorem weighted_cnf_iff (Pos Neg : C → V → Prop) (T : ℕ → Bool) (b Q L r : ℕ)
    (hb0 : 0<b) (hbr : b≤r) (hQ : r<Q) (h : EventuallyZeroTop T r) (hS : NeutralSamples T b L) :
    (∃ x, WeightedEq (finiteCore Pos Neg L (r-b)) (coreWeight b Q) T x) ↔
      ∃ y, SatisfiesCNF Pos Neg y := by
  have hB := neutralAnti_from_samples T b L hS h.leading_one
  constructor
  · rintro ⟨x,hx⟩
    exact (weighted_forced_cnf_iff Pos Neg T b Q L r hb0 hbr hQ h hB).mp
      ⟨x,hx,clauses_forced Pos Neg T b Q L (r-b) h.leading_one hS x hx⟩
  · intro he
    obtain ⟨x,hx,_⟩ := (weighted_forced_cnf_iff Pos Neg T b Q L r hb0 hbr hQ h hB).mpr he
    exact ⟨x,hx⟩

theorem actual_cnf_reduction_iff [Nonempty C] (Pos Neg : C → V → Prop) (T : ℕ → Bool) (b Q L r : ℕ)
    (hb0 : 0<b) (hbr : b≤r) (hQ : r<Q) (h : EventuallyZeroTop T r) (hS : NeutralSamples T b L) :
    (∃ x, Equilibrium (variableBlowup (finiteCore Pos Neg L (r-b)) (coreWeight b Q)) T x ∧ Nontrivial x) ↔
      ∃ y, SatisfiesCNF Pos Neg y := by
  rw [variableBlowup_correspondence _ _ _ (coreWeight_pos hb0 (by omega))]
  constructor
  · rintro ⟨x,hx,_⟩
    exact (weighted_cnf_iff Pos Neg T b Q L r hb0 hbr hQ h hS).mp ⟨x,hx⟩
  · intro he
    obtain ⟨x,hx⟩ := (weighted_cnf_iff Pos Neg T b Q L r hb0 hbr hQ h hS).mpr he
    obtain ⟨c⟩ := ‹Nonempty C›
    exact ⟨x,hx,⟨clause c tRole,(clauses_forced Pos Neg T b Q L (r-b) h.leading_one hS x hx c).2.1⟩⟩

end FiniteZeroGoods
#print axioms FiniteZeroGoods.clauses_forced
#print axioms FiniteZeroGoods.profile_rails
#print axioms FiniteZeroGoods.actual_cnf_reduction_iff
