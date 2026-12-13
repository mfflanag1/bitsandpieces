import FiniteCNF

namespace FiniteZeroGoods
open CofiniteGoods
open scoped Classical
variable {V C : Type*} [Fintype V] [Fintype C]

def OnesDifferenceClosed (T : ℕ → Bool) : Prop :=
  ∀ u v, v≤u → T u=true → T v=true → T (u-v)=true

theorem eventually_zero_has_top (T : ℕ → Bool) (h0 : T 0=true)
    (ht : ∃ N, ∀ n≥N, T n=false) : ∃ r, EventuallyZeroTop T r := by
  classical
  obtain ⟨N,hN⟩ := ht
  have hBound (n : ℕ) (hn : T n=true) : n≤N := by
    by_contra he
    rw [hN n (by omega)] at hn
    contradiction
  let r := Nat.findGreatest (fun k => T k=true) N
  refine ⟨r,h0,Nat.findGreatest_spec (P := fun k => T k=true) (Nat.zero_le N) h0,?_⟩
  intro n hn
  by_contra he
  have hT : T n=true := by cases h : T n <;> simp_all
  have hLe := Nat.le_findGreatest (P := fun k => T k=true) (hBound n hT) hT
  change n≤r at hLe
  omega

theorem not_closed_samples (T : ℕ → Bool) (r : ℕ) (h : EventuallyZeroTop T r)
    (hNo : ¬OnesDifferenceClosed T) : ∃ b L, 0<b ∧ b≤r ∧ NeutralSamples T b L := by
  unfold OnesDifferenceClosed at hNo
  push Not at hNo
  obtain ⟨u,v,hvu,hu,hv,hmiss⟩ := hNo
  let b := u-v
  have hB0 : 0<b := by
    by_contra hz
    have he : u-v=0 := by dsimp [b] at hz; omega
    exact hmiss (he.symm ▸ h.leading_one)
  have hB : b≤r := by
    by_contra hh
    have hF := h.tail u (by dsimp [b] at hh; omega)
    rw [hF] at hu
    contradiction
  have hT : T b ≠ T 0 := by rw [h.leading_one]; exact hmiss
  exact ⟨b,v,hB0,hB,⟨hT,hv.trans h.leading_one.symm,by
    dsimp [b]
    rwa [Nat.add_sub_of_le hvu, h.leading_one]⟩⟩

theorem closed_top_arithmetic (T : ℕ → Bool) (r : ℕ) (h : EventuallyZeroTop T r)
    (hClosed : OnesDifferenceClosed T) (hr : 0<r) :
    ∃ d>0, d≤r ∧ (∀ n, T n=true ↔ n≤r ∧ d∣n) := by
  classical
  have hex : ∃ n, 0<n ∧ T n=true := ⟨r,hr,h.last_one⟩
  let d := Nat.find hex
  have hd : 0<d := (Nat.find_spec hex).1
  have hD := (Nat.find_spec hex).2
  have dLE : d≤r := Nat.find_min' hex ⟨hr,h.last_one⟩
  have hdiv (n : ℕ) (hn : T n=true) : d∣n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases h0 : n=0
      · simp [h0]
      · have hdn : d≤n := Nat.find_min' hex ⟨by omega,hn⟩
        have he := ih (n-d) (Nat.sub_lt (by omega) hd) (hClosed n d hdn hn hD)
        simpa [Nat.sub_add_cancel hdn] using dvd_add he (dvd_refl d)
  have hdown (k m : ℕ) (hk : T (d*(k+m))=true) : T (d*k)=true := by
    induction m with
    | zero => simpa using hk
    | succ m ih =>
      apply ih
      have hle : d≤d*(k+(m+1)) := Nat.le_mul_of_pos_right _ (by omega)
      have he := hClosed _ _ hle hk hD
      have hh : d*(k+(m+1))-d=d*(k+m) := by rw [←Nat.add_assoc,Nat.mul_add,Nat.mul_one]; omega
      simpa only [hh] using he
  refine ⟨d,hd,dLE,fun n => ?_⟩
  constructor
  · intro hn
    refine ⟨?_,hdiv n hn⟩
    by_contra hh
    rw [h.tail _ (by omega)] at hn
    contradiction
  · rintro ⟨hn,hDvd⟩
    obtain ⟨k,rfl⟩ := hDvd
    obtain ⟨q,hq⟩ := hdiv r h.last_one
    have hkq : k≤q := Nat.le_of_mul_le_mul_left (hq ▸ hn) hd
    have hTop := h.last_one
    rw [hq,←Nat.add_sub_of_le hkq] at hTop
    exact hdown k (q-k) hTop

theorem leading_one_not_closed_realizes_CNF [Nonempty C]
    (Pos Neg : C → V → Prop) (T : ℕ → Bool) (h0 : T 0=true)
    (ht : ∃ N, ∀ n≥N, T n=false) (hNo : ¬OnesDifferenceClosed T) :
    ∃ b L r, 0<b ∧ b≤r ∧ EventuallyZeroTop T r ∧ NeutralSamples T b L ∧
      ((∃ x, Equilibrium (variableBlowup (finiteCore Pos Neg L (r-b)) (coreWeight b (r+1))) T x ∧ Nontrivial x) ↔
      ∃ y, SatisfiesCNF Pos Neg y) := by
  obtain ⟨r,h⟩ := eventually_zero_has_top T h0 ht
  obtain ⟨b,L,hb,hbr,hS⟩ := not_closed_samples T r h hNo
  exact ⟨b,L,r,hb,hbr,h,hS,actual_cnf_reduction_iff Pos Neg T b (r+1) L r hb hbr (by omega) h hS⟩

end FiniteZeroGoods
#print axioms FiniteZeroGoods.closed_top_arithmetic
#print axioms FiniteZeroGoods.leading_one_not_closed_realizes_CNF
