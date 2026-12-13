import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic

/-!
# O1: the bottom-up OBDD leaf-count sweep

Formalizes the pair recurrence in Maxwell Flanagan, O1-all-dimensions.md,
"An unfolding bound" (bitsandpieces commit a88aa9c110491774f28f8e3f8e05db63e64eaaea).
This module starts from the unfolding count equations, not a Boolean-function API.
-/

namespace O1PathCounts

variable {V : Type*}

/-- a bounds every processed node; at most one distinct node has count > b.
This describes the top-two bounds without sorting or requiring existence maxima. -/
structure TwoBound (w : V → ℕ) (pool : List V) (a b : ℕ) : Prop where
  order : b ≤ a
  top : ∀ v ∈ pool, w v ≤ a
  second : ∀ u ∈ pool, ∀ v ∈ pool, u ≠ v → w u ≤ b ∨ w v ≤ b

/-- Both child keys are distinct and already in the processed pool.
The pool includes every previously processed level, allowing skipped levels. -/
def ReadyNode (w : V → ℕ) (left right : V → V) (pool : List V) (v : V) : Prop :=
  left v ∈ pool ∧ right v ∈ pool ∧ left v ≠ right v ∧ w v = w (left v) + w (right v)

theorem TwoBound.add_of_distinct {w : V → ℕ} {pool : List V} {a b : ℕ}
    (h : TwoBound w pool a b) {u v : V}
    (hu : u ∈ pool) (hv : v ∈ pool) (hne : u ≠ v) : w u + w v ≤ a + b := by
  rcases h.second u hu v hv hne with h₁ | h₂
  · have h' := h.top v hv
    omega
  · have h' := h.top u hu
    omega

theorem TwoBound.ready_le {w : V → ℕ} {left right : V → V} {pool : List V}
    {a b : ℕ} (h : TwoBound w pool a b) {v : V}
    (hv : ReadyNode w left right pool v) : w v ≤ a + b := by
  obtain ⟨hl,hr,hne,heq⟩ := hv
  rw [heq]
  exact h.add_of_distinct hl hr hne

/-- A singleton layer changes (a,b) to (a+b,a). -/
theorem TwoBound.singleton {w : V → ℕ} {left right : V → V} {pool : List V}
    {a b : ℕ} (h : TwoBound w pool a b) {z : V}
    (hz : ReadyNode w left right pool z) : TwoBound w (z :: pool) (a+b) a := by
  refine ⟨by omega, ?_, ?_⟩
  · intro v hv
    rcases List.mem_cons.1 hv with rfl | hv
    · exact h.ready_le hz
    · exact (h.top v hv).trans (by omega)
  · intro u hu v hv hne
    rcases List.mem_cons.1 hu with rfl | hu
    · rcases List.mem_cons.1 hv with rfl | hv
      · exact (hne rfl).elim
      · exact Or.inr (h.top v hv)
    · exact Or.inl (h.top u hu)

/-- Any layer can use the symmetric bound (a+b,a+b); it is the update
for a wide layer (at least two new nodes). -/
theorem TwoBound.wide {w : V → ℕ} {left right : V → V} {pool L : List V}
    {a b : ℕ} (h : TwoBound w pool a b)
    (hL : ∀ z ∈ L, ReadyNode w left right pool z) :
    TwoBound w (L ++ pool) (a+b) (a+b) := by
  have htop : ∀ v ∈ L ++ pool, w v ≤ a+b := by
    intro v hv
    rcases List.mem_append.1 hv with hv | hv
    · exact h.ready_le (hL v hv)
    · exact (h.top v hv).trans (by omega)
  exact ⟨le_rfl, htop, fun u hu _ _ _ => Or.inl (htop u hu)⟩

/-- One bound update uses only the layer width. -/
def step (L : List V) (a b : ℕ) : ℕ × ℕ :=
  if L.length = 1 then (a+b,a) else (a+b,a+b)

theorem TwoBound.step {w : V → ℕ} {left right : V → V} {pool L : List V}
    {a b : ℕ} (h : TwoBound w pool a b)
    (hL : ∀ z ∈ L, ReadyNode w left right pool z) :
    TwoBound w (L ++ pool) (step L a b).1 (step L a b).2 := by
  cases L with
  | nil => simpa [O1PathCounts.step] using h.wide hL
  | cons z L =>
    cases L with
    | nil => simpa [O1PathCounts.step] using h.singleton (hL z (by simp))
    | cons v L => simpa [O1PathCounts.step] using h.wide hL

inductive ReadyLayers (w : V → ℕ) (left right : V → V) :
    List V → List (List V) → Prop
  | nil {pool} : ReadyLayers w left right pool []
  | cons {pool L layers} : L ≠ [] → (∀ z ∈ L, ReadyNode w left right pool z) →
      ReadyLayers w left right (L ++ pool) layers →
      ReadyLayers w left right pool (L :: layers)

def sweptPool (pool : List V) : List (List V) → List V
  | [] => pool
  | L :: layers => sweptPool (L ++ pool) layers

def sweep (a b : ℕ) : List (List V) → ℕ × ℕ
  | [] => (a,b)
  | L :: layers => sweep (step L a b).1 (step L a b).2 layers

theorem ReadyLayers.twoBound {w : V → ℕ} {left right : V → V}
    {pool : List V} {layers : List (List V)} (hL : ReadyLayers w left right pool layers)
    {a b : ℕ} (hpool : TwoBound w pool a b) :
    TwoBound w (sweptPool pool layers) (sweep a b layers).1 (sweep a b layers).2 := by
  induction hL generalizing a b with
  | nil => exact hpool
  | cons _ hReady _ ih =>
    exact ih (hpool.step hReady)

theorem twoBound_terminals {w : V → ℕ} {t0 t1 : V} (h0 : w t0 = 1) (h1 : w t1 = 1) :
    TwoBound w [t0,t1] 1 1 := by
  have ht (v : V) (hv : v ∈ [t0,t1]) : w v ≤ 1 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · omega
    · omega
  exact ⟨le_rfl, ht, fun u hu _ _ _ => Or.inl (ht u hu)⟩

/-- The actual root count is at most the final bound pair sum. -/
theorem rootCount_le_sweep {w : V → ℕ} {left right : V → V} {t0 t1 root : V}
    (h0 : w t0 = 1) (h1 : w t1 = 1) {layers : List (List V)}
    (hL : ReadyLayers w left right [t0,t1] layers)
    (hr : ReadyNode w left right (sweptPool [t0,t1] layers) root) :
    w root ≤ (sweep 1 1 layers).1 + (sweep 1 1 layers).2 :=
  (hL.twoBound (twoBound_terminals h0 h1)).ready_le hr

theorem step_balanced (L : List V) {a b : ℕ} (h₁ : b ≤ a) :
    (step L a b).2 ≤ (step L a b).1 ∧ (step L a b).1 ≤ 2*(step L a b).2 := by
  unfold step
  split <;> simp <;> omega

theorem singleton_first_factor (a : ℕ) :
    2 * ((a + a) + a) = 3 * (a + a) := by omega

theorem singleton_later_factor {a b : ℕ} (h : a ≤ 2*b) :
    3 * ((a+b)+a) ≤ 5 * (a+b) := by omega

theorem sweep_singletons_from_fib (m : ℕ) (xs : List V) :
    sweep (Nat.fib (m+2)) (Nat.fib (m+1)) (xs.map (fun v => [v])) =
      (Nat.fib (m + xs.length + 2), Nat.fib (m + xs.length + 1)) := by
  induction xs generalizing m with
  | nil => simp [sweep]
  | cons x xs ih =>
    simp only [List.map_cons, sweep, step, List.length_cons, List.length_nil, Nat.zero_add, if_true]
    have hsum : Nat.fib (m+2) + Nat.fib (m+1) = Nat.fib ((m+1)+2) := by
      calc
        _ = Nat.fib (m+1) + Nat.fib ((m+1)+1) := Nat.add_comm _ _
        _ = _ := (Nat.fib_add_two (n := m+1)).symm
    rw [hsum, show m+2=(m+1)+1 by omega, ih (m+1)]
    congr 1 <;> congr 1 <;> omega

theorem sweep_singletons (xs : List V) :
    sweep 1 1 (xs.map (fun v => [v])) =
      (Nat.fib (xs.length + 2), Nat.fib (xs.length + 1)) := by
  simpa [Nat.fib_two] using sweep_singletons_from_fib 0 xs

/-- In the all-singleton case the unfolded root has at most F_(k+3) leaves. -/
theorem rootCount_le_fib_of_singletons
    {w : V → ℕ} {left right : V → V} {t0 t1 root : V}
    (h0 : w t0 = 1) (h1 : w t1 = 1) {xs : List V}
    (hL : ReadyLayers w left right [t0,t1] (xs.map (fun v => [v])))
    (hr : ReadyNode w left right (sweptPool [t0,t1] (xs.map (fun v => [v]))) root) :
    w root ≤ Nat.fib (xs.length + 3) := by
  have h := rootCount_le_sweep h0 h1 hL hr
  rw [sweep_singletons] at h
  rw [show xs.length+3=(xs.length+1)+2 by omega, Nat.fib_add_two, add_comm]
  exact h

#print axioms O1PathCounts.TwoBound.step
#print axioms O1PathCounts.rootCount_le_sweep
#print axioms O1PathCounts.rootCount_le_fib_of_singletons

/-- Count singleton and nonsingleton layers separately. In valid layer runs
the nonsingletons are exactly the layers of width at least two. -/
def singletonCount : List (List V) → ℕ
  | [] => 0
  | L :: layers => if L.length = 1 then singletonCount layers + 1 else singletonCount layers

def wideCount : List (List V) → ℕ
  | [] => 0
  | L :: layers => if L.length = 1 then wideCount layers else wideCount layers + 1

theorem singletonCount_add_wideCount (layers : List (List V)) :
    singletonCount layers + wideCount layers = layers.length := by
  induction layers with
  | nil => rfl
  | cons L layers ih =>
    by_cases hs : L.length = 1 <;> simp [singletonCount,wideCount,hs] <;> omega

def pairMass (p : ℕ × ℕ) : ℚ := (p.1 : ℚ) + p.2

/-- Starting from any balanced pair, a singleton gains at most 5/3 and a
wide layer doubles the pair sum. Constants are verified as exact rationals. -/
theorem sweep_mass_le_uniform (layers : List (List V)) {a b : ℕ}
    (h₁ : b ≤ a) (h₂ : a ≤ 2*b) :
    pairMass (sweep a b layers) ≤
      pairMass (a,b) * (2 : ℚ)^wideCount layers * (5/3 : ℚ)^singletonCount layers := by
  induction layers generalizing a b with
  | nil => simp [sweep,wideCount,singletonCount]
  | cons L layers ih =>
    by_cases hs : L.length = 1
    · simp only [sweep,step,if_pos hs,wideCount,singletonCount]
      have hm : pairMass (a+b,a) ≤ pairMass (a,b) * (5/3 : ℚ) := by
        have hx : (3:ℚ)*((a:ℚ)+b+a) ≤ 5*((a:ℚ)+b) := by
          exact_mod_cast singleton_later_factor h₂
        simp only [pairMass,Nat.cast_add]
        linarith
      calc
        _ ≤ pairMass (a+b,a) * (2:ℚ)^wideCount layers * (5/3:ℚ)^singletonCount layers :=
          ih (by omega) (by omega)
        _ ≤ (pairMass (a,b) * (5/3:ℚ)) * (2:ℚ)^wideCount layers *
              (5/3:ℚ)^singletonCount layers :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm (by positivity)) (by positivity)
        _ = _ := by rw [pow_succ]; ring
    · simp only [sweep,step,if_neg hs,wideCount,singletonCount]
      calc
        _ ≤ pairMass (a+b,a+b) * (2:ℚ)^wideCount layers * (5/3:ℚ)^singletonCount layers :=
          ih (by omega) (by omega)
        _ = _ := by
          rw [pow_succ]
          simp only [pairMass,Nat.cast_add]
          ring

/-- From an equal seed, the first singleton costs only a factor of 3/2. -/
theorem sweep_mass_le_first_singleton (layers : List (List V)) (a : ℕ)
    (h : 0 < singletonCount layers) :
    pairMass (sweep a a layers) ≤
      (3 * (a:ℚ)) * (2 : ℚ)^wideCount layers * (5/3 : ℚ)^(singletonCount layers-1) := by
  induction layers generalizing a with
  | nil => simp [singletonCount] at h
  | cons L layers ih =>
    by_cases hs : L.length = 1
    · simp only [sweep,step,if_pos hs,wideCount,singletonCount,Nat.add_sub_cancel]
      calc
        _ ≤ pairMass (a+a,a) * (2:ℚ)^wideCount layers * (5/3:ℚ)^singletonCount layers :=
          sweep_mass_le_uniform layers (by omega) (by omega)
        _ = _ := by
          simp only [pairMass,Nat.cast_add]
          ring
    · simp only [singletonCount,if_neg hs] at h
      simp only [sweep,step,if_neg hs,wideCount,singletonCount]
      calc
        _ ≤ (3*((a+a:ℕ):ℚ)) * (2:ℚ)^wideCount layers *
              (5/3:ℚ)^(singletonCount layers-1) := ih _ h
        _ = _ := by rw [pow_succ,Nat.cast_add]; ring

/-- Exact normalization in the published bound. n is the number of
non-root levels plus one, s the number of singleton non-root levels. -/
theorem rootCount_le_paper_bound
    {w : V → ℕ} {left right : V → V} {t0 t1 root : V}
    (h0 : w t0 = 1) (h1 : w t1 = 1) {layers : List (List V)}
    (hL : ReadyLayers w left right [t0,t1] layers)
    (hr : ReadyNode w left right (sweptPool [t0,t1] layers) root)
    (hs : 0 < singletonCount layers) :
    (w root : ℚ) ≤ (2 : ℚ)^(layers.length+1) * (3/4 : ℚ) *
      (5/6 : ℚ)^(singletonCount layers-1) := by
  have h0' := rootCount_le_sweep h0 h1 hL hr
  have h1' : (w root:ℚ) ≤ pairMass (sweep 1 1 layers) := by
    unfold pairMass
    exact_mod_cast h0'
  have h2' := sweep_mass_le_first_singleton layers 1 hs
  apply h1'.trans (h2'.trans_eq ?_)
  have hl : layers.length + 1 = wideCount layers + (singletonCount layers-1) + 2 := by
    have := singletonCount_add_wideCount layers
    omega
  rw [hl, pow_add, pow_add]
  have hh : (5/3 : ℚ) = 2 * (5/6 : ℚ) := by norm_num
  rw [hh, mul_pow]
  push_cast
  ring

#print axioms O1PathCounts.rootCount_le_paper_bound

/-- Total number of non-root nodes named by the schedule. -/
def layerBudget : List (List V) → ℕ
  | [] => 0
  | L :: layers => L.length + layerBudget layers

theorem ReadyLayers.nodeBudget_bound {w : V → ℕ} {left right : V → V}
    {pool : List V} {layers : List (List V)} (hL : ReadyLayers w left right pool layers) :
    singletonCount layers + 2 * wideCount layers ≤ layerBudget layers := by
  induction hL with
  | nil => simp [singletonCount,wideCount,layerBudget]
  | @cons pool L layers hne _ _ ih =>
    by_cases hs : L.length = 1
    · simp [singletonCount,wideCount,layerBudget,hs]
      omega
    · have hpos := List.length_pos_iff.mpr hne
      simp [singletonCount,wideCount,layerBudget,hs]
      omega

/-- If n includes the root and B charges every listed node, then the
paper's deficit d = 2n−1−B is at most the number of singleton levels. -/
theorem ReadyLayers.deficit_le_singletons {w : V → ℕ} {left right : V → V}
    {pool : List V} {layers : List (List V)} (hL : ReadyLayers w left right pool layers) :
    2*(layers.length+1)-1-(1+layerBudget layers) ≤ singletonCount layers := by
  have hb := hL.nodeBudget_bound
  have hsum := singletonCount_add_wideCount layers
  omega

#print axioms O1PathCounts.ReadyLayers.deficit_le_singletons

private theorem endpoint_ratio (k : ℕ) :
    (3/4 : ℚ) * (5/6 : ℚ)^(k+2) < ((k:ℚ)+4)/(2*(k:ℚ)+7) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [show k.succ+2=(k+2)+1 by omega, pow_succ, ← mul_assoc]
    calc
      _ < (((k:ℚ)+4)/(2*(k:ℚ)+7)) * (5/6:ℚ) :=
        mul_lt_mul_of_pos_right ih (by norm_num)
      _ < _ := by
        push_cast
        rw [div_mul_eq_mul_div]
        apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
        nlinarith [sq_nonneg (k:ℚ), Nat.cast_nonneg (α := ℚ) k]

/-- Exact arithmetic behind the small-budget case of O1. Unlike the paper's
chord comparison, reduce to n=d+1 for d≥3 and handle d=1,2 directly. -/
theorem small_budget_ratio_lt (n d : ℕ) (hn : 4 ≤ n) (hd : 1 ≤ d)
    (hnd : d ≤ n-1) :
    (3/4 : ℚ) * (5/6 : ℚ)^(d-1) < 1 - (d:ℚ)/(2*(n:ℚ)-1) := by
  have hn' : (4:ℚ) ≤ (n:ℚ) := by exact_mod_cast hn
  have hd0 : (0:ℚ) < 2*(n:ℚ)-1 := by linarith
  by_cases hd1 : d=1
  · subst d
    norm_num
    have h : (1:ℚ)/(2*(n:ℚ)-1) < 1/4 := (div_lt_iff₀ hd0).2 (by linarith)
    rw [one_div] at h
    linarith
  by_cases hd2 : d=2
  · subst d
    norm_num
    have h : (2:ℚ)/(2*(n:ℚ)-1) < 3/8 := (div_lt_iff₀ hd0).2 (by linarith)
    linarith
  let k := d-3
  have hk : d = k+3 := by dsimp [k]; omega
  have hk' : (d:ℚ) = (k:ℚ)+3 := by exact_mod_cast hk
  have hpow : d-1 = k+2 := by omega
  have hD : (d:ℚ)+1 ≤ (n:ℚ) := by
    have h : d+1 ≤ n := by omega
    exact_mod_cast h
  have hh : (d:ℚ)/(2*(n:ℚ)-1) ≤ (d:ℚ)/(2*(d:ℚ)+1) := by
    apply (div_le_div_iff₀ hd0 (by positivity)).2
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  calc
    _ < ((k:ℚ)+4)/(2*(k:ℚ)+7) := by rw [hpow]; exact endpoint_ratio k
    _ = 1 - (d:ℚ)/(2*(d:ℚ)+1) := by rw [hk']; field_simp; ring
    _ ≤ _ := by linarith

#print axioms O1PathCounts.small_budget_ratio_lt

private theorem pow_five_six_antitone {i j : ℕ} (hij : i ≤ j) :
    (5/6 : ℚ)^j ≤ (5/6 : ℚ)^i := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [pow_add]
  have h : (5/6 : ℚ)^k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  simpa using mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (5/6 : ℚ)^i)

/-- The strict small-budget comparison for any certified unfolding schedule,
conditional on the decision-tree numerator being bounded by root-count−1.
No assertion here constructs a decision tree or proves optimality of a BDD. -/
theorem small_budget_strict_of_unfolding
    {w : V → ℕ} {left right : V → V} {t0 t1 root : V}
    (h0 : w t0 = 1) (h1 : w t1 = 1) {layers : List (List V)}
    (hL : ReadyLayers w left right [t0,t1] layers)
    (hr : ReadyNode w left right (sweptPool [t0,t1] layers) root)
    (hn : 4 ≤ layers.length+1) (hB : 1+layerBudget layers ≤ 2*(layers.length+1)-2)
    {D : ℕ} (hD : D+1 ≤ w root) :
    (D:ℚ)/(1+(layerBudget layers:ℚ)) <
      ((2:ℚ)^(layers.length+1)-1)/(2*((layers.length:ℚ)+1)-1) := by
  let n : ℕ := layers.length+1
  let B : ℕ := 1+layerBudget layers
  let d : ℕ := 2*n-1-B
  change 4≤n at hn
  change B≤2*n-2 at hB
  have hBmin : n ≤ B := by
    have hsum := singletonCount_add_wideCount layers
    have hb := hL.nodeBudget_bound
    dsimp [n,B]
    omega
  have hd : 1≤d := by dsimp [d]; omega
  have hdn : d≤n-1 := by dsimp [d]; omega
  have hds : d≤singletonCount layers := hL.deficit_le_singletons
  have hs : 0<singletonCount layers := by omega
  have hpow := pow_five_six_antitone (show d-1≤singletonCount layers-1 by omega)
  have hfac := (mul_le_mul_of_nonneg_left hpow (by norm_num : (0:ℚ)≤3/4)).trans_lt
    (small_budget_ratio_lt n d hn hd hdn)
  have hnq : (4:ℚ) ≤ (n:ℚ) := by exact_mod_cast hn
  have hT : 0 < 2*(n:ℚ)-1 := by linarith
  have hsum : (d:ℚ)+(B:ℚ)+1=2*(n:ℚ) := by
    have h : d+B+1=2*n := by dsimp [d]; omega
    exact_mod_cast h
  have hFacEq : 1-(d:ℚ)/(2*(n:ℚ)-1) = (B:ℚ)/(2*(n:ℚ)-1) := by
    rw [show (d:ℚ)=2*(n:ℚ)-1-(B:ℚ) by linarith]
    field_simp
    ring
  rw [hFacEq] at hfac
  have hroot := rootCount_le_paper_bound h0 h1 hL hr hs
  change (w root:ℚ) ≤ (2:ℚ)^n * (3/4:ℚ) * (5/6:ℚ)^(singletonCount layers-1) at hroot
  have hUpper := mul_lt_mul_of_pos_left hfac (by positivity : 0 < (2:ℚ)^n)
  rw [← mul_assoc] at hUpper
  have hD' : (D:ℚ)+1≤(w root:ℚ) := by exact_mod_cast hD
  have hFinal := (hD'.trans hroot).trans_lt hUpper
  rw [← mul_div_assoc] at hFinal
  have hCross := (lt_div_iff₀ hT).1 hFinal
  have hBq : (B:ℚ)+2≤2*(n:ℚ) := by
    have h : B+2≤2*n := by omega
    exact_mod_cast h
  have hBpos : 0 < (B:ℚ) := by exact_mod_cast (show 0<B by dsimp [B]; omega)
  have hGoal : (D:ℚ)/(B:ℚ) < ((2:ℚ)^n-1)/(2*(n:ℚ)-1) := by
    apply (div_lt_div_iff₀ hBpos hT).2
    nlinarith [hCross]
  simpa [B,n,Nat.cast_add] using hGoal

#print axioms O1PathCounts.small_budget_strict_of_unfolding

end O1PathCounts
