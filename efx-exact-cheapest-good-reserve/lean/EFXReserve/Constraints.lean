import EFXReserve.Threshold

open scoped BigOperators
namespace BitsAndPieces.EFXReserve
open Finset
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {I G : Type*} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
variable (M : Market I G)

/-- The zero-coin threshold records an actual minimum physical item rather
than assigning an arbitrary sentinel to an empty noncoin bundle. -/
noncomputable def zeroNeed (i j : I) : ℕ :=
  if h : (bundle M j).Nonempty then
    ⌈heavy M i j - base M i - (bundle M j).inf' h (M.value i)⌉₊
  else 0

noncomputable def edgeWeight (i j : I) : ℤ := ⌈heavy M i j - base M i - 1⌉

noncomputable def need (i j : I) (t : ℕ) : ℕ :=
  if t = 0 then zeroNeed M i j else ((t : ℤ) + edgeWeight M i j).toNat

/-- The direct scalar form of EFX for observer i and target j. -/
def Compare (i j : I) (t s : ℕ) : Prop :=
  (∀ g, M.owner g = j → heavy M i j + (t : ℝ) - M.value i g ≤ base M i + (s : ℝ)) ∧
    (0 < t → heavy M i j + (t : ℝ) - 1 ≤ base M i + (s : ℝ))

private theorem zero_comparison_iff (i j : I) (s : ℕ) :
    zeroNeed M i j ≤ s ↔ Compare M i j 0 s := by
  classical
  by_cases h : (bundle M j).Nonempty
  · have hfirst : ∀ g, M.owner g = j → (bundle M j).inf' h (M.value i) ≤ M.value i g :=
      fun g hg => Finset.inf'_le (M.value i) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg⟩)
    obtain ⟨g,hg,hinf⟩ := Finset.exists_mem_eq_inf' h (M.value i)
    have hg' : M.owner g = j := (Finset.mem_filter.mp hg).2
    rw [zeroNeed, dif_pos h,Nat.ceil_le]
    constructor
    · intro hl
      exact ⟨fun x hx => by simp only [Nat.cast_zero,add_zero]; linarith [hfirst x hx],by simp⟩
    · intro hc
      have hr := hc.1 g hg'
      simp only [Nat.cast_zero,add_zero] at hr
      linarith
  · rw [zeroNeed,dif_neg h]
    constructor
    · intro _
      refine ⟨fun g hg => ?_,by simp⟩
      exact False.elim (h ⟨g,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg⟩⟩)
    · exact fun _ => Nat.zero_le s

private theorem positive_comparison_iff (i j : I) (t s : ℕ) (ht : 0 < t) :
    ((t : ℤ) + edgeWeight M i j).toNat ≤ s ↔ Compare M i j t s := by
  have hz (n : ℤ) : n.toNat ≤ s ↔ n ≤ (s : ℤ) := by omega
  rw [hz,edgeWeight,add_comm]
  have he : ⌈heavy M i j - base M i - 1⌉ + (t : ℤ) =
      ⌈heavy M i j - base M i - 1 + (t : ℝ)⌉ := by
    rw [← Int.ceil_add_intCast,Int.cast_natCast]
  rw [he, Int.ceil_le,Int.cast_natCast]
  constructor
  · intro h
    exact ⟨fun g _ => by linarith [M.cheapest i g],fun _ => by linarith⟩
  · intro hc
    linarith [hc.2 ht]

theorem need_iff_compare (i j : I) (t s : ℕ) : need M i j t ≤ s ↔ Compare M i j t s := by
  by_cases ht : t = 0
  · subst t
    simpa [need] using zero_comparison_iff M i j s
  · simpa only [need,if_neg ht] using positive_comparison_iff M i j t s (Nat.pos_of_ne_zero ht)

theorem efx_pressure_iff (k : I → ℕ) : EFX M k ↔ ∀ i j, need M i j (k j) ≤ k i := by
  constructor <;> intro h i j
  · exact (need_iff_compare M i j _ _).mpr (h i j)
  · exact (need_iff_compare M i j _ _).mp (h i j)

theorem need_monotone (i j : I) : Monotone (need M i j) := by
  intro t u htu
  apply (need_iff_compare M i j _ _).mpr
  have h := (need_iff_compare M i j u (need M i j u)).mp le_rfl
  have hReal : (t : ℝ) ≤ u := by exact_mod_cast htu
  refine ⟨fun g hg => by linarith [h.1 g hg],fun ht => ?_⟩
  have hUp := h.2 (ht.trans_le htu)
  linarith

/-- Every active arc is dominated by a potential difference. In particular,
every directed cycle made of these arcs has nonpositive signed weight. -/
theorem edge_potential (i j : I) :
    (edgeWeight M i j : ℝ) ≤ base M j - base M i := by
  have h := Int.ceil_lt_add_one (heavy M i j - base M i - 1)
  dsimp [edgeWeight]
  linarith [heavy_le_base M i j]

end BitsAndPieces.EFXReserve
#print axioms BitsAndPieces.EFXReserve.efx_pressure_iff
