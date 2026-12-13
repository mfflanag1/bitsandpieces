import TrackGirth
import PinGirth
import BaseTransfer

namespace CofiniteGoods
open scoped Classical
variable {C A : Type*} [Fintype C] [Fintype A]

theorem reduction_graph_girth (formula : C → Fin 3 → A) (g : ℕ) (hg : 3≤g) :
    GirthAtLeast (reductionGraph formula g hg) g :=
  pinAttached_preserves_girth (coreGraph (trackGraph formula g (by omega))) coreOwner g hg
    (core_tracks_high_girth formula g (by omega))

/-- Positive exact-one SAT on a nonempty clause type reduces to existence of
a nontrivial equilibrium in the exact degree-five simple graph of prescribed
girth. Clause slots remain distinct even when their variable labels repeat. -/
theorem high_girth_exact_one_reduction [Nonempty C]
    (formula : C → Fin 3 → A) (g : ℕ) (hg : 3≤g) (T : ℕ → Bool) (hT : PrefixOK T) :
    GirthAtLeast (reductionGraph formula g hg) g ∧
    (∀ x v, count (reductionGraph formula g hg) x v ≤ 5) ∧
    ((∃ x, Equilibrium (reductionGraph formula g hg) T x ∧ Nontrivial x) ↔
      ∃ value, SatisfiesExactOne formula value) :=
  ⟨reduction_graph_girth formula g hg,reduction_graph_max_degree formula g hg,
    reduction_graph_nontrivial_iff formula g hg T hT⟩

end CofiniteGoods
#print axioms CofiniteGoods.reduction_graph_girth
#print axioms CofiniteGoods.high_girth_exact_one_reduction
