import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.DefsDag

/-!
# Lemma L64: `dag_simple`

Group: dag. Difficulty guess: easy. Uses: none.
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- The network is a simple directed graph: no loops and no parallel edges (paper l. 2036–2041).

**Proof hint.** `rcases e with ⟨i, _ | _ | _ | _ | _⟩` and the same for `e'`; `simp [dtl, dhd]` and `Fin.castSucc_inj`, `Fin.succ_inj`, `Fin.castSucc_ne_succ`-style facts; `Prod.ext`. -/
theorem dag_simple {k m R : ℕ} (e e' : DE k m R) :
    (dtl e = dtl e' → dhd e = dhd e' → e = e') ∧ dtl e ≠ dhd e := by
  constructor
  · intro h1 h2
    rcases e with ⟨i, _ | _ | _ | _ | _⟩ <;> rcases e' with ⟨i', _ | _ | _ | _ | _⟩ <;>
      simp_all [dtl, dhd, Fin.ext_iff, Prod.ext_iff, MV.l.injEq, MV.u.injEq, MV.v.injEq, MV.r.injEq] <;>
      omega
  · rcases e with ⟨i, _ | _ | _ | _ | _⟩ <;> simp [dtl, dhd]

end Withholding.Skel
