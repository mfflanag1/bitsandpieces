import WithholdingNetworks.Skel.DefsForms
import WithholdingNetworks.Skel.DefsDag

/-!
# Lemma L79: `dagProf_raise`

Group: dag. Difficulty guess: easy. Uses: none.
-/

namespace Withholding.Skel

open Finset Withholding.GrandMarginal

/-- Raising one low middle edge from `1` to `m` changes no other report (paper l. 2105–2107).

**Proof hint.** `funext e`; `rcases e with ⟨i', _ | _ | _ | _ | _⟩`; `simp [dagProf, raise, Function.update_apply]` with case splits on `i' = i`, `j' = j`. -/
theorem dagProf_raise {k m R : ℕ} (H : Cfg k m) (i : Fin k) (j : Fin m) (hj : j ∉ H i) :
    (∀ e, 0 ≤ dagProf (R := R) H e) ∧
      dagProf (R := R) H = Function.update (dagProf (R := R) (raise H i j)) (i, .uv j) 1 := by
  refine ⟨fun e => ?_, ?_⟩
  · rcases e with ⟨i', _ | _ | _ | _ | _⟩ <;> simp only [dagProf] <;>
      first | positivity | (split_ifs <;> positivity)
  · funext e
    rcases e with ⟨i', _ | _ | j' | _ | _⟩
    · simp [dagProf, raise, Function.update_apply]
    · simp [dagProf, raise, Function.update_apply]
    · by_cases hi : i' = i
      · subst hi
        by_cases hjj : j' = j
        · subst hjj
          simp [dagProf, raise, Function.update_apply, hj]
        · simp [dagProf, raise, Function.update_apply, hjj]
      · simp [dagProf, raise, Function.update_apply, hi]
    · simp [dagProf, raise, Function.update_apply]
    · simp [dagProf, raise, Function.update_apply]

end Withholding.Skel
