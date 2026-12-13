import EFXReserve.Threshold

open scoped BigOperators
namespace BitsAndPieces.EFXReserve.Control
open Finset
set_option maxHeartbeats 1500000
@[simp] private theorem val_two : (2 : Fin 3).val = 2 := rfl

/-- The manuscript's strict example: two A copies (values 5,3), one B
copy (values 1,2), and unit coins. Winners are fixed, without ties. -/
noncomputable def sample : Market (Fin 2) (Fin 3) where
  value i g := if i.val = 0 then (if g.val = 2 then 1 else 5) else (if g.val = 2 then 2 else 3)
  owner g := if g.val = 2 then 1 else 0
  cheapest := by intro i g; fin_cases i <;> fin_cases g <;> norm_num
  wins := by intro i g; fin_cases i <;> fin_cases g <;> norm_num

def award (i : Fin 2) : ℕ := if i.val = 0 then 0 else 1

theorem award_stock : stock award = 1 := by
  simp [stock,award,Fin.sum_univ_two]

theorem award_efx : EFX sample award := by
  intro i j
  fin_cases i <;> fin_cases j <;> constructor
  all_goals
    first
    | intro g hg
      fin_cases g <;> norm_num [sample,award,heavy,bundle,Finset.sum_filter,load,base,Fin.sum_univ_three] at *
    | intro h
      norm_num [sample,award,heavy,bundle,Finset.sum_filter,load,base,Fin.sum_univ_three] at *

theorem zero_fails : ¬ EFX sample (0 : Fin 2 → ℕ) := by
  intro h
  have q := (h 1 0).1 0 (by rfl)
  norm_num [sample,heavy,bundle,Finset.sum_filter,load,base,Fin.sum_univ_three] at q

theorem control_exact_threshold (K : ℕ) :
    (∃ p, EFX sample p ∧ stock p = K) ↔ 1 ≤ K := by
  constructor
  · rintro ⟨p,hp,he⟩
    by_contra hn
    have hK : K = 0 := by omega
    have hz : p = 0 := by
      funext i
      have h := Finset.single_le_sum (f := p) (fun j _ => Nat.zero_le (p j)) (Finset.mem_univ i)
      change p i ≤ stock p at h
      rw [he,hK] at h
      exact le_antisymm h (Nat.zero_le _)
    exact zero_fails (hz ▸ hp)
  · intro h
    obtain ⟨p,hp,hs⟩ := efx_at_larger_stock sample award award_efx (K-1)
    exact ⟨p,hp,by rw [hs,award_stock,Nat.add_sub_of_le h]⟩

end BitsAndPieces.EFXReserve.Control
#print axioms BitsAndPieces.EFXReserve.Control.control_exact_threshold
