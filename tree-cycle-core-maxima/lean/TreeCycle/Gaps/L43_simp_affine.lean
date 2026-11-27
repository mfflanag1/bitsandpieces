import TreeCycle.Gaps.DefsGraph
import TreeCycle.Gaps.DefsSimplex
import TreeCycle.Pilot.Main

/-!
# Gaps lemma L43: `simp_affine`

Group: simplex. Difficulty guess: hard. Uses: none.

Fill in the proof. Do not change the statement (from the name up to `:=`): the check
script `GAPS/check_lemma.sh` compares it with `GAPS/frozen/L43_simp_affine.stmt`.
Helper lemmas may be added above the main lemma. No `sorry`, `admit`, `native_decide`
or `axiom`.
-/

namespace TriMarket.Gaps

open Finset TriMarket TriMarket.Pilot

/-- `prop:simplex`: `w ↦ alloc q (paramsOf q w)` is an affine map.

**Proof hint.** Let `f w := alloc q (paramsOf q w)`. Show `f (w + w') + f 0 = f w + f w'` and `f (c • w) = c • f w + (1 - c) • f 0` (`funext ⟨a, t⟩; rcases t with s | k | k; fin_cases a; simp [alloc, paramsOf, Params.ell, Params.o, Finset.sum_add_distrib, Finset.mul_sum]`; the `dite`s in `paramsOf` split with `split_ifs` or are rewritten under `Finset.sum_congr` using `Finset.mem_range`; `ring`). Then the linear part `L w := f w - f 0` is linear (`LinearMap.mk`, `map_add'`, `map_smul'`), and `Φ := ⟨f, L, fun v p => …⟩` (`AffineMap.mk`, `map_vadd'` is `f (v + p) = (f v - f 0) + f p`, `vadd_eq_add`). Alternatively write `f` as `AffineMap.const` plus a sum of `LinearMap.proj`-type maps. -/
theorem simp_affine (q : ℕ) :
    ∃ Φ : (SIdx q → ℚ) →ᵃ[ℚ] (Player (Lab q) → ℚ), ∀ w, Φ w = alloc q (paramsOf q w) := by
  have hα : ∀ w w' : SIdx q → ℚ, (paramsOf q (w + w')).α = (paramsOf q w).α + (paramsOf q w').α := by
    intro w w'; simp [paramsOf, add_div]
  have hl0 : ∀ w w' : SIdx q → ℚ, (paramsOf q (w + w')).l0 = (paramsOf q w).l0 + (paramsOf q w').l0 := by
    intro w w'; simp [paramsOf]
  have hd : ∀ w w' : SIdx q → ℚ, ∀ k, (paramsOf q (w + w')).d k = (paramsOf q w).d k + (paramsOf q w').d k := by
    intro w w' k; simp only [paramsOf]; split_ifs <;> simp
  have hr : ∀ w w' : SIdx q → ℚ, ∀ k, (paramsOf q (w + w')).r k = (paramsOf q w).r k + (paramsOf q w').r k := by
    intro w w' k; simp only [paramsOf]; split_ifs <;> simp
  have he : ∀ w w' : SIdx q → ℚ, ∀ k, (paramsOf q (w + w')).e k = (paramsOf q w).e k + (paramsOf q w').e k := by
    intro w w' k; simp only [paramsOf]; split_ifs <;> simp
  have hf : ∀ w w' : SIdx q → ℚ, ∀ k, (paramsOf q (w + w')).f k = (paramsOf q w).f k + (paramsOf q w').f k := by
    intro w w' k; simp only [paramsOf]; split_ifs <;> simp
  have hz_α : (paramsOf q 0).α = 0 := by simp [paramsOf]
  have hz_l0 : (paramsOf q 0).l0 = 0 := by simp [paramsOf]
  have hz_d : ∀ k, (paramsOf q 0).d k = 0 := by intro k; simp only [paramsOf]; split_ifs <;> simp
  have hz_r : ∀ k, (paramsOf q 0).r k = 0 := by intro k; simp only [paramsOf]; split_ifs <;> simp
  have hz_e : ∀ k, (paramsOf q 0).e k = 0 := by intro k; simp only [paramsOf]; split_ifs <;> simp
  have hz_f : ∀ k, (paramsOf q 0).f k = 0 := by intro k; simp only [paramsOf]; split_ifs <;> simp
  have hsα : ∀ (c : ℚ) (w : SIdx q → ℚ), (paramsOf q (c • w)).α = c * (paramsOf q w).α := by
    intro c w; simp [paramsOf]; ring
  have hsl0 : ∀ (c : ℚ) (w : SIdx q → ℚ), (paramsOf q (c • w)).l0 = c * (paramsOf q w).l0 := by
    intro c w; simp [paramsOf]
  have hsd : ∀ (c : ℚ) (w : SIdx q → ℚ) k, (paramsOf q (c • w)).d k = c * (paramsOf q w).d k := by
    intro c w k; simp only [paramsOf]; split_ifs <;> simp
  have hsr : ∀ (c : ℚ) (w : SIdx q → ℚ) k, (paramsOf q (c • w)).r k = c * (paramsOf q w).r k := by
    intro c w k; simp only [paramsOf]; split_ifs <;> simp
  have hse : ∀ (c : ℚ) (w : SIdx q → ℚ) k, (paramsOf q (c • w)).e k = c * (paramsOf q w).e k := by
    intro c w k; simp only [paramsOf]; split_ifs <;> simp
  have hsf : ∀ (c : ℚ) (w : SIdx q → ℚ) k, (paramsOf q (c • w)).f k = c * (paramsOf q w).f k := by
    intro c w k; simp only [paramsOf]; split_ifs <;> simp
  have hA : ∀ (w w' : SIdx q → ℚ) (p : Player (Lab q)),
      alloc q (paramsOf q (w + w')) p + alloc q (paramsOf q 0) p =
        alloc q (paramsOf q w) p + alloc q (paramsOf q w') p := by
    rintro w w' ⟨a, t⟩
    rcases t with s | k | k <;> fin_cases a <;>
      simp [alloc, Params.ell, Params.o, hα, hl0, hd, hr, he, hf, hz_α, hz_l0, hz_d, hz_r,
        hz_e, hz_f, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range] <;>
      (try simp only [Finset.mul_sum, Finset.sum_add_distrib, mul_add, mul_sub, sub_mul, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, smul_eq_mul]) <;> ring
  have hB : ∀ (c : ℚ) (w : SIdx q → ℚ) (p : Player (Lab q)),
      alloc q (paramsOf q (c • w)) p =
        c * alloc q (paramsOf q w) p + (1 - c) * alloc q (paramsOf q 0) p := by
    intro c w ⟨a, t⟩
    rcases t with s | k | k <;> fin_cases a <;>
      simp [alloc, Params.ell, Params.o, hsα, hsl0, hsd, hsr, hse, hsf, hz_α, hz_l0, hz_d,
        hz_r, hz_e, hz_f, Finset.mul_sum, Finset.sum_const, Finset.card_range] <;>
      (try simp only [Finset.mul_sum, Finset.sum_add_distrib, mul_add, mul_sub, sub_mul, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, smul_eq_mul]) <;> ring
  refine ⟨{ toFun := fun w => alloc q (paramsOf q w)
          , linear := { toFun := fun w => alloc q (paramsOf q w) - alloc q (paramsOf q 0)
                      , map_add' := fun x y => ?_
                      , map_smul' := fun c x => ?_ }
          , map_vadd' := fun pt v => ?_ }, fun w => rfl⟩
  · funext z
    simp only [Pi.add_apply, Pi.sub_apply]
    linarith [hA x y z]
  · funext z
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, RingHom.id_apply]
    rw [hB c x z]
    ring
  · funext z
    simp only [vadd_eq_add, Pi.add_apply, Pi.sub_apply, LinearMap.coe_mk, AddHom.coe_mk]
    linarith [hA v pt z]

end TriMarket.Gaps
