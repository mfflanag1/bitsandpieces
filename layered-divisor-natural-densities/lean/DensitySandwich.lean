import PeriodicDensity

open Filter
open scoped BigOperators Topology
namespace DivisorLayer

theorem cutoff_mono {A B : ℕ → Prop} (h : ∀ n, 0 < n → A n → B n) (X : ℕ) :
    cutoffFraction A X ≤ cutoffFraction B X := by
  have hs : cut X A ⊆ cut X B := fun n hn => by
    obtain ⟨hx,ha⟩ := mem_cut.mp hn
    exact mem_cut.mpr ⟨hx,h n hx.1 ha⟩
  unfold cutoffFraction
  exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hs) (by positivity)

theorem cutoff_union_le {A B C : ℕ → Prop}
    (h : ∀ n, 0 < n → A n → B n ∨ C n) (X : ℕ) :
    cutoffFraction A X ≤ cutoffFraction B X + cutoffFraction C X := by
  classical
  have hs : cut X A ⊆ cut X B ∪ cut X C := fun n hn => by
    obtain ⟨hx,ha⟩ := mem_cut.mp hn
    rcases h n hx.1 ha with hb|hc
    · exact Finset.mem_union_left _ (mem_cut.mpr ⟨hx,hb⟩)
    · exact Finset.mem_union_right _ (mem_cut.mpr ⟨hx,hc⟩)
  have hCard := (Finset.card_le_card hs).trans (Finset.card_union_le (cut X B) (cut X C))
  unfold cutoffFraction
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hCard) (by positivity)

/-- A finite-density approximation criterion with a single exceptional
cutoff predicate and a genuine periodic approximant for each tolerance. -/
def SandwichPremise (A B : ℕ → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ P E : ℕ → Prop, ∃ r : ℕ, 0 < r ∧ RPeriodic r P ∧
      (∀ n, 0 < n → P n → B n ∨ E n) ∧
      (∀ n, 0 < n → A n → P n ∨ E n) ∧
      ∀ᶠ X : ℕ in atTop, cutoffFraction E X < ε

theorem sandwich_close {A B P E : ℕ → Prop}
    (hBA : ∀ n, 0 < n → B n → A n)
    (hPB : ∀ n, 0 < n → P n → B n ∨ E n)
    (hAP : ∀ n, 0 < n → A n → P n ∨ E n) (X : ℕ) :
    |cutoffFraction A X-cutoffFraction P X| ≤ cutoffFraction E X ∧
      |cutoffFraction B X-cutoffFraction P X| ≤ cutoffFraction E X := by
  have h1 := cutoff_union_le hPB X
  have h2 := cutoff_union_le hAP X
  have h3 := cutoff_mono hBA X
  exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,abs_le.mpr ⟨by linarith,by linarith⟩⟩

theorem difference_count (A B : ℕ → Prop)
    (hBA : ∀ n, 0 < n → B n → A n) (X : ℕ) :
    cutoffFraction (fun n => A n ∧ ¬B n) X = cutoffFraction A X-cutoffFraction B X := by
  classical
  have he : cut X (fun n => A n ∧ ¬B n) = cut X A \ cut X B := by
    ext n
    simp only [mem_cut,Finset.mem_sdiff]
    tauto
  have hs : cut X B ⊆ cut X A := fun n hn => by
    obtain ⟨hx,hb⟩ := mem_cut.mp hn
    exact mem_cut.mpr ⟨hx,hBA n hx.1 hb⟩
  unfold cutoffFraction
  rw [he,Finset.card_sdiff_of_subset hs,Nat.cast_sub (Finset.card_le_card hs),sub_div]

/-- Both real cutoff sequences converge to a common limit. The difference
set also has density zero. No analytic hypotheses are hidden in the proof. -/
theorem common_density_of_sandwich_approx (A B : ℕ → Prop)
    (hBA : ∀ n, 0 < n → B n → A n) (h : SandwichPremise A B) :
    ∃ d : ℝ, Tendsto (cutoffFraction A) atTop (𝓝 d) ∧
      Tendsto (cutoffFraction B) atTop (𝓝 d) ∧
      Tendsto (cutoffFraction (fun n => A n ∧ ¬ B n)) atTop (𝓝 0) := by
  have hc : CauchySeq (cutoffFraction A) := Metric.cauchySeq_iff.mpr <| by
    intro ε hε
    obtain ⟨P,E,r,hr,hP,hPB,hAP,hPoor⟩ := h (ε/4) (by positivity)
    have hp := Metric.tendsto_atTop.mp (periodic_density P r hr hP) (ε/4) (by positivity)
    obtain ⟨N,hN⟩ := hp
    obtain ⟨M,hM⟩ := eventually_atTop.mp hPoor
    have hx (X : ℕ) (hX : max M N ≤ X) : dist (cutoffFraction A X) (fraction r P) < ε/2 := by
      apply (dist_triangle _ (cutoffFraction P X) _).trans_lt
      have hPA := (sandwich_close hBA hPB hAP X).1
      rw [← Real.dist_eq] at hPA
      linarith [hM X ((le_max_left ..).trans hX),hN X ((le_max_right ..).trans hX)]
    refine ⟨max M N,fun x hx' y hy' => ?_⟩
    apply (dist_triangle _ (fraction r P) _).trans_lt
    rw [dist_comm (fraction r P)]
    linarith [hx x hx',hx y hy']
  obtain ⟨d,hd⟩ := cauchySeq_tendsto_of_complete hc
  have hDiff : Tendsto (cutoffFraction (fun n => A n ∧ ¬B n)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨P,E,r,hr,hP,hPB,hAP,hPoor⟩ := h ε hε
    filter_upwards [hPoor] with X hX
    have hs : ∀ n, 0 < n → (A n ∧ ¬ B n) → E n := fun n hn hab => by
      rcases hAP n hn hab.1 with hp|he
      · exact (hPB n hn hp).resolve_left hab.2
      · exact he
    have h0 : 0 ≤ cutoffFraction (fun n => A n ∧ ¬B n) X := by unfold cutoffFraction; positivity
    simpa only [Real.dist_eq,sub_zero,abs_of_nonneg h0] using
      (cutoff_mono hs X).trans_lt hX
  refine ⟨d,hd,?_,hDiff⟩
  have hb := hd.sub hDiff
  simp only [sub_zero] at hb
  apply hb.congr' (Eventually.of_forall fun X => ?_)
  rw [difference_count A B hBA X]
  ring

/-- Restricting both target sets to any positive-period cylinder preserves
the sandwich premise; the same absolute exceptional cutoff bound works. -/
theorem sandwich_inter_periodic {A B C : ℕ → Prop} {s : ℕ} (hs : 0 < s)
    (hC : RPeriodic s C) (h : SandwichPremise A B) :
    SandwichPremise (fun n => A n ∧ C n) (fun n => B n ∧ C n) := by
  intro ε hε
  obtain ⟨P,E,r,hr,hP,hPB,hAP,hPoor⟩ := h ε hε
  exact ⟨fun n => P n ∧ C n,E,r*s,Nat.mul_pos hr hs,
    (hP.of_dvd (dvd_mul_right _ _)).and (hC.of_dvd (dvd_mul_left _ _)),
    fun n hn hp => (hPB n hn hp.1).imp (fun hb => ⟨hb,hp.2⟩) id,
    fun n hn ha => (hAP n hn ha.1).imp (fun hp => ⟨hp,ha.2⟩) id,hPoor⟩

end DivisorLayer

#print axioms DivisorLayer.common_density_of_sandwich_approx
#print axioms DivisorLayer.sandwich_inter_periodic
