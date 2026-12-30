import LorentzMirror.Homogenization.ChartExitCutoff

open MeasureTheory
open scoped Classical ENNReal BigOperators

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments

variable {d : ℕ}

def chartSurvival (A : PortWalkChart d) (start : PhysicalDart d) (M : ℕ) :
    Set (ℕ → PortCoin d) :=
  {coins | chartHeadSite (A.headAt start coins M) ≠ none}

theorem measurableSet_chartSurvival (A : PortWalkChart d) (start : PhysicalDart d) (M : ℕ) :
    MeasurableSet (chartSurvival A start M) := by
  letI : MeasurableSpace (ChoiceTape (PortCoin d) M) := ⊤
  letI : MeasurableSingletonClass (ChoiceTape (PortCoin d) M) := ⟨fun _ => trivial⟩
  have hm : Measurable (fun coins : ℕ → PortCoin d => chronologicalCoinTape coins M) :=
    measurable_to_countable' fun z => (walkCoin_prefix_atom_measurable M z).1
  have he : chartSurvival A start M =
      (fun coins => chronologicalCoinTape coins M) ⁻¹'
        {z | chartHeadSite (chartTapeHead A M start z) ≠ none} := by
    ext coins
    exact (congrArg (fun a => chartHeadSite a ≠ none) (chartTapeHead_eq_headAt A start coins M)).symm.to_iff
  rw [he]
  exact hm trivial

theorem walkCoin_survival_eq_average (A : PortWalkChart d) (start : PhysicalDart d) (M : ℕ) :
    ((walkCoinLaw d) (chartSurvival A start M)).toReal =
      (∑ z : ChoiceTape (PortCoin d) M,
        if chartHeadSite (chartTapeHead A M start z) ≠ none then (1 : ℝ) else 0) /
        Fintype.card (ChoiceTape (PortCoin d) M) := by
  let f (z : ChoiceTape (PortCoin d) M) :=
    if chartHeadSite (chartTapeHead A M start z) ≠ none then (1 : ℝ) else 0
  have h := walkCoin_integral_prefix M f
  have he : (fun coins => f (chronologicalCoinTape coins M)) =
      (chartSurvival A start M).indicator (fun _ => (1 : ℝ)) := by
    funext coins
    simp only [f,chartTapeHead_eq_headAt,Set.indicator_apply,chartSurvival,Set.mem_setOf_eq]
  rw [he,integral_indicator (measurableSet_chartSurvival A start M),integral_const,
    Measure.real,Measure.restrict_apply_univ,smul_eq_mul,mul_one] at h
  exact h

/-- Uniform-root tail bound on the exact infinite common-coin sample of
a finite physical box, at a fixed physical offset and direction. -/
theorem witnessedCell_coin_survival_le {B side : ℕ}
    (V : CutVolume d) (ω : Environment d) (core : Finset (Site d))
    (s : V.PathSigns ω) (offset : Site d) (v : Port d)
    (hB : 0 < B) (hside : 0 < side) (hV : V.sites = cube d (B*side)) (M : ℕ) :
    let O := V.orientationFromSigns ω core s
    let A := physicalPortWalkChart V ω core O
    (∑ c : witnessedCellSources (B := B) (n := side) V ω core s offset v,
      ((walkCoinLaw d) (chartSurvival A
        (physicalArrowEnd V ω core O (witnessedCellSourceArrow V ω core s offset v c)) M)).toReal) /
      Fintype.card (AmbientCell d side) ≤ (4 * (d : ℝ) * (B : ℝ)^d) / (M+1) := by
  intro O A
  simp_rw [walkCoin_survival_eq_average]
  exact witnessedCell_chart_survival_le V ω core s offset v hB hside hV M

private theorem chartPairCutoff_measurable (A : PortWalkChart d) (start₁ start₂ : PhysicalDart d)
    (f : State d → ℂ) (M : ℕ) (true₁ true₂ test : ℂ) :
    Measurable (fun z : (ℕ → PortCoin d) × (ℕ → PortCoin d) =>
      exitScore true₁ true₂ test (chartExitPrefix A start₁ f M z.1)
        (chartExitPrefix A start₂ f M z.2)) := by
  have h₁ : Measurable (fun z : (ℕ → PortCoin d) × (ℕ → PortCoin d) => chartExitPrefix A start₁ f M z.1) :=
    (measurable_chartExitPrefix A start₁ f M).comp measurable_fst
  have h₂ : Measurable (fun z : (ℕ → PortCoin d) × (ℕ → PortCoin d) => chartExitPrefix A start₂ f M z.2) :=
    (measurable_chartExitPrefix A start₂ f M).comp measurable_snd
  unfold exitScore payoffPair
  fun_prop

private theorem chartPairFull_measurable (A : PortWalkChart d) (start₁ start₂ : PhysicalDart d)
    (f : State d → ℂ) (true₁ true₂ test : ℂ) :
    Measurable (fun z : (ℕ → PortCoin d) × (ℕ → PortCoin d) =>
      exitScore true₁ true₂ test (chartExitPayoff A start₁ f z.1)
        (chartExitPayoff A start₂ f z.2)) := by
  have h₁ : Measurable (fun z : (ℕ → PortCoin d) × (ℕ → PortCoin d) => chartExitPayoff A start₁ f z.1) :=
    (measurable_chartExitPayoff A start₁ f).comp measurable_fst
  have h₂ : Measurable (fun z : (ℕ → PortCoin d) × (ℕ → PortCoin d) => chartExitPayoff A start₂ f z.2) :=
    (measurable_chartExitPayoff A start₂ f).comp measurable_snd
  unfold exitScore payoffPair
  fun_prop

/-- Replacing the two full outgoing walk payoffs by their cutoff
payoffs costs at most the sum of the two exact coin survival masses. -/
theorem chartPair_integral_cutoff_le (A : PortWalkChart d) (start₁ start₂ : PhysicalDart d)
    (f : State d → ℂ) {R : ℝ} (hR : 0 ≤ R) (hf : ∀ x, ‖f x‖ ≤ R)
    (true₁ true₂ test : ℂ) (h₁ : ‖true₁‖ ≤ R) (h₂ : ‖true₂‖ ≤ R) (hg : ‖test‖ ≤ R) (M : ℕ) :
    let μ := (walkCoinLaw d).prod (walkCoinLaw d)
    |(∫ z, exitScore true₁ true₂ test (chartExitPrefix A start₁ f M z.1)
        (chartExitPrefix A start₂ f M z.2) ∂μ) -
      (∫ z, exitScore true₁ true₂ test (chartExitPayoff A start₁ f z.1)
        (chartExitPayoff A start₂ f z.2) ∂μ)| ≤
      (14 * R^2) * (((walkCoinLaw d) (chartSurvival A start₁ M)).toReal +
        ((walkCoinLaw d) (chartSurvival A start₂ M)).toReal) := by
  intro μ
  let D₁ := chartSurvival A start₁ M ×ˢ (Set.univ : Set (ℕ → PortCoin d))
  let D₂ := (Set.univ : Set (ℕ → PortCoin d)) ×ˢ chartSurvival A start₂ M
  let P (z : (ℕ → PortCoin d) × (ℕ → PortCoin d)) :=
    exitScore true₁ true₂ test (chartExitPrefix A start₁ f M z.1) (chartExitPrefix A start₂ f M z.2)
  let Q (z : (ℕ → PortCoin d) × (ℕ → PortCoin d)) :=
    exitScore true₁ true₂ test (chartExitPayoff A start₁ f z.1) (chartExitPayoff A start₂ f z.2)
  have hP (z) : |P z| ≤ 7 * R^2 := exitScore_abs_le h₁ h₂ hg
    (chartExitPrefix_norm_le A start₁ f hR hf M z.1) (chartExitPrefix_norm_le A start₂ f hR hf M z.2)
  have hQ (z) : |Q z| ≤ 7 * R^2 := exitScore_abs_le h₁ h₂ hg
    (chartExitPayoff_norm_le A start₁ f hR hf z.1) (chartExitPayoff_norm_le A start₂ f hR hf z.2)
  have hPm : Integrable P μ := Integrable.of_bound
    (chartPairCutoff_measurable A start₁ start₂ f M true₁ true₂ test).aestronglyMeasurable _
    (ae_of_all _ fun z => by simpa only [Real.norm_eq_abs] using hP z)
  have hQm : Integrable Q μ := Integrable.of_bound
    (chartPairFull_measurable A start₁ start₂ f true₁ true₂ test).aestronglyMeasurable _
    (ae_of_all _ fun z => by simpa only [Real.norm_eq_abs] using hQ z)
  have hm : MeasurableSet (D₁ ∪ D₂) :=
    ((measurableSet_chartSurvival A start₁ M).prod MeasurableSet.univ).union
      (MeasurableSet.univ.prod (measurableSet_chartSurvival A start₂ M))
  have he (z : (ℕ → PortCoin d) × (ℕ → PortCoin d)) (hz : z ∉ D₁ ∪ D₂) : P z = Q z := by
    have h₁ : chartHeadSite (A.headAt start₁ z.1 M) = none :=
      not_not.mp fun h => hz (Or.inl ⟨h,Set.mem_univ _⟩)
    have h₂ : chartHeadSite (A.headAt start₂ z.2 M) = none :=
      not_not.mp fun h => hz (Or.inr ⟨Set.mem_univ _,h⟩)
    unfold P Q
    rw [chartExitPrefix_eq_of_absorbed A start₁ f M z.1 h₁,
      chartExitPrefix_eq_of_absorbed A start₂ f M z.2 h₂]
  have h := abs_integral_sub_le_of_eq_off_event μ hPm hQm hm
    (ae_of_all _ hP) (ae_of_all _ hQ) (ae_of_all _ he)
  have hb := ENNReal.toReal_mono (by finiteness : μ D₁ + μ D₂ ≠ ∞) (measure_union_le D₁ D₂)
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hb
  change _ ≤ (14 * R^2) * _
  calc
    _ ≤ (2 * (7 * R^2)) * (μ (D₁ ∪ D₂)).toReal := h
    _ ≤ (2 * (7 * R^2)) * ((μ D₁).toReal + (μ D₂).toReal) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by
      simp only [μ,D₁,D₂,Measure.prod_prod,measure_univ,mul_one,one_mul]
      ring

/-- The two-walk cutoff error after uniform ambient rooting. The
selected pairs can impose any report-local event and require both
sources to belong to the same cell, so neither source count is repeated. -/
theorem witnessedCell_pair_cutoff_le {B side : ℕ}
    (V : CutVolume d) (ω : Environment d) (core : Finset (Site d))
    (s : V.PathSigns ω) (offset₁ offset₂ : Site d) (v₁ v₂ : Port d)
    (hB : 0 < B) (hside : 0 < side) (hV : V.sites = cube d (B*side)) (M : ℕ)
    (S : Finset (witnessedCellSources (B := B) (n := side) V ω core s offset₁ v₁ ×
        witnessedCellSources (B := B) (n := side) V ω core s offset₂ v₂))
    (hroot : ∀ c ∈ S, c.1.val = c.2.val) (f : State d → ℂ)
    {R : ℝ} (hR : 0 ≤ R) (hf : ∀ x, ‖f x‖ ≤ R)
    (true₁ true₂ test : _ → ℂ)
    (h₁ : ∀ c ∈ S, ‖true₁ c‖ ≤ R) (h₂ : ∀ c ∈ S, ‖true₂ c‖ ≤ R)
    (hg : ∀ c ∈ S, ‖test c‖ ≤ R) :
    let O := V.orientationFromSigns ω core s
    let A := physicalPortWalkChart V ω core O
    let μ := (walkCoinLaw d).prod (walkCoinLaw d)
    let start₁ c := physicalArrowEnd V ω core O (witnessedCellSourceArrow V ω core s offset₁ v₁ c.1)
    let start₂ c := physicalArrowEnd V ω core O (witnessedCellSourceArrow V ω core s offset₂ v₂ c.2)
    let truncated c := ∫ z, exitScore (true₁ c) (true₂ c) (test c)
      (chartExitPrefix A (start₁ c) f M z.1) (chartExitPrefix A (start₂ c) f M z.2) ∂μ
    let full c := ∫ z, exitScore (true₁ c) (true₂ c) (test c)
      (chartExitPayoff A (start₁ c) f z.1) (chartExitPayoff A (start₂ c) f z.2) ∂μ
    |(∑ c ∈ S, (truncated c - full c)) / Fintype.card (AmbientCell d side)| ≤
      (14 * R^2) * (2 * ((4 * (d : ℝ) * (B : ℝ)^d) / (M+1))) := by
  intro O A μ start₁ start₂ truncated full
  let C₁ := witnessedCellSources (B := B) (n := side) V ω core s offset₁ v₁
  let C₂ := witnessedCellSources (B := B) (n := side) V ω core s offset₂ v₂
  let w₁ (c : C₁) := ((walkCoinLaw d)
    (chartSurvival A (physicalArrowEnd V ω core O (witnessedCellSourceArrow V ω core s offset₁ v₁ c)) M)).toReal
  let w₂ (c : C₂) := ((walkCoinLaw d)
    (chartSurvival A (physicalArrowEnd V ω core O (witnessedCellSourceArrow V ω core s offset₂ v₂ c)) M)).toReal
  let K := (4 * (d : ℝ) * (B : ℝ)^d) / (M+1)
  let N := (Fintype.card (AmbientCell d side) : ℝ)
  have hi₁ : Set.InjOn (Prod.fst : C₁ × C₂ → C₁) (S : Set (C₁ × C₂)) := by
    intro x hx y hy hxy
    exact Prod.ext hxy (Subtype.ext ((hroot x hx).symm.trans ((congrArg Subtype.val hxy).trans (hroot y hy))))
  have hi₂ : Set.InjOn (Prod.snd : C₁ × C₂ → C₂) (S : Set (C₁ × C₂)) := by
    intro x hx y hy hxy
    exact Prod.ext (Subtype.ext ((hroot x hx).trans ((congrArg Subtype.val hxy).trans (hroot y hy).symm))) hxy
  have hd₁ : (∑ c ∈ S, w₁ c.1) ≤ ∑ c : C₁, w₁ c := by
    rw [← Finset.sum_image hi₁]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => ENNReal.toReal_nonneg)
  have hd₂ : (∑ c ∈ S, w₂ c.2) ≤ ∑ c : C₂, w₂ c := by
    rw [← Finset.sum_image hi₂]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => ENNReal.toReal_nonneg)
  have ht₁ : (∑ c : C₁, w₁ c) / N ≤ K :=
    witnessedCell_coin_survival_le V ω core s offset₁ v₁ hB hside hV M
  have ht₂ : (∑ c : C₂, w₂ c) / N ≤ K :=
    witnessedCell_coin_survival_le V ω core s offset₂ v₂ hB hside hV M
  have hN : 0 ≤ N := by positivity
  change |(∑ c ∈ S, (truncated c-full c)) / N| ≤ (14 * R^2) * (2*K)
  rw [abs_div,abs_of_nonneg hN]
  calc
    _ ≤ (∑ c ∈ S, |truncated c-full c|) / N :=
      div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hN
    _ ≤ (∑ c ∈ S, (14 * R^2) * (w₁ c.1 + w₂ c.2)) / N := by
      apply div_le_div_of_nonneg_right _ hN
      exact Finset.sum_le_sum fun c hc => chartPair_integral_cutoff_le A (start₁ c) (start₂ c)
        f hR hf (true₁ c) (true₂ c) (test c) (h₁ c hc) (h₂ c hc) (hg c hc) M
    _ = (14 * R^2) * ((∑ c ∈ S, w₁ c.1) / N + (∑ c ∈ S, w₂ c.2) / N) := by
      rw [← Finset.mul_sum,Finset.sum_add_distrib,mul_div_assoc,add_div]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (add_le_add ((div_le_div_of_nonneg_right hd₁ hN).trans ht₁)
        ((div_le_div_of_nonneg_right hd₂ hN).trans ht₂)).trans_eq (by ring)

end LorentzMirror.Homogenization
