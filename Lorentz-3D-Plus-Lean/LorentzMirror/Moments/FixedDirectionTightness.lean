import LorentzMirror.Moments.PhysicalPathTightness

namespace LorentzMirror.Moments

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

variable {d : ℕ}

noncomputable section

def fixedRootEmbedding (hd : 0 < d) (ω : Environment d) : CenteredState d :=
  (ω, (root hd).2)

theorem measurable_fixedRootEmbedding (hd : 0 < d) :
    Measurable (fixedRootEmbedding hd) := measurable_id.prodMk measurable_const


/-- A positive fixed-root escape probability supplies the stationary
escape mass used in the two-cut normalization. -/
theorem stationaryEscape_probability_pos (p : ℝ) (hd : 0 < d)
    (hA : environmentLaw d p (escapeEvent hd) ≠ 0) :
    0 < (stationaryLaw d p).real (centeredEscape d) := by
  letI := uniformPort_isProbability hd
  let v := (root hd).2
  have hsub : escapeEvent hd ×ˢ {v} ⊆ centeredEscape d := by
    rintro ⟨ω,w⟩ ⟨hω,hw⟩
    have hh : w = v := hw
    subst w
    exact hω
  have h := measure_mono (μ := stationaryLaw d p) hsub
  change (environmentLaw d p).prod (uniformPort d) (escapeEvent hd ×ˢ {v}) ≤ _ at h
  rw [Measure.prod_prod] at h
  have hv : uniformPort d {v} ≠ 0 := by
    rw [uniformPort, Measure.uniformOfFinset_apply_singleton, if_pos (Finset.mem_univ _)]
    exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  have hpos := lt_of_lt_of_le (pos_iff_ne_zero.mpr (mul_ne_zero hA hv)) h
  haveI : IsFiniteMeasure (stationaryLaw d p) := by unfold stationaryLaw; infer_instance
  exact ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)

/-- The fixed-direction escaped law is the normalized direction slice
of the stationary escaped law. Its finite domination constant suffices
for transferring tightness. -/
theorem fixedRoot_measure_le (p : ℝ) (hd : 0 < d)
    (hθ : 0 < (stationaryLaw d p).real (centeredEscape d))
    (hA : environmentLaw d p (escapeEvent hd) ≠ 0) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧
      (escapeLaw p hd).map (fixedRootEmbedding hd) ≤ c • stationaryEscapeLaw d p := by
  letI := uniformPort_isProbability hd
  let μ := stationaryLaw d p
  let μ₀ := environmentLaw d p
  let A := centeredEscape d
  let A₀ := escapeEvent hd
  let v := (root hd).2
  let P := (Fintype.card (Port d) : ℝ≥0∞)
  let c := P * μ A * (μ₀ A₀)⁻¹
  have hP : P ≠ 0 := by dsimp [P]; simp [Fintype.card_prod, hd.ne']
  have hP' : P ≠ ∞ := ENNReal.natCast_ne_top _
  have hμ : μ A ≠ 0 := by intro h; simp [measureReal_def, μ, A, h] at hθ
  letI : IsFiniteMeasure μ := by unfold μ stationaryLaw; infer_instance
  have hμ' : μ A ≠ ∞ := measure_ne_top _ _
  have hA' : μ₀ A₀ ≠ ∞ := measure_ne_top _ _
  have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero hP hμ)
    (ENNReal.inv_ne_zero.mpr hA')
  have hc' : c ≠ ∞ := ENNReal.mul_ne_top (ENNReal.mul_ne_top hP' hμ')
    (ENNReal.inv_ne_top.mpr hA)
  refine ⟨c,hc,hc',?_⟩
  apply Measure.le_iff.mpr
  intro S hS
  let T := A₀ ∩ fixedRootEmbedding hd ⁻¹' S
  have hT : MeasurableSet T :=
    (measurableSet_escapeEvent hd).inter (measurable_fixedRootEmbedding hd hS)
  have hsub : T ×ˢ {v} ⊆ A ∩ S := by
    rintro ⟨ω,w⟩ ⟨⟨hω, hw⟩, hv⟩
    have hv' : w = v := hv
    subst w
    exact ⟨hω,hw⟩
  have hrect : μ₀ T * P⁻¹ ≤ μ (A ∩ S) := by
    have he : uniformPort d {v} = P⁻¹ := by
      simp [uniformPort, P]
    have h := measure_mono (μ := μ) hsub
    change (μ₀.prod (uniformPort d)) (T ×ˢ {v}) ≤ _ at h
    rwa [Measure.prod_prod,he] at h
  have hright : c * (μ A)⁻¹ = P * (μ₀ A₀)⁻¹ := by
    dsimp [c]
    calc
      _ = P * (μ₀ A₀)⁻¹ * (μ A * (μ A)⁻¹) := by ac_rfl
      _ = _ := by rw [ENNReal.mul_inv_cancel hμ hμ', mul_one]
  rw [Measure.map_apply (measurable_fixedRootEmbedding hd) hS,
    Measure.smul_apply, smul_eq_mul, escapeLaw, stationaryEscapeLaw,
    cond_apply' (measurable_fixedRootEmbedding hd hS), cond_apply' hS]
  change (μ₀ A₀)⁻¹ * μ₀ T ≤ c * ((μ A)⁻¹ * μ (A ∩ S))
  rw [← mul_assoc,hright]
  calc
    _ = (P * (μ₀ A₀)⁻¹) * (μ₀ T * P⁻¹) := by
      symm
      calc
        _ = (μ₀ A₀)⁻¹ * μ₀ T * (P * P⁻¹) := by ac_rfl
        _ = _ := by rw [ENNReal.mul_inv_cancel hP hP', mul_one]
    _ ≤ _ := by gcongr

theorem centeredInterpolatedPath_fixedRoot (p : ℝ) (n : ℕ) (hd : 0 < d)
    (ω : Environment d) :
    centeredInterpolatedPath p n (fixedRootEmbedding hd ω) = interpolatedPath p hd n ω := rfl

/-- The slice domination holds after every fixed interpolation map. -/
theorem fixedRoot_pathLaw_le (p : ℝ) (hd : 0 < d)
    (hθ : 0 < (stationaryLaw d p).real (centeredEscape d))
    (hA : environmentLaw d p (escapeEvent hd) ≠ 0) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧ ∀ n : ℕ,
      (escapeLaw p hd).map (interpolatedPath p hd n) ≤
        c • (stationaryEscapeLaw d p).map (centeredInterpolatedPath p n) := by
  obtain ⟨c,hc,hc',hdom⟩ := fixedRoot_measure_le p hd hθ hA
  refine ⟨c,hc,hc',?_⟩
  intro n
  have hm := measurable_centeredInterpolatedPath (d := d) p n
  have h := Measure.map_mono (f := centeredInterpolatedPath p n) hdom hm
  rw [Measure.map_smul c hm.aemeasurable, Measure.map_map hm (measurable_fixedRootEmbedding hd)] at h
  have he : centeredInterpolatedPath p n ∘ fixedRootEmbedding hd = interpolatedPath p hd n := by
    funext ω
    exact centeredInterpolatedPath_fixedRoot p n hd ω
  rwa [he] at h

/-- Tightness for the fixed initial direction in the diffusion
statement, conditional on (M) and the positive escape mass. -/
theorem tight_interpolatedPath_of_uniformCutMoment {B b : ℕ}
    (hB : 0 < B) (hb : 1 < b) (p : ℝ) (hp : 0 < p) (hp₁ : p ≤ 1) (hd : 0 < d)
    (hθ : 0 < (stationaryLaw d p).real (centeredEscape d))
    (hA : environmentLaw d p (escapeEvent hd) ≠ 0)
    (hM : UniformCutMomentEstimate d B b p) :
    IsTightMeasureSet
      { μ : Measure (Path d) | ∃ n : ℕ, 0 < n ∧
        μ = (escapeLaw p hd).map (interpolatedPath p hd n) } := by
  obtain ⟨c,hc,hc',hdom⟩ := fixedRoot_pathLaw_le p hd hθ hA
  have ht := tight_centeredInterpolatedPath_of_uniformCutMoment hB hb p hp hp₁ hd hθ hM
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at ht ⊢
  intro ε hε
  have hε' : 0 < ε/c := ENNReal.div_pos hε.ne' hc'
  obtain ⟨K,hK,hbound⟩ := ht (ε/c) hε'
  refine ⟨K,hK,?_⟩
  rintro μ ⟨n,hn,rfl⟩
  refine ((hdom n) Kᶜ).trans ?_
  rw [Measure.smul_apply,smul_eq_mul]
  calc
    _ ≤ c * (ε/c) := by
      gcongr
      exact hbound _ ⟨n,hn,rfl⟩
    _ = ε := by rw [mul_comm, ENNReal.div_mul_cancel hc hc']

end
end LorentzMirror.Moments
