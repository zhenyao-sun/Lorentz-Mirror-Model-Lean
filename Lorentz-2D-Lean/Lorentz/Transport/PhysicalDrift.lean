module

public import Lorentz.Transport.InsertionLaw
public import Lorentz.ScaleParameterEnergy

@[expose] public section

namespace Lorentz.Transport

open MeasureTheory ScaleParameterBudget Exposure Network.PhysicalEnergy
open scoped ENNReal NNReal

/-- Energy records can change only if a nominal active center is removed.
The physical pairing configuration and all nominations are held fixed. -/
theorem squareSample_eq_of_no_removal {ι : Type*} [Fintype ι]
    (sites inside : Finset Vertex) (exterior : Config) (window : Finset ι)
    (distance : ι → ι → ℝ) (g : ℝ → ℝ) (S s t α : ℝ) (hst : s ≤ t)
    (hmono : Monotone g) (hα : 0 ≤ α) (o : ExposureOutcome ι sites)
    (hno : o.2.2 ∉ anyClockRemoval
      {distance := distance, threshold := g, start := S, time := s, alpha := α,
        nomination := o.2.1, field := fill sites exterior o.1, inside := ↑inside} (t - s)) :
    SquareSample.fromExposure sites inside exterior window distance g S s α o =
      SquareSample.fromExposure sites inside exterior window distance g S t α o := by
  classical
  let D : ClockTest ι := ⟨distance, g, S, s, α, o.2.1, fill sites exterior o.1, inside⟩
  change o.2.2 ∉ anyClockRemoval D (t - s) at hno
  simp only [anyClockRemoval, Set.mem_ofPred_eq] at hno
  have ht : D.time + (t - s) = t := by change s + (t - s) = t; ring
  have ha (i : ι) :
      SampledActive (fun v => o.2.2 (.inl v)) distance g (fun v => o.2.2 (.inr v))
        S s α o.2.1 (fill sites exterior o.1) inside i ↔
      SampledActive (fun v => o.2.2 (.inl v)) distance g (fun v => o.2.2 (.inr v))
        S t α o.2.1 (fill sites exterior o.1) inside i := by
    change D.active _ _ i ↔ (D.atTime t).active _ _ i
    constructor
    · intro h
      by_contra hn
      exact hno ⟨i, h, by rwa [ht]⟩
    · rintro ⟨hel, v, hv, hnom, hret⟩
      refine ⟨eligible_of_eligible_later _ _ _ _ _ hst hel, v, hv, hnom, fun he => hret ?_⟩
      apply he.mono Set.Subset.rfl
      intro trace htrace e he f hf a ha b hb
      exact (htrace e he f hf a ha b hb).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hmono hst) (Real.exp_pos _).le) hα)
  unfold SquareSample.fromExposure sampledActiveVertices
  simp only [ha]

/-- A deterministic bound on the absolute value of the physical energy
on the finite set of square records. -/
noncomputable def physicalEnergyAbsBound {inside : Finset Vertex} (geo : Geometry) (exterior : Config) : ℝ :=
  ∑ a : SquareSample inside, |a.fullEnergy geo exterior|

private theorem fullEnergy_abs_le_bound {inside : Finset Vertex} (geo : Geometry) (exterior : Config)
    (a : SquareSample inside) : |a.fullEnergy geo exterior| ≤ physicalEnergyAbsBound (inside := inside) geo exterior :=
  Finset.single_le_sum (fun v _ => abs_nonneg (SquareSample.fullEnergy geo exterior v)) (Finset.mem_univ a)

/-- The exact finite-law expected energy function has a deterministic
Lipschitz constant in time. This uses the uniform removal intensity and
applies before the centered drift comparison. -/
theorem chosenEnergy_expectedEnergy_abs_sub_le {q : ℝ} {hq : 0 < q ∧ q < 1} {n : ℕ → ℕ} {j : ℕ}
    (input : EnergyInput q hq n j) {s t : ℝ} (hM : 0 < moderate q hq n j)
    (hs : 0 ≤ s) (hstart : startTime q hq n j ≤ s) (hst : s ≤ t) :
    |input.expectedEnergy t - input.expectedEnergy s| ≤
      (4002 * (Fintype.card (Center q hq n j) : ℝ) *
        physicalEnergyAbsBound (inside := square input.anchor (energyRadius n j))
          (energyGeometry q hq n input.anchor j) input.exterior) * (t - s) := by
  classical
  let geo := energyGeometry q hq n input.anchor j
  let inside := square input.anchor (energyRadius n j)
  let window : Finset (Center q hq n j) := Finset.univ
  let distance := centerDistance q hq n input.anchor j
  let g := proximity q hq n j
  let S := startTime q hq n j
  let α := alpha q hq n j
  let sample (u : ℝ) := SquareSample.fromExposure input.sites inside input.exterior window distance g S u α
  let law := finiteExposureLaw input.sites input.exterior input.tile q hq input.mass input.cap
  let val := SquareSample.fullEnergy (inside := inside) geo input.exterior
  let B := physicalEnergyAbsBound (inside := inside) geo input.exterior
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hmono : Monotone g := proximity_mono q hq n hM
  have hα : 0 ≤ α := alpha_nonneg q hq n j
  have hmeas (u : ℝ) (hu : S ≤ u) : Measurable (sample u) :=
    SquareSample.measurable_fromExposure _ _ _ _ _ _ _ _ _ hu hmono (proximity_nonneg q hq n hM u) hα
  let clocks := fun o : ExposureOutcome (Center q hq n j) input.sites => o.2.2
  have hclocks : law.map clocks = clockLaw (Center q hq n j) :=
    finiteExposureLaw_clock_marginal input.sites input.exterior input.tile q hq input.mass input.cap
  have : IsProbabilityMeasure (law.map clocks) := by rw [hclocks]; infer_instance
  have : IsProbabilityMeasure law := Measure.isProbabilityMeasure_of_map (f := clocks)
    (measurable_snd.comp measurable_snd).aemeasurable
  have hv (u : ℝ) (hu : S ≤ u) : Integrable val (law.map (sample u)) := SquareSample.integrable val
  have hi (u : ℝ) (hu : S ≤ u) : Integrable (val ∘ sample u) law :=
    (hv u hu).comp_measurable (hmeas u hu)
  have he (u : ℝ) (hu : S ≤ u) : input.expectedEnergy u = ∫ o, val (sample u o) ∂law :=
    integral_map (hmeas u hu).aemeasurable (hv u hu).aestronglyMeasurable
  let E := {o : ExposureOutcome (Center q hq n j) input.sites | sample t o ≠ sample s o}
  have hE : MeasurableSet E := (measurableSet_eq_fun (hmeas t (hstart.trans hst)) (hmeas s hstart)).compl
  let D : ClockTest (Center q hq n j) := ⟨distance, g, S, s, α, fun _ => none, input.exterior, inside⟩
  have hsub : E ⊆ {o | o.2.2 ∈ anyClockRemoval
      {D with field := fill input.sites input.exterior o.1, nomination := o.2.1} (t - s)} := by
    intro o ho
    by_contra hn
    exact ho (squareSample_eq_of_no_removal _ _ _ _ _ _ _ _ _ _ hst hmono hα o hn).symm
  have hprob := (measure_mono hsub).trans
    (finiteExposureLaw_anyClockRemoval_le input.sites input.exterior input.tile q hq input.mass input.cap
      D (sub_nonneg.mpr hst) hs hstart hmono (fun u _ => proximity_nonneg q hq n hM u) hα
      (fun u hu => proximityThreshold_growth (by unfold mesh; positivity) hM hu.1))
  have htime : 0 ≤ 2001 * (t - s) := mul_nonneg (by norm_num) (sub_nonneg.mpr hst)
  have hprob' : law.real E ≤ (Fintype.card (Center q hq n j) : ℝ) * (2001 * (t - s)) := by
    simp only [Measure.real]
    have hz : ((Fintype.card (Center q hq n j) : ℝ≥0∞) * ENNReal.ofReal (2001 * (t - s))) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
    have hh := ENNReal.toReal_mono hz hprob
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal htime] using hh
  have hm (o : ExposureOutcome (Center q hq n j) input.sites) :
      ‖val (sample t o) - val (sample s o)‖ ≤ E.indicator (fun _ => 2 * B) o := by
    by_cases ho : o ∈ E
    · rw [Set.indicator_of_mem ho, Real.norm_eq_abs]
      have h₁ := fullEnergy_abs_le_bound geo input.exterior (sample t o)
      have h₂ := fullEnergy_abs_le_bound geo input.exterior (sample s o)
      exact (abs_sub _ _).trans (by linarith only [h₁, h₂])
    · have hsame : sample t o = sample s o := not_not.mp ho
      simp [Set.indicator_of_notMem ho, hsame]
  rw [he t (hstart.trans hst), he s hstart]
  change |(∫ o, (val ∘ sample t) o ∂law) - (∫ o, (val ∘ sample s) o ∂law)| ≤ _
  rw [← integral_sub (hi t (hstart.trans hst)) (hi s hstart)]
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ∫ o, ‖val (sample t o) - val (sample s o)‖ ∂law := norm_integral_le_integral_norm _
    _ ≤ ∫ o, E.indicator (fun _ => 2 * B) o ∂law :=
      integral_mono (((hi t (hstart.trans hst)).sub (hi s hstart)).norm)
        ((integrable_const _).indicator hE) hm
    _ = law.real E * (2 * B) := by rw [integral_indicator hE, setIntegral_const, smul_eq_mul]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right hprob' (by positivity : 0 ≤ 2 * B)
      convert h using 1
      ring

private theorem abs_log_sub_log_le_abs_sub {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    |Real.log x - Real.log y| ≤ |x - y| := by
  wlog hxy : y ≤ x generalizing x y
  · rw [abs_sub_comm (Real.log x), abs_sub_comm x]
    exact this hy hx (le_of_not_ge hxy)
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hy₀ : 0 < y := zero_lt_one.trans_le hy
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hy₀ hxy)), abs_of_nonneg (sub_nonneg.mpr hxy),
    ← Real.log_div hx₀.ne' hy₀.ne']
  calc
    _ ≤ x / y - 1 := Real.log_le_sub_one_of_pos (div_pos hx₀ hy₀)
    _ = (x - y) / y := by rw [sub_div, div_self hy₀.ne']
    _ ≤ _ := div_le_self (sub_nonneg.mpr hxy) hy

/-- The log of the actual expected energy is absolutely continuous on the
selected time interval. The finite bound holds before any use of the
centered drift, so the integrated drift theorem has its required regularity. -/
theorem chosenEnergy_log_absolutelyContinuous {q : ℝ} {hq : 0 < q ∧ q < 1} {n : ℕ → ℕ} {j : ℕ}
    (input : EnergyInput q hq n j) (hM : 0 < moderate q hq n j)
    (hS : 0 ≤ startTime q hq n j) (hST : startTime q hq n j ≤ endTime q hq n j) :
    AbsolutelyContinuousOnInterval (fun t => Real.log (input.expectedEnergy t))
      (startTime q hq n j) (endTime q hq n j) := by
  let B := physicalEnergyAbsBound (inside := square input.anchor (energyRadius n j))
    (energyGeometry q hq n input.anchor j) input.exterior
  let C := 4002 * (Fintype.card (Center q hq n j) : ℝ) * B
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let K : ℝ≥0 := ⟨C, by unfold C; positivity⟩
  apply LipschitzOnWith.absolutelyContinuousOnInterval (K := K)
  rw [lipschitzOnWith_iff_dist_le_mul, Set.uIcc_of_le hST]
  intro s hs t ht
  have hregular : |input.expectedEnergy s - input.expectedEnergy t| ≤ C * |s - t| := by
    rcases le_total s t with hst | hts
    · rw [abs_sub_comm (input.expectedEnergy s), abs_sub_comm s, abs_of_nonneg (sub_nonneg.mpr hst)]
      exact chosenEnergy_expectedEnergy_abs_sub_le input hM (hS.trans hs.1) hs.1 hst
    · rw [abs_of_nonneg (sub_nonneg.mpr hts)]
      exact chosenEnergy_expectedEnergy_abs_sub_le input hM (hS.trans ht.1) ht.1 hts
  simp only [Real.dist_eq]
  exact (abs_log_sub_log_le_abs_sub (input.one_le_expectedEnergy hM hs.1)
    (input.one_le_expectedEnergy hM ht.1)).trans hregular

end Lorentz.Transport
