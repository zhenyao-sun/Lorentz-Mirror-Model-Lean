module

public import Lorentz.Transport.RemovalTimeStep
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace Lorentz.Transport

open Exposure Geometry ScaleParameterBudget MeasureTheory Network Network.PhysicalEnergy Filter Set
open scoped Classical ENNReal NNReal Topology

variable {q : ℝ} {hq : 0 < q ∧ q < 1} {n : ℕ → ℕ} {j : ℕ}

/-- The total physical circuit charge for the chosen finite energy law,
with groupings by diameter deferred to the band comparison. -/
noncomputable def chosenExpectedCircuitTotal (input : EnergyInput q hq n j)
    (code : Dart ↪ ℕ) (cap : ℕ) (s : ℝ) : ℝ :=
  let inside := square input.anchor (energyRadius n j)
  let sample := SquareSample.fromExposure input.sites inside input.exterior Finset.univ
    (centerDistance q hq n input.anchor j) (proximity q hq n j) (startTime q hq n j) s (alpha q hq n j)
  ∫ a, physicalCircuitTotal (inside := inside) (active := (sample a).active)
    (fill input.sites input.exterior a.1) code cap (energyGeometry q hq n input.anchor j)
    ∂finiteExposureLaw input.sites input.exterior input.tile q hq input.mass input.cap

private theorem chosenRemoval_exp_half_le_two : Real.exp ((1 : ℝ)/2) ≤ 2 := by
  have he : Real.exp ((1 : ℝ)/2)^2 = Real.exp 1 := by
    rw [pow_two, ← Real.exp_add]
    norm_num
  have hlt : Real.exp 1 < 4 := (Real.exp_one_lt_d9).trans (by norm_num)
  have ht : Real.exp ((1 : ℝ)/2)^2 ≤ (2:ℝ)^2 := he.trans_le (by norm_num; exact hlt.le)
  exact (sq_le_sq₀ (Real.exp_pos _).le (by norm_num)).mp ht

/-- The chosen graph and actual exposure law satisfy the finite
one-sided centered energy increment estimate at every fixed time.
The quadratic constant is finite and independent of the step size. -/
theorem chosenExpectedEnergy_step_le (input : EnergyInput q hq n j)
    (hanchor : input.anchor = 0) (hb : selectedMeshIndex q hq n j ≤ n j)
    (hpad : square 0 (1024*2^(n j)) ⊆ input.sites)
    (htile : ∀ (i : Center q hq n j) x, x ∈ (input.tile i).sites →
      dist (ArmCollisionSums.tileCenter input.anchor (selectedMeshIndex q hq n j) i.val).toPoint x.toPoint ≤
        mesh q hq n j)
    (hM : 1 ≤ moderate q hq n j) (hα : alpha q hq n j ≤ 1/8)
    (code : Dart ↪ ℕ) {s : ℝ} (hs : 0 ≤ s) (hstart : startTime q hq n j ≤ s) :
    let M := moderate q hq n j
    let W := chosenExpectedCircuitTotal input code (depthScoreCap M) s
    ∃ B : ℝ, 0 ≤ B ∧ ∀ h ∈ Icc (0 : ℝ) 1,
      input.expectedEnergy (s+h) - input.expectedEnergy s ≤
        (2001*h) * (4*W + (5/8 : ℝ)*(M^2)⁻¹ * (input.expectedEnergy s-1)) + B*(2001*h)^2 := by
  classical
  intro M W
  let layout := chosenRemovalLayout input htile
  let inside := square input.anchor (energyRadius n j)
  let geo := energyGeometry q hq n input.anchor j
  let g := proximity q hq n j
  let S := startTime q hq n j
  let radius := mesh q hq n j
  let r := depthSwitchRadius M
  let α := alpha q hq n j
  let D : ClockTest (Center q hq n j) := ⟨centerDistance q hq n input.anchor j,g,S,s,α,
    fun _ ↦ none,input.exterior,inside⟩
  let center (i : Center q hq n j) :=
    (ArmCollisionSums.tileCenter input.anchor (selectedMeshIndex q hq n j) i.val).toPoint
  let μ := finiteExposureLaw input.sites input.exterior input.tile q hq input.mass input.cap
  let sample (u : ℝ) := SquareSample.fromExposure input.sites inside input.exterior Finset.univ
    (centerDistance q hq n input.anchor j) g S u α
  have hm : 0 < M := zero_lt_one.trans_le hM
  have hd : 0 < radius := by unfold radius mesh; positivity
  have hg : ∀ u : ℝ, 0 ≤ g u := proximity_nonneg q hq n hm
  have hweak : 0 < geo.weak := by change 0 < (M^2)⁻¹; positivity
  have ha : 0 ≤ α := alpha_nonneg q hq n j
  have hmono : Monotone g := proximity_mono q hq n hm
  have hlayout : layout.sites = input.sites :=
    chosenRemovalLayout_sites input htile (chosenEnergy_tile_subset_sites input hanchor hb hpad htile)
  obtain ⟨B,hB,hStep⟩ :=
    finiteExposure_centered_time_step layout input.sites hlayout input.exterior inside D center radius
      rfl (chosenCenterDistance_eq_dist input.anchor) (by unfold radius mesh; exact one_le_pow₀ (by norm_num))
      (fun i k h ↦ chosenCenter_spacing input.anchor h) htile hstart hs hmono (fun _ _ ↦ hg _) ha hα
      geo hweak code r q hq input.mass input.cap
  have hclock : μ.map (fun a ↦ a.2.2) = clockLaw (Center q hq n j) :=
    finiteExposureLaw_clock_marginal input.sites input.exterior input.tile q hq input.mass input.cap
  let : IsProbabilityMeasure (μ.map (fun a ↦ a.2.2)) := by rw [hclock]; infer_instance
  let : IsProbabilityMeasure μ :=
    Measure.isProbabilityMeasure_of_map (f := fun a ↦ a.2.2)
      (measurable_snd.comp measurable_snd).aemeasurable
  have hSample (u : ℝ) (hu : S ≤ u) : Measurable (sample u) :=
    SquareSample.measurable_fromExposure _ _ _ _ _ _ _ _ _ hu hmono (hg u) ha
  have hMeas (u : ℝ) (hu : S ≤ u) :
      Integrable (fun a ↦ (sample u a).fullEnergy geo input.exterior) μ := by
    have h := SquareSample.integrable (μ := μ.map (sample u)) (SquareSample.fullEnergy geo input.exterior)
    exact h.comp_measurable (hSample u hu)
  have hE (u : ℝ) (hu : S ≤ u) :
      input.expectedEnergy u = ∫ a, (sample u a).fullEnergy geo input.exterior ∂μ :=
    integral_map (hSample u hu).aemeasurable (SquareSample.integrable
      (μ := μ.map (sample u)) (SquareSample.fullEnergy geo input.exterior)).aestronglyMeasurable
  have hEone : (∫ a, (sample s a).fullEnergy geo input.exterior - 1 ∂μ) =
      input.expectedEnergy s - 1 := by
    rw [integral_sub (hMeas s hstart) (integrable_const _),← hE s hstart]
    simp
  refine ⟨B,hB,?_⟩
  intro h hh
  have hGrow : ∀ u ∈ Icc s (s+h), g u ≤ g s * Real.exp ((u-s)/2) := by
    intro u hu
    exact proximityThreshold_growth hd.le hm hu.1
  have hShort : g (s+h) ≤ 2*g s := by
    calc
      _ ≤ g s * Real.exp ((s+h-s)/2) := hGrow _ ⟨by linarith only [hh.1],le_rfl⟩
      _ ≤ g s * 2 := mul_le_mul_of_nonneg_left
        ((Real.exp_le_exp.mpr (by linarith only [hh.2])).trans chosenRemoval_exp_half_le_two) (hg s)
      _ = _ := by ring
  have hBound := hStep h hh.1 hShort hGrow
  change (∫ a, (sample (s+h) a).fullEnergy geo input.exterior - (sample s a).fullEnergy geo input.exterior ∂μ) ≤
    (2001*h) * (4*W + 2*((1 / 8 : ℝ) * (1 / 3 : ℝ)^r + 3 / 16 * geo.weak) *
      (∫ a, (sample s a).fullEnergy geo input.exterior-1 ∂μ)) + B*(2001*h)^2 at hBound
  have hstart' : S ≤ s+h := hstart.trans (by linarith only [hh.1])
  rw [integral_sub (hMeas _ hstart') (hMeas _ hstart),← hE _ hstart',← hE _ hstart,hEone] at hBound
  apply hBound.trans
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) hh.1)
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr (input.one_le_expectedEnergy hm hstart))
  have hR := depthSwitchRadius_residual_le hM
  change 2*((1 / 8 : ℝ) * (1 / 3 : ℝ)^r + 3 / 16 * (M^2)⁻¹) ≤ (5/8 : ℝ)*(M^2)⁻¹
  linarith only [hR]


private theorem deriv_le_of_quadratic_step {f : ℝ → ℝ} {s A B : ℝ}
    (hDiff : DifferentiableAt ℝ f s)
    (hstep : ∀ h ∈ Icc (0 : ℝ) 1, f (s+h)-f s ≤ A*h+B*h^2) :
    deriv f s ≤ A := by
  have hslope := hDiff.hasDerivAt.tendsto_slope_zero_right
  simp only [smul_eq_mul] at hslope
  have hlim : Tendsto (fun h : ℝ ↦ A+B*h) (𝓝[>] 0) (𝓝 A) := by
    have hel : Tendsto (fun h : ℝ ↦ h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [mul_zero,add_zero] using (tendsto_const_nhds.add (hel.const_mul B) :
      Tendsto (fun h : ℝ ↦ A+B*h) (𝓝[>] 0) (𝓝 (A+B*0)))
  apply le_of_tendsto_of_tendsto hslope hlim
  have hnear : ∀ᶠ h : ℝ in 𝓝[>] 0, h < 1 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [self_mem_nhdsWithin, hnear] with h hp h1
  have hp' : 0 < h := hp
  have he := hstep h ⟨hp'.le,h1.le⟩
  change h⁻¹ * (f (s+h)-f s) ≤ A+B*h
  rw [← div_eq_inv_mul]
  apply (div_le_iff₀ hp').mpr
  exact he.trans_eq (by ring)

set_option maxHeartbeats 650000 in
/-- The centered logarithmic-energy derivative bound for the actual
chosen finite exposure law, before estimating its physical circuit
charge by the diameter band. -/
theorem chosenExpectedEnergy_log_deriv_ae_le (input : EnergyInput q hq n j)
    (hanchor : input.anchor = 0) (hb : selectedMeshIndex q hq n j ≤ n j)
    (hpad : square 0 (1024*2^(n j)) ⊆ input.sites)
    (htile : ∀ (i : Center q hq n j) x, x ∈ (input.tile i).sites →
      dist (ArmCollisionSums.tileCenter input.anchor (selectedMeshIndex q hq n j) i.val).toPoint x.toPoint ≤
        mesh q hq n j)
    (hM : 1 ≤ moderate q hq n j) (hα : alpha q hq n j ≤ 1/8)
    (code : Dart ↪ ℕ) (hStart : 0 ≤ startTime q hq n j) :
    let M := moderate q hq n j
    ∀ᵐ s : ℝ ∂volume, startTime q hq n j < s →
      deriv (fun t ↦ Real.log (input.expectedEnergy t)) s ≤
        8004 * ((M^2)⁻¹ + chosenExpectedCircuitTotal input code (depthScoreCap M) s / input.expectedEnergy s) := by
  intro M
  let S := startTime q hq n j
  let geo := energyGeometry q hq n input.anchor j
  let B := physicalEnergyAbsBound (inside := square input.anchor (energyRadius n j)) geo input.exterior
  let C := 4002 * (Fintype.card (Center q hq n j) : ℝ) * B
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let K : ℝ≥0 := ⟨C,by unfold C; positivity⟩
  have hm : 0 < M := zero_lt_one.trans_le hM
  have hLip : LipschitzOnWith K input.expectedEnergy (Ici S) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro s hs t ht
    change S ≤ s at hs
    change S ≤ t at ht
    rw [Real.dist_eq,Real.dist_eq]
    rcases le_total s t with hst | hts
    · rw [abs_sub_comm (input.expectedEnergy s),abs_sub_comm s,abs_of_nonneg (sub_nonneg.mpr hst)]
      exact chosenEnergy_expectedEnergy_abs_sub_le input hm (hStart.trans hs) hs hst
    · rw [abs_of_nonneg (sub_nonneg.mpr hts)]
      exact chosenEnergy_expectedEnergy_abs_sub_le input hm (hStart.trans ht) ht hts
  filter_upwards [hLip.ae_differentiableWithinAt_of_mem (μ := volume)] with s hDiff hs
  have hDifferentiable := (hDiff hs.le).differentiableAt (Ici_mem_nhds hs)
  let G := input.expectedEnergy s
  let W := chosenExpectedCircuitTotal input code (depthScoreCap M) s
  have hG : 1 ≤ G := input.one_le_expectedEnergy hm hs.le
  have hG₀ : 0 < G := zero_lt_one.trans_le hG
  obtain ⟨R,_,hStep⟩ := chosenExpectedEnergy_step_le input hanchor hb hpad htile hM hα code
    (hStart.trans hs.le) hs.le
  have hder := deriv_le_of_quadratic_step hDifferentiable
    (A := 2001 * (4*W + (5/8 : ℝ)*(M^2)⁻¹*(G-1))) (B := R*(2001 : ℝ)^2) (by
      intro h hh
      have he := hStep h hh
      exact he.trans_eq (by change
        2001*h*(4*W+(5/8 : ℝ)*(M^2)⁻¹*(G-1)) + R*(2001*h)^2 = _; ring))
  have hlog : deriv (fun t ↦ Real.log (input.expectedEnergy t)) s =
      deriv input.expectedEnergy s / G := by
    exact (hDifferentiable.hasDerivAt.log hG₀.ne').deriv
  rw [hlog]
  apply (div_le_iff₀ hG₀).mpr
  refine hder.trans ?_
  have hsmall : (5/8 : ℝ)*(M^2)⁻¹*(G-1) ≤ 4*(M^2)⁻¹*G := by
    calc
      _ ≤ (5/8 : ℝ)*(M^2)⁻¹*G := mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) hG₀.le
  have h : 2001 * (4*W + (5/8 : ℝ)*(M^2)⁻¹*(G-1)) ≤ 2001 * (4*W + 4*(M^2)⁻¹*G) :=
    mul_le_mul_of_nonneg_left (add_le_add le_rfl hsmall) (by norm_num)
  refine h.trans_eq ?_
  change 2001*(4*W + 4*(M^2)⁻¹*G) = 8004*((M^2)⁻¹+W/G)*G
  field_simp
  <;> ring

end Lorentz.Transport
