import LorentzMirror.Homogenization.SpatialAnchorValue
import LorentzMirror.Homogenization.SpatialSlotRepresentation
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.Sequences

open Filter MeasureTheory Set
open scoped Classical ENNReal Topology

namespace LorentzMirror.Homogenization

variable {d b B : ℕ} [NeZero b] [NeZero B]

private theorem unit_bound_of_weak_L2 {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsFiniteMeasure ν] (u : ℕ → Lp ℂ 2 ν) (h : Lp ℂ 2 ν)
    (hu : ∀ n, ∀ᵐ x ∂ν, ‖u n x‖ ≤ 1)
    (hlim : ∀ g : Lp ℂ 2 ν, Tendsto (fun n => inner ℂ (u n) g) atTop (𝓝 (inner ℂ h g))) :
    ∀ᵐ x ∂ν, ‖h x‖ ≤ 1 := by
  let S := {x : X | 1 < ‖h x‖}
  have hS : MeasurableSet S := measurableSet_lt measurable_const (Lp.stronglyMeasurable h).measurable.norm
  let f := S.indicator (h : X → ℂ)
  have hf : MemLp f 2 ν := (Lp.memLp h).indicator hS.nullMeasurableSet
  let g := hf.toLp f
  have hg : ∀ᵐ x ∂ν, g x = f x := MemLp.coeFn_toLp hf
  have hg₁ : Integrable (fun x => ‖g x‖) ν :=
    (memLp_one_iff_integrable.mp ((Lp.memLp g).mono_exponent (by norm_num))).norm
  have hrepr (a : Lp ℂ 2 ν) :
      (inner ℂ a g).re = ∫ x, (inner ℂ (a x) (g x)).re ∂ν := by
    rw [L2.inner_def]
    exact (Complex.reCLM.integral_comp_comm (L2.integrable_inner (𝕜 := ℂ) a g)).symm
  have hint (a : Lp ℂ 2 ν) : Integrable (fun x => (inner ℂ (a x) (g x)).re) ν :=
    Complex.reCLM.integrable_comp (L2.integrable_inner (𝕜 := ℂ) a g)
  have hupper (n : ℕ) : (inner ℂ (u n) g).re ≤ ∫ x, ‖g x‖ ∂ν := by
    rw [hrepr]
    apply integral_mono_ae (hint _) hg₁
    filter_upwards [hu n] with x hx
    refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    exact mul_le_of_le_one_left (norm_nonneg _) hx
  have hle : (inner ℂ h g).re ≤ ∫ x, ‖g x‖ ∂ν :=
    le_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp (hlim g))
      (Eventually.of_forall hupper)
  let D x := (inner ℂ (h x) (g x)).re - ‖g x‖
  have hnonneg : 0 ≤ᵐ[ν] D := by
    filter_upwards [hg] with x hx
    change 0 ≤ (inner ℂ (h x) (g x)).re - ‖g x‖
    rw [hx]
    by_cases hmem : x ∈ S
    · simp only [f, indicator_of_mem hmem, show ∀ y : ℂ, (inner ℂ y y).re = ‖y‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ)]
      change 1 < ‖h x‖ at hmem
      nlinarith [mul_nonneg (norm_nonneg (h x)) (sub_nonneg.mpr hmem.le)]
    · simp [f, indicator_of_notMem hmem]
  have hD : ∫ x, D x ∂ν = 0 := by
    apply le_antisymm _ (integral_nonneg_of_ae hnonneg)
    rw [integral_sub (hint h) hg₁, ← hrepr h]
    exact sub_nonpos.mpr hle
  have hz := (integral_eq_zero_iff_of_nonneg_ae hnonneg ((hint h).sub hg₁)).mp hD
  filter_upwards [hz,hg] with x hx hxg
  by_contra! hb
  have hmem : x ∈ S := hb
  change (inner ℂ (h x) (g x)).re - ‖g x‖ = 0 at hx
  rw [hxg] at hx
  simp only [f, indicator_of_mem hmem] at hx
  rw [show (inner ℂ (h x) (h x)).re = ‖h x‖ ^ 2 from
    inner_self_eq_norm_sq (𝕜 := ℂ) (h x)] at hx
  nlinarith [mul_pos (zero_lt_one.trans hb) (sub_pos.mpr hb)]

/-- The actual piecewise-constant anchor expectation fields, restricted
to a finite measure on physical space, admit one subsequence for all
square-integrable spatial tests. The bound is uniform in the rates and
the choice of the common random multiplier. -/
theorem spatialAnchorExpectation_subsequence (L M K slope : ℝ) (rank : State d → ℕ)
    (ν : Measure (Space d)) [IsFiniteMeasure ν]
    (μ : ℕ → Measure (RootedSignedSample b d)) [∀ n, IsProbabilityMeasure (μ n)]
    (σ : ℕ → ℝ) (f : ℕ → State d → ℂ) (p : Port d) (Z : ℕ → RootedSignedSample b d → ℂ)
    (hZ : ∀ n z, ‖Z n z‖ ≤ 1) (hf : ∀ n a, ‖f n a‖ ≤ 1) :
    ∃ (r : ℕ → ℕ) (h : Lp ℂ 2 ν) (z₀ : ℂ), StrictMono r ∧ (∀ᵐ x ∂ν, ‖h x‖ ≤ 1) ∧
      ‖z₀‖ ≤ 1 ∧ Tendsto (fun n => ∫ z, Z (r n) z ∂μ (r n)) atTop (𝓝 z₀) ∧
      ∀ g : Lp ℂ 2 ν, Tendsto (fun n => ∫ x,
        star (spatialAnchorExpectation (B := B) L M K slope rank (μ (r n)) (f (r n)) p
          (σ (r n)) (Z (r n)) x) * g x ∂ν) atTop (𝓝 (inner ℂ h g)) := by
  let F n := spatialAnchorExpectation (B := B) L M K slope rank (μ n) (f n) p (σ n) (Z n)
  have hm (n : ℕ) : MemLp (F n) 2 ν :=
    MemLp.of_bound (measurable_spatialAnchorExpectation (B := B) L M K slope rank (μ n)
      (f n) p (σ n) (Z n)).aestronglyMeasurable 1
      (Eventually.of_forall (norm_spatialAnchorExpectation_le (B := B) L M K slope rank
        (μ n) (f n) p (σ n) (Z n) (hZ n) (hf n)))
  let U n := (hm n).toLp (F n)
  have hB (n : ℕ) : ‖U n‖ ≤ ((measureUnivNNReal ν) ^ ((2 : ℝ≥0∞).toReal⁻¹) : ℝ) := by
    simpa only [mul_one] using Lp.norm_le_of_ae_bound (f := U n) zero_le_one
      (by
        filter_upwards [MemLp.coeFn_toLp (hm n)] with x hx
        rw [hx]
        exact norm_spatialAnchorExpectation_le (B := B) L M K slope rank
          (μ n) (f n) p (σ n) (Z n) (hZ n) (hf n) x)
  let _ : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  obtain ⟨r,h,hr,_,hh⟩ := spatialHilbert_subsequence U _ hB
  have hu (n : ℕ) : ∀ᵐ x ∂ν, ‖U (r n) x‖ ≤ 1 := by
    filter_upwards [MemLp.coeFn_toLp (hm (r n))] with x hx
    rw [hx]
    exact norm_spatialAnchorExpectation_le (B := B) L M K slope rank
      (μ (r n)) (f (r n)) p (σ (r n)) (Z (r n)) (hZ (r n)) (hf (r n)) x
  let A n := ∫ z, Z (r n) z ∂μ (r n)
  have hA (n : ℕ) : A n ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [Metric.mem_closedBall,dist_eq_norm,sub_zero]
    exact (norm_integral_le_of_norm_le_const (μ := μ (r n)) (C := 1)
      (Eventually.of_forall (hZ (r n)))).trans (by simp)
  obtain ⟨z₀,hz₀,s,hs,hlim⟩ := (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq hA
  have hzbound : ‖z₀‖ ≤ 1 := by
    rwa [Metric.mem_closedBall,dist_eq_norm,sub_zero] at hz₀
  refine ⟨r ∘ s,h,z₀,hr.comp hs,unit_bound_of_weak_L2 ν (U ∘ r) h hu hh,hzbound,hlim,
    fun g => ((hh g).comp hs.tendsto_atTop).congr fun n => ?_⟩
  change inner ℂ (U (r (s n))) g = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp (hm (r (s n)))] with x hx
  change ((inner ℂ ((U (r (s n)) : Lp ℂ 2 ν) x) (g x)) : ℂ) =
    star (F (r (s n)) x) * g x
  rw [hx]
  exact mul_comm _ _

end LorentzMirror.Homogenization
