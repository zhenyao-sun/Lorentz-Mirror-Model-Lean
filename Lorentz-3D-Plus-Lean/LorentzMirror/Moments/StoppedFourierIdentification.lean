import LorentzMirror.Moments.PhysicalStoppedFourier

open Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal BigOperators BoundedContinuousFunction

namespace LorentzMirror.Moments

open Homogenization

variable {d : ℕ} {ι : Type*} {l : Filter ι}

private theorem cutPathForward_measurable (p : ℝ) (hd : 0 < d) (N : ℕ) :
    Measurable (fun z : CutSampleSpace d =>
      (interpolatedPath p hd N z.1, (scaledPhysicalClockReadout hd N z).2.2)) := by
  have hm : Measurable (scaledPhysicalClockReadout hd N) := by
    have hscale : Measurable (fun q : ℕ × ℕ => ((q.1 : ℝ)/N, (q.2 : ℝ)/N)) :=
      measurable_of_countable _
    exact (measurable_id.prodMap hscale).comp (measurable_physicalClockReadout hd)
  exact ((measurable_interpolatedPath p hd N).comp measurable_fst).prodMk
    ((measurable_snd.comp measurable_snd).comp hm)

private theorem cutPathForward_integral_tendsto (p : ℝ) (hd : 0 < d)
    (hA : environmentLaw d p (escapeEvent hd) ≠ 0) (s : ℝ) (hs : 0 < s)
    (j : ι → ℕ) (hj : Tendsto j l atTop)
    (μ : ProbabilityMeasure (Path d))
    (hμ : Tendsto (fun k => fixedEscapePathLaw p hd hA (j k)) l (𝓝 μ))
    (f : Path d × ℝ →ᵇ ℂ) :
    Tendsto (fun k =>
      ∫ z, f (interpolatedPath p hd (j k) z.1, (scaledPhysicalClockReadout hd (j k) z).2.2)
        ∂fixedEscapeCutLaw p hd s (j k))
      l (𝓝 (∫ q, f q ∂(μ : Measure (Path d)).prod (expMeasure s))) := by
  have hprod := (ProbabilityMeasure.continuous_prod.tendsto
    (μ,expClockProbability s hs)).comp
    (hμ.prodMk_nhds ((forwardClockProbability_tendsto s hs).comp hj))
  have hf := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hprod f
  refine hf.congr (fun k => ?_)
  change (∫ q, f q ∂(((fixedEscapePathLaw p hd hA (j k)).prod
    (forwardClockProbability s hs (j k))) : Measure (Path d × ℝ))) = _
  rw [← fixedEscapeCutLaw_map_path_forward p hd hA s hs (j k),
    integral_map (cutPathForward_measurable p hd (j k)).aemeasurable
      f.continuous.measurable.aestronglyMeasurable]

private theorem sourceClockProfile_eq_gaussian (p : ℝ) (hd : 0 < d)
    (hA : environmentLaw d p (escapeEvent hd) ≠ 0)
    (f : ℝ → ℝ) (hf : Continuous f) (hbound : ∀ r, ‖f r‖ ≤ 1)
    (a : ℝ) (ha : 0 ≤ a) (A : ℝ)
    (hclock : ∀ s > (0 : ℝ), (∫ r, f r ∂expMeasure s) = A*s/(s+a)) :
    ∀ r ≥ 0, f r = A*Real.exp (-a*r) := by
  refine profile_eq_gaussian_of_physical_firstClock hd p hA f hf 1 hbound a ha A ?_
  intro s hs
  letI := isProbabilityMeasure_expMeasure hs
  letI := escapeLaw_isProbability p hd hA
  have h := physicalClock_scaled_integral_tendsto hd p hA s hs (fun q => f q.2.2)
    (hf.measurable.comp (measurable_snd.comp measurable_snd))
    (fun _ => hf.comp continuous_snd) 1 (fun q => hbound q.2.2)
  have hval : (∫ q, f q.2.2 ∂escapeExponentialLaw hd p s) = A*s/(s+a) := by
    rw [escapeExponentialLaw, integral_fun_snd (fun q : ℝ × ℝ => f q.2), integral_fun_snd f]
    simpa using hclock s hs
  rwa [hval] at h

private theorem clockHistory_integral_eq [l.NeBot] (p : ℝ) (hd : 0 < d) (v : ℝ)
    (hA : environmentLaw d p (escapeEvent hd) ≠ 0)
    (hstop : PhysicalStoppedFourier p hd v)
    (j : ι → ℕ) (hj : Tendsto j l atTop) (μ : ProbabilityMeasure (Path d))
    (hμ : Tendsto (fun k => fixedEscapePathLaw p hd hA (j k)) l (𝓝 μ))
    {m : ℕ} (t : Fin (m+1) → ℝ≥0) (ht : Monotone t) (hzero : t 0 = 0)
    (ξ : Fin m → Space d) (ζ : Space d) (s : ℝ) (hs : 0 < s) :
    (∫ q, clockHistoryPhase t ξ ζ q.1 q.2 ∂(μ : Measure (Path d)).prod (expMeasure s)) =
      (↑((s / (s+v*‖ζ‖^2/2)) : ℝ) : ℂ) * ∫ w, historyPhase t ξ w ∂(μ : Measure (Path d)) := by
  let c : ℂ := ↑((s / (s+v*‖ζ‖^2/2)) : ℝ)
  let f : Path d × ℝ →ᵇ ℂ := BoundedContinuousFunction.mkOfBound
    ⟨fun q => clockHistoryPhase t ξ ζ q.1 q.2 - c * historyPhase t ξ q.1,
      (continuous_clockHistoryPhase t ξ ζ).sub
        (continuous_const.mul ((continuous_historyPhase _ _).comp continuous_fst))⟩
    (2*(1+‖c‖)) (by
      intro q r
      have hb (z : Path d × ℝ) :
          ‖clockHistoryPhase t ξ ζ z.1 z.2 - c * historyPhase t ξ z.1‖ ≤ 1+‖c‖ := by
        refine (norm_sub_le _ _).trans ?_
        simp
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans (by dsimp; linarith [hb q,hb r]))
  have hlim := cutPathForward_integral_tendsto p hd hA s hs j hj μ hμ f
  have hz := tendsto_nhds_unique hlim ((hstop m t ht hzero ξ ζ s hs).comp hj)
  letI := isProbabilityMeasure_expMeasure hs
  have h₁ : Integrable (fun q : Path d × ℝ => clockHistoryPhase t ξ ζ q.1 q.2)
      ((μ : Measure (Path d)).prod (expMeasure s)) :=
    (integrable_const (1 : ℝ)).mono' (continuous_clockHistoryPhase _ _ _).aestronglyMeasurable
      (ae_of_all _ fun q => by simp)
  have h₂ : Integrable (fun q : Path d × ℝ => c*historyPhase t ξ q.1)
      ((μ : Measure (Path d)).prod (expMeasure s)) :=
    (integrable_const ‖c‖).mono'
      (continuous_const.mul ((continuous_historyPhase _ _).comp continuous_fst)).aestronglyMeasurable
      (ae_of_all _ fun q => by simp)
  change (∫ q : Path d × ℝ, clockHistoryPhase t ξ ζ q.1 q.2 - c*historyPhase t ξ q.1
      ∂(μ : Measure (Path d)).prod (expMeasure s)) = 0 at hz
  rw [integral_sub h₁ h₂, integral_fun_fst (fun w => c*historyPhase t ξ w),
    integral_const_mul, probReal_univ, one_smul] at hz
  exact sub_eq_zero.mp hz

set_option maxHeartbeats 500000 in
/-- Every subsequential law of the interpolated fixed-direction paths
has the deterministic-time mixed increment characteristic function of
the Gaussian increment, for each preceding increment grid. -/
theorem deterministicHistory_of_stoppedFourier [l.NeBot] (p : ℝ) (hd : 0 < d) (v : ℝ) (hv : 0 ≤ v)
    (hA : environmentLaw d p (escapeEvent hd) ≠ 0)
    (hstop : PhysicalStoppedFourier p hd v)
    (j : ι → ℕ) (hj : Tendsto j l atTop) (μ : ProbabilityMeasure (Path d))
    (hμ : Tendsto (fun k => fixedEscapePathLaw p hd hA (j k)) l (𝓝 μ))
    {m : ℕ} (t : Fin (m+1) → ℝ≥0) (ht : Monotone t) (hzero : t 0 = 0)
    (ξ : Fin m → Space d) (ζ : Space d) (r : ℝ≥0) :
    (∫ w, historyPhase t ξ w *
      spatialPhase ζ (w (t (Fin.last m)+r) - w (t (Fin.last m))) ∂(μ : Measure (Path d))) =
      (↑(Real.exp (-(v*‖ζ‖^2/2)*(r : ℝ))) : ℂ) *
        ∫ w, historyPhase t ξ w ∂(μ : Measure (Path d)) := by
  let g (u : ℝ) : ℂ := ∫ w, clockHistoryPhase t ξ ζ w u ∂(μ : Measure (Path d))
  let A : ℂ := ∫ w, historyPhase t ξ w ∂(μ : Measure (Path d))
  let a : ℝ := v*‖ζ‖^2/2
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hgu (u : ℝ) : ‖g u‖ ≤ 1 := by
    unfold g
    simpa using (norm_integral_le_of_norm_le_const (μ := (μ : Measure (Path d)))
      (f := fun w => clockHistoryPhase t ξ ζ w u) (C := 1) (ae_of_all _ fun w => by simp))
  have hg : Continuous g := by
    unfold g
    refine continuous_of_dominated (bound := fun _ => 1) (fun u => ?_)
      (fun u => ae_of_all _ fun w => by simp) (integrable_const _) (ae_of_all _ fun w => ?_)
    · exact ((continuous_clockHistoryPhase t ξ ζ).comp
        (continuous_id.prodMk (continuous_const (y := u)))).aestronglyMeasurable
    · have ht' : Continuous (fun u : ℝ => w (t (Fin.last m) + u.toNNReal)) :=
        w.continuous.comp (continuous_const.add continuous_real_toNNReal)
      unfold clockHistoryPhase
      exact continuous_const.mul ((continuous_spatialPhase ζ).comp (ht'.sub continuous_const))
  have H (s : ℝ) (hs : 0 < s) :
      (∫ u, g u ∂expMeasure s) = (↑((s/(s+a)) : ℝ) : ℂ)*A := by
    letI := isProbabilityMeasure_expMeasure hs
    have hi : Integrable (fun q : Path d × ℝ => clockHistoryPhase t ξ ζ q.1 q.2)
      ((μ : Measure (Path d)).prod (expMeasure s)) :=
      (integrable_const (1 : ℝ)).mono' (continuous_clockHistoryPhase _ _ _).aestronglyMeasurable
        (ae_of_all _ fun q => by simp)
    rw [← integral_integral_swap hi, ← integral_prod _ hi]
    exact clockHistory_integral_eq p hd v hA hstop j hj μ hμ t ht hzero ξ ζ s hs
  have hr := sourceClockProfile_eq_gaussian p hd hA (fun u => (g u).re)
    (Complex.continuous_re.comp hg) (fun u => by
      rw [Real.norm_eq_abs]; exact (Complex.abs_re_le_norm (g u)).trans (hgu u)) a ha A.re (by
      intro s hs
      letI := isProbabilityMeasure_expMeasure hs
      have hi : Integrable g (expMeasure s) :=
        (integrable_const (1 : ℝ)).mono' hg.aestronglyMeasurable (ae_of_all _ hgu)
      change (∫ u, RCLike.re (g u) ∂expMeasure s) = _
      rw [integral_re hi, H s hs]
      change ((↑((s/(s+a)) : ℝ) : ℂ)*A).re = _
      simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
      ring)
  have him := sourceClockProfile_eq_gaussian p hd hA (fun u => (g u).im)
    (Complex.continuous_im.comp hg) (fun u => by
      rw [Real.norm_eq_abs]; exact (Complex.abs_im_le_norm (g u)).trans (hgu u)) a ha A.im (by
      intro s hs
      letI := isProbabilityMeasure_expMeasure hs
      have hi : Integrable g (expMeasure s) :=
        (integrable_const (1 : ℝ)).mono' hg.aestronglyMeasurable (ae_of_all _ hgu)
      change (∫ u, RCLike.im (g u) ∂expMeasure s) = _
      rw [integral_im hi, H s hs]
      change ((↑((s/(s+a)) : ℝ) : ℂ)*A).im = _
      simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
      ring)
  have hh : g r = (↑(Real.exp (-a*(r:ℝ))) : ℂ)*A := by
    apply Complex.ext
    · rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [mul_comm]
      exact hr r r.coe_nonneg
    · rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      rw [mul_comm]
      exact him r r.coe_nonneg
  simpa [g,a,A,clockHistoryPhase] using hh

end LorentzMirror.Moments
