import LorentzMirror.Homogenization.PhysicalClockIdentification
import LorentzMirror.Moments.SourceMomentConsequences
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

open Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal BigOperators RealInnerProductSpace

namespace LorentzMirror.Moments

open Homogenization

variable {d : ℕ}

noncomputable def spatialPhase (ξ x : Space d) : ℂ :=
  Complex.exp (↑(⟪ξ, x⟫) * Complex.I)

@[simp] theorem norm_spatialPhase (ξ x : Space d) : ‖spatialPhase ξ x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem continuous_spatialPhase (ξ : Space d) : Continuous (spatialPhase ξ) := by
  unfold spatialPhase
  fun_prop

/-- The increment phases for the deterministic grid observed before
the final stopped increment. -/
noncomputable def historyPhase {m : ℕ} (t : Fin (m+1) → ℝ≥0)
    (ξ : Fin m → Space d) (w : Path d) : ℂ :=
  ∏ i, spatialPhase (ξ i) (w (t i.succ) - w (t i.castSucc))

@[simp] theorem norm_historyPhase {m : ℕ} (t : Fin (m+1) → ℝ≥0)
    (ξ : Fin m → Space d) (w : Path d) : ‖historyPhase t ξ w‖ = 1 := by
  simp [historyPhase, norm_prod]

theorem continuous_historyPhase {m : ℕ} (t : Fin (m+1) → ℝ≥0)
    (ξ : Fin m → Space d) : Continuous (historyPhase t ξ) := by
  unfold historyPhase
  exact continuous_finsetProd _ fun i _ =>
    (continuous_spatialPhase (ξ i)).comp
      ((continuous_eval_const (t i.succ)).sub (continuous_eval_const (t i.castSucc)))

/-- Test a last increment over an elapsed clock time, keeping the preceding
finite-dimensional phase as its multiplier. -/
noncomputable def clockHistoryPhase {m : ℕ} (t : Fin (m+1) → ℝ≥0)
    (ξ : Fin m → Space d) (ζ : Space d) (w : Path d) (r : ℝ) : ℂ :=
  historyPhase t ξ w *
    spatialPhase ζ (w (t (Fin.last m) + Real.toNNReal r) - w (t (Fin.last m)))

theorem continuous_clockHistoryPhase {m : ℕ} (t : Fin (m+1) → ℝ≥0)
    (ξ : Fin m → Space d) (ζ : Space d) :
    Continuous (fun q : Path d × ℝ => clockHistoryPhase t ξ ζ q.1 q.2) := by
  unfold clockHistoryPhase
  refine ((continuous_historyPhase _ _).comp continuous_fst).mul ?_
  apply (continuous_spatialPhase _).comp
  apply Continuous.sub
  · exact continuous_eval.comp (show Continuous (fun q : Path d × ℝ =>
      (q.1, t (Fin.last m) + q.2.toNNReal)) from
      continuous_fst.prodMk (continuous_const.add (continuous_real_toNNReal.comp continuous_snd)))
  · exact (continuous_eval_const _).comp continuous_fst

@[simp] theorem norm_clockHistoryPhase {m : ℕ} (t : Fin (m+1) → ℝ≥0)
    (ξ : Fin m → Space d) (ζ : Space d) (w : Path d) (r : ℝ) :
    ‖clockHistoryPhase t ξ ζ w r‖ = 1 := by simp [clockHistoryPhase]

/-- The exact fixed-direction cut law conditioned on nonreturn and a root cut. -/
noncomputable def fixedEscapeCutLaw (p : ℝ) (hd : 0 < d) (s : ℝ) (N : ℕ) :
    Measure (CutSampleSpace d) :=
  ProbabilityTheory.cond (cutSampleLaw d p (physicalWindowRate s N)) (escapingCutRoot (root hd))

noncomputable def fixedEscapePathLaw (p : ℝ) (hd : 0 < d)
    (hA : environmentLaw d p (escapeEvent hd) ≠ 0) (N : ℕ) : ProbabilityMeasure (Path d) :=
  letI := escapeLaw_isProbability p hd hA
  ProbabilityMeasure.map (⟨escapeLaw p hd, inferInstance⟩ : ProbabilityMeasure (Environment d))
    (interpolatedPath p hd N)

noncomputable def clockForward (s : ℝ) (N : ℕ) (r : ℝ) : ℝ :=
  (coupledClockPair s N (0,r)).2

theorem measurable_clockForward (s : ℝ) (N : ℕ) : Measurable (clockForward s N) :=
  measurable_snd.comp ((measurable_coupledClockPair s N).comp
    (measurable_const.prodMk measurable_id))

noncomputable def expClockProbability (s : ℝ) (hs : 0 < s) : ProbabilityMeasure ℝ :=
  ⟨expMeasure s, isProbabilityMeasure_expMeasure hs⟩

noncomputable def forwardClockProbability (s : ℝ) (hs : 0 < s) (N : ℕ) :
    ProbabilityMeasure ℝ :=
  (expClockProbability s hs).map (clockForward s N)

/-- The actual forward first-cut clock, jointly with the original
interpolated fixed-root path, has the exact independent product law.
No independence of displacements is used. -/
theorem fixedEscapeCutLaw_map_path_forward (p : ℝ) (hd : 0 < d)
    (hA : environmentLaw d p (escapeEvent hd) ≠ 0) (s : ℝ) (hs : 0 < s) (N : ℕ) :
    (fixedEscapeCutLaw p hd s N).map
      (fun z => (interpolatedPath p hd N z.1, (scaledPhysicalClockReadout hd N z).2.2)) =
    ((fixedEscapePathLaw p hd hA N).prod (forwardClockProbability s hs N) :
      ProbabilityMeasure (Path d × ℝ)) := by
  letI := isProbabilityMeasure_expMeasure hs
  let project : Environment d × (ℝ × ℝ) → Path d × ℝ :=
    Prod.map (interpolatedPath p hd N) Prod.snd
  have hm : Measurable project :=
    (measurable_interpolatedPath p hd N).prodMap measurable_snd
  have hread : Measurable (scaledPhysicalClockReadout hd N) := by
    have hscale : Measurable (fun q : ℕ × ℕ => ((q.1 : ℝ)/N, (q.2 : ℝ)/N)) :=
      measurable_of_countable _
    exact (measurable_id.prodMap hscale).comp (measurable_physicalClockReadout hd)
  change (fixedEscapeCutLaw p hd s N).map (project ∘ scaledPhysicalClockReadout hd N) = _
  rw [← Measure.map_map hm hread, fixedEscapeCutLaw, scaledPhysicalClockReadout_map hd p hA s hs N,
    Measure.map_map hm (measurable_id.prodMap (measurable_coupledClockPair s N))]
  change ((escapeLaw p hd).prod ((expMeasure s).prod (expMeasure s))).map
    (Prod.map (interpolatedPath p hd N) (clockForward s N ∘ Prod.snd)) = _
  rw [← Measure.map_prod_map _ _ (measurable_interpolatedPath p hd N)
    ((measurable_clockForward s N).comp measurable_snd),
    ← Measure.map_map (measurable_clockForward s N) measurable_snd,
    Measure.map_snd_prod]
  simp [fixedEscapePathLaw, forwardClockProbability, expClockProbability,
    (isProbabilityMeasure_expMeasure hs).measure_univ] <;> rfl

theorem forwardClockProbability_tendsto (s : ℝ) (hs : 0 < s) :
    Tendsto (forwardClockProbability s hs) atTop (𝓝 (expClockProbability s hs)) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  change Tendsto (fun N => ∫ r, f r ∂(expMeasure s).map (clockForward s N))
    atTop (𝓝 (∫ r, f r ∂expMeasure s))
  simp_rw [integral_map (measurable_clockForward s _).aemeasurable
    f.continuous.measurable.aestronglyMeasurable]
  letI := isProbabilityMeasure_expMeasure hs
  apply tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
  · exact fun N => (f.continuous.measurable.comp (measurable_clockForward s N)).aestronglyMeasurable
  · exact integrable_const _
  · exact fun _ => ae_of_all _ fun r => f.norm_coe_le_norm _
  · filter_upwards [ae_expMeasure_nonnegative s hs] with r hr
    exact (f.continuous.tendsto r).comp (exponentialCutSteps_tendsto s hs hr)

/-- The concrete input needed from the stopped Fourier argument. A grid
of earlier physical increments is tested under the fixed-direction
escape law; only the last increment runs for the forward first-cut
clock after the last grid time. The scalar subtracted is the stopped
Gaussian transform, with the same variance for every grid and mode. -/
def PhysicalStoppedFourier (p : ℝ) (hd : 0 < d) (v : ℝ) : Prop :=
  ∀ (m : ℕ) (t : Fin (m+1) → ℝ≥0), Monotone t → t 0 = 0 →
    ∀ (ξ : Fin m → Space d) (ζ : Space d) (s : ℝ), 0 < s →
      Tendsto (fun N : ℕ =>
        ∫ z, let w := interpolatedPath p hd N z.1
          clockHistoryPhase t ξ ζ w ((scaledPhysicalClockReadout hd N z).2.2) -
            (↑((s / (s+v*‖ζ‖^2/2)) : ℝ) : ℂ) * historyPhase t ξ w
          ∂fixedEscapeCutLaw p hd s N)
        atTop (𝓝 0)

end LorentzMirror.Moments
