import LorentzMirror.Affine.FairFibreAffineEnergy
import LorentzMirror.Affine.HomogenizedCoefficient
import LorentzMirror.Moments.ReportDurationBudget
import LorentzMirror.Moments.RetainedCoreReport

open MeasureTheory ProbabilityTheory
open scoped Classical BigOperators ENNReal unitInterval

namespace LorentzMirror.Affine

open Moments Retention Homogenization

noncomputable section

variable {d : ℕ} {sites : Finset (Site d)} {p : ℝ}

/-- Half the sum over labelled terminals counts each physical path once,
including a direct terminal-to-terminal path. -/
def terminalCoordinatePayoff (V : CutVolume d) (p : ℝ) (axis : Fin d)
    (ω : Environment d) : ℝ :=
  (∑ t : V.Terminal, (p * V.terminalDisplacement ω t axis)^2) / 2

theorem terminalAffineEnergy_eq_markedFiniteLaw (axis : Fin d) (sites : Finset (Site d))
    (p : ℝ) (rate : I) :
    terminalAffineEnergy axis sites p rate =
      (∫ z : MarkedSample sites × CutSample sites,
        terminalCoordinatePayoff (sampleVolume sites z.2) p axis
          (profileEnvironment sites z.1) ∂markedFiniteLaw sites p rate) / (p * sites.card) := by
  let forget : MarkedSample sites × CutSample sites → FiniteSample sites :=
    Prod.map (fun z => fun x => (z x).2) id
  let f (z : FiniteSample sites) :=
    terminalCoordinatePayoff (sampleVolume sites z.2) p axis (extendSample sites z.1)
  have hm : (markedFiniteLaw sites p rate).map forget = finiteLaw sites p rate :=
    markedFiniteLaw_map_forget sites p rate
  change (∫ z, f z ∂finiteLaw sites p rate) / _ = _
  rw [← hm, integral_map (measurable_of_countable forget).aemeasurable
    (measurable_of_countable f).aestronglyMeasurable]
  rfl

theorem terminalAffineEnergy_eq_fairProfile (axis : Fin d) (sites : Finset (Site d))
    (p : ℝ) (rate : I) :
    terminalAffineEnergy axis sites p rate =
      (∫ c : CutSample sites, ∫ u, terminalCoordinatePayoff (sampleVolume sites c) p axis
        (profileEnvironment sites u.1) ∂momentReportLaw sites p c ∂cutLaw sites rate) /
        (p * sites.card) := by
  rw [terminalAffineEnergy_eq_markedFiniteLaw]
  congr 1
  let g (z : MarkedSample sites × CutSample sites) :=
    terminalCoordinatePayoff (sampleVolume sites z.2) p axis (profileEnvironment sites z.1)
  have hi : Integrable g (markedFiniteLaw sites p rate) := by
    unfold markedFiniteLaw
    exact (SimpleFunc.ofFinite g).integrable_of_isFiniteMeasure
  change (∫ z, g z ∂markedFiniteLaw sites p rate) = _
  rw [markedFiniteLaw, integral_prod_symm g hi]
  refine integral_congr_ae (Filter.Eventually.of_forall fun c => ?_)
  let f (w : MarkedSample sites) := g (w,c)
  have hm : (momentReportLaw sites p c).map Sigma.fst = markedBoxLaw sites p :=
    fairProfileLaw_map_fst sites (sampleVolume sites c).cuts p
  change (∫ w, f w ∂markedBoxLaw sites p) = ∫ u, f u.1 ∂momentReportLaw sites p c
  rw [← hm]
  exact integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable f).aestronglyMeasurable

variable {selectCore : ∀ c : CutSample sites, BoxFlags (sampleVolume sites c) →
  BoxBits (sampleVolume sites c) → Finset (Site d)}

namespace PositiveMomentReport

def conditionalEndpointEnergy (z : Moments.PositiveMomentReport sites p selectCore)
    (axis : Fin d) : ℝ :=
  ∫ u, terminalCoordinatePayoff z.volume p axis (profileEnvironment sites u.1)
    ∂cond (momentReportLaw sites p z.cut) (momentReportFibre sites selectCore z.cut z.report)

def affineIncrement (z : Moments.PositiveMomentReport sites p selectCore) (axis : Fin d) :=
  CutVolume.increment z.volume z.environment z.core z.signs axis p

/-- Null signed reports contribute zero, including the invalid tag. The
weights are the original cut masses times the actual signed fibre masses. -/
theorem terminalAffineEnergy_eq_endpointReportSum (axis : Fin d) (rate : I) :
    terminalAffineEnergy axis sites p rate =
      (∑ z : Moments.PositiveMomentReport sites p selectCore,
        z.mass rate * conditionalEndpointEnergy z axis) / (p * sites.card) := by
  rw [terminalAffineEnergy_eq_fairProfile, Moments.PositiveMomentReport.sum_mass_mul]
  congr 1
  let q (c : CutSample sites) := ∫ u, terminalCoordinatePayoff (sampleVolume sites c) p axis
    (profileEnvironment sites u.1) ∂momentReportLaw sites p c
  have hq : Integrable q (cutLaw sites rate) := (SimpleFunc.ofFinite q).integrable_of_isFiniteMeasure
  change (∫ c, q c ∂cutLaw sites rate) = _
  rw [integral_fintype hq]
  apply Finset.sum_congr rfl
  intro c _
  rw [smul_eq_mul]
  congr 1
  let μ := momentReportLaw sites p c
  let F (b : MomentReport sites c) := momentReportFibre sites selectCore c b
  let g := fun u : FairProfile (sampleVolume sites c).sites (sampleVolume sites c).cuts =>
    terminalCoordinatePayoff (sampleVolume sites c) p axis (profileEnvironment sites u.1)
  letI : MeasurableSpace (MomentReport sites c) := ⊤
  letI : IsProbabilityMeasure μ := by unfold μ momentReportLaw; infer_instance
  have hpart : ∑ b, μ (F b) • cond μ (F b) = μ := sum_meas_smul_cond_fiber
    (show Measurable (finiteObservedGrid (sampleVolume sites c) (selectCore c)) by exact Measurable.of_discrete) μ
  have hi (b : MomentReport sites c) : Integrable g (μ (F b) • cond μ (F b)) :=
    ((SimpleFunc.ofFinite g).integrable_of_isFiniteMeasure (μ := cond μ (F b))).smul_measure
      (measure_ne_top _ _)
  change (∫ u, g u ∂μ) = _
  conv_lhs => rw [← hpart, integral_finsetSum_measure (fun b _ => hi b)]
  apply Finset.sum_congr rfl
  intro b _
  rw [integral_smul_measure, smul_eq_mul]
  by_cases hb : μ (F b) = 0
  · simp [μ,F,hb,show momentReportLaw sites p c (momentReportFibre sites selectCore c b) = 0 from hb,
      measureReal_def]
  · rw [dite_eq_left (show momentReportLaw sites p c (momentReportFibre sites selectCore c b) ≠ 0 from hb)]
    rfl

/-- The report representative is chosen only on positive signed fibres.
The path energy comes from the conditional terminal payoff on the whole
fibre, rather than from the terminal paths of that representative. -/
theorem exists_exact_report_correction
    (z : Moments.PositiveMomentReport sites p selectCore) (axis : Fin d)
    (hmarked : ∀ x : z.volume.sites, x.val ∈ z.core → (z.sample.1 x).1 = true) :
    ∃ chi : z.volume.Interior z.environment z.core → ℝ,
      z.graph.dirichlet chi = z.graph.outFlux (affineIncrement z axis) ∧
      affineEnergy z.graph (affineIncrement z axis) chi = conditionalEndpointEnergy z axis := by
  let V := z.volume
  let flags : V.sites → Bool := fun x => (z.sample.1 x).1
  have hv : validMarkedProfile V z.sample :=
    momentReportRepresentative_valid sites p selectCore z.cut z.report z.property
  have hb : ∀ i : V.sites, flags i = false → z.environment i.val = Matching.straight d :=
    fun i hi => by simpa [profileEnvironment,i.property] using hv i hi
  have hr := momentReportRepresentative_report sites p selectCore z.cut z.report z.property
  have hF := V.retainedFairReport_fibre (selectCore z.cut) z.sample hv
  rw [hr] at hF
  change momentReportFibre sites selectCore z.cut z.report =
    (V.exposureBoxOrientation z.environment z.signs).endpointFibre flags
      (V.exposureKnown z.environment z.core)
      (V.exposure_feasible z.environment z.signs z.core flags hb) at hF
  have hpos : fairProfileLaw V.sites V.cuts p
      ((V.exposureBoxOrientation z.environment z.signs).endpointFibre flags
        (V.exposureKnown z.environment z.core)
        (V.exposure_feasible z.environment z.signs z.core flags hb)) ≠ 0 := hF ▸ z.property
  have h := CutVolume.affineEnergy_eq_fairFibre_terminal V z.environment z.core z.signs axis p
    flags hb hmarked hpos
  unfold affineIncrement conditionalEndpointEnergy terminalCoordinatePayoff
  rw [hF]
  exact h

def annealedTrial (axis : Fin d) (rate : I) (depth : ℕ) : ℝ :=
  (∑ z : Moments.PositiveMomentReport sites p selectCore,
    z.mass rate * affineEnergy z.graph (affineIncrement z axis)
      (trial z.graph (affineIncrement z axis) depth)) / (p * sites.card)

def annealedDual (axis : Fin d) (rate : I) (depth : ℕ) : ℝ :=
  (∑ z : Moments.PositiveMomentReport sites p selectCore,
    z.mass rate * dualEnergy z.graph z.ground (remaining z.graph (affineIncrement z axis) depth)) /
    (p * sites.card)

/-- Exact finite-volume comparison on the original signed report law,
including arbitrary original cut rates. -/
theorem annealed_trial_comparison (axis : Fin d) (rate : I) (depth : ℕ) (hp : 0 < p)
    (hmarked : ∀ c f a (x : (sampleVolume sites c).sites), x.val ∈ selectCore c f a → f x = true) :
    |√(terminalAffineEnergy axis sites p rate) -
      √(annealedTrial (p := p) (selectCore := selectCore) axis rate depth)| ≤
      2 * √(annealedDual (p := p) (selectCore := selectCore) axis rate depth) := by
  let Ω := Moments.PositiveMomentReport sites p selectCore
  have hex (z : Ω) := exists_exact_report_correction z axis (hmarked _ _ _)
  choose chi hchi he using hex
  have h := normalized_trial_comparison
    (fun z : Ω => z.graph) (fun z => z.mass rate) (fun z => z.mass_nonneg rate)
    p sites.card hp (fun z => affineIncrement z axis) chi depth
    (fun z => z.balanced) (fun z => z.ground) hchi
  rw [terminalAffineEnergy_eq_endpointReportSum (selectCore := selectCore)]
  simpa only [he, annealedTrial, annealedDual] using h

end PositiveMomentReport
end
end LorentzMirror.Affine
