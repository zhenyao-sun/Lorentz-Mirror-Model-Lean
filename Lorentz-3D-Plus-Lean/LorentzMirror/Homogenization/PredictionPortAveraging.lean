import LorentzMirror.Homogenization.PredictionStationaryClockPhase
import LorentzMirror.Homogenization.PredictionCenteredLimit
import LorentzMirror.Foundation.Symmetry

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical Topology ENNReal BigOperators unitInterval

namespace LorentzMirror.Homogenization

open Moments
noncomputable section
variable {d : ℕ}

def portEscapeLaw (p : ℝ) (v : Port d) : Measure (Environment d) :=
  cond (environmentLaw d p) {ω | Nonreturning ω (0,v)}

theorem stationaryEscapeLaw_eq_portSum (p : ℝ) (hd : 0 < d) :
    stationaryEscapeLaw d p = ((Fintype.card (Port d) : ℝ≥0∞)⁻¹) •
      ∑ v : Port d, (portEscapeLaw p v).map (fun ω => (ω,v)) := by
  letI := uniformPort_isProbability hd
  let μ := environmentLaw d p
  let E (v : Port d) : Set (Environment d) := {ω | Nonreturning ω (0,v)}
  let c := (Fintype.card (Port d) : ℝ≥0∞)⁻¹
  let r := μ (E (root hd).2)
  have hcard : (Fintype.card (Port d) : ℝ≥0∞) ≠ 0 := by
    haveI : Nonempty (Port d) := ⟨(root hd).2⟩
    exact_mod_cast Fintype.card_ne_zero (α := Port d)
  have hc (v : Port d) : uniformPort d {v} = c := by simp [uniformPort,c]
  have hr (v : Port d) : μ (E v) = r :=
    LatticeSymmetry.nonreturning_mass_direction_independent p v (root hd).2
  have hraw (S : Set (CenteredState d)) (hS : MeasurableSet S) :
      stationaryLaw d p S = ∑ v : Port d, μ ((fun ω => (ω,v)) ⁻¹' S) * c := by
    change μ.prod (uniformPort d) S = _
    rw [Measure.prod_apply_symm hS,lintegral_fintype]
    simp only [hc]
  have hmass : stationaryLaw d p (centeredEscape d) = r := by
    rw [hraw _ (measurableSet_centeredEscape d)]
    change (∑ v, μ (E v) * c) = _
    simp only [hr, Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    rw [mul_left_comm,show c = (Fintype.card (Port d) : ℝ≥0∞)⁻¹ from rfl,ENNReal.mul_inv_cancel hcard (ENNReal.natCast_ne_top _),mul_one]
  apply Measure.ext
  intro S hS
  rw [stationaryEscapeLaw,cond_apply' hS,hmass,hraw _ ((measurableSet_centeredEscape d).inter hS),
    Measure.smul_apply,smul_eq_mul,Measure.finsetSum_apply _ _ S, Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  have hm : Measurable (fun ω : Environment d => (ω,v)) := measurable_id.prodMk measurable_const
  rw [Measure.map_apply hm hS,portEscapeLaw,cond_apply' (hm hS)]
  change r⁻¹ * (μ (E v ∩ (fun ω => (ω,v)) ⁻¹' S) * c) =
    c * ((μ (E v))⁻¹ * μ (E v ∩ (fun ω => (ω,v)) ⁻¹' S))
  rw [hr]
  ac_rfl

/-- Disintegrating the stationary two-clock integral over the initial
port leaves the common independent geometric pair on every slice. -/
theorem stationaryClock_integral_eq_portAverage (p : ℝ) (hd : 0 < d)
    (η : Measure (ℕ × ℕ)) [IsProbabilityMeasure η]
    (H : CenteredState d × (ℕ × ℕ) → ℂ) (hH : Measurable H) (R : ℝ) (hH₁ : ∀ z, ‖H z‖ ≤ R) :
    (∫ z, H z ∂(stationaryEscapeLaw d p).prod η) =
      (∑ v : Port d, ∫ z : Environment d × (ℕ × ℕ), H ((z.1,v),z.2)
        ∂(portEscapeLaw p v).prod η) / (Fintype.card (Port d) : ℂ) := by
  let c := (Fintype.card (Port d) : ℝ≥0∞)⁻¹
  let ν (v : Port d) := ((portEscapeLaw p v).map (fun ω => (ω,v))).prod η
  have hmap (v : Port d) : ν v = ((portEscapeLaw p v).prod η).map
      (fun z : Environment d × (ℕ × ℕ) => ((z.1,v),z.2)) := by
    let f : Environment d → CenteredState d := fun ω => (ω,v)
    have hf : Measurable f := measurable_id.prodMk measurable_const
    change ((portEscapeLaw p v).map f).prod η = ((portEscapeLaw p v).prod η).map (Prod.map f id)
    rw [← Measure.map_prod_map _ _ hf measurable_id,Measure.map_id]
  have hi (v : Port d) : Integrable H (ν v) := by
    letI : IsFiniteMeasure (portEscapeLaw p v) := by unfold portEscapeLaw; infer_instance
    haveI : IsFiniteMeasure (ν v) := by unfold ν; infer_instance
    exact Integrable.of_bound hH.aestronglyMeasurable R (ae_of_all _ hH₁)
  have he : (stationaryEscapeLaw d p).prod η = c • ∑ v : Port d, ν v := by
    rw [stationaryEscapeLaw_eq_portSum p hd,Measure.prod_smul_left,
      ← Measure.sum_fintype, Measure.prod_sum_left, Measure.sum_fintype]
  rw [he,integral_smul_measure,integral_finsetSum_measure (fun v _ => hi v)]
  have e (v : Port d) : (∫ z, H z ∂ν v) =
      ∫ z : Environment d × (ℕ × ℕ), H ((z.1,v),z.2) ∂(portEscapeLaw p v).prod η := by
    rw [hmap, integral_map]
    · exact ((measurable_fst.prodMk measurable_const).prodMk measurable_snd).aemeasurable
    · exact hH.aestronglyMeasurable
  simp_rw [e]
  simp only [c,ENNReal.toReal_inv,ENNReal.toReal_natCast,Complex.real_smul,Complex.ofReal_inv,
    Complex.ofReal_natCast,div_eq_mul_inv]
  rw [mul_comm]

/-- Exact port-slice expression of the signed prediction covariance on
the original escape gate. The independent clocks come from the physical
cut field of that same sample. -/
theorem portPhysicalCovariance_eq (b : ℕ) [NeZero b] (p : ℝ) (v : Port d)
    (hesc : environmentLaw d p {ω | Nonreturning ω (0,v)} ≠ 0)
    (rank : State d → ℕ) (s : ℝ) (hs : 0 < s) (N : ℕ) (ξ : Space d) :
    let a : State d := (0,v)
    let rate := physicalWindowRate s N
    let ν := cond (rootedSignedLaw b d p rate) (predictionEscapingGate a rank)
    let payoff := predictionMidpointPhase ξ a
    let η := geometricStepLaw s N
    (∫ z, payoffPair (rootedAssignedPayoff payoff (reverseState a) z)
      (rootedAssignedPayoff payoff a z) ∂ν) =
    (∫ z : Environment d × (ℕ × ℕ),
      (spatialPhase ξ (predictionTwoClockDisplacement z.2.1 z.2.2 (z.1,v))).re
      ∂(portEscapeLaw p v).prod (η.prod η)) := by
  intro a rate ν payoff η
  have hpos := physicalWindowRate_pos s N
  have hlt := physicalWindowRate_lt_one s N
  let read := physicalClockReadoutAt a ∘ predictionGeometry (b := b)
  let H (z : Environment d × (ℕ × ℕ)) :=
    (spatialPhase ξ (predictionTwoClockDisplacement z.2.1 z.2.2 (z.1,v))).re
  have hm : Measurable read :=
    (measurable_physicalClockReadoutAt a).comp measurable_predictionGeometry
  have hH : Measurable H := measurable_from_prod_countable_left fun q =>
    Complex.continuous_re.measurable.comp ((continuous_spatialPhase ξ).measurable.comp
      ((measurable_predictionTwoClockDisplacement q.1 q.2).comp (measurable_id.prodMk measurable_const)))
  have hmap : ν.map read = (portEscapeLaw p v).prod (η.prod η) :=
    predictionEscapingGate_map_clocksAt p a rate hpos hlt rank hesc s hs
  change _ = ∫ z, H z ∂_
  rw [← hmap,integral_map hm.aemeasurable hH.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [predictionEscapingGate_ae_exitPhaseAt (b := b) p a rate hpos hlt rank hesc ξ false,
    predictionEscapingGate_ae_exitPhaseAt (b := b) p a rate hpos hlt rank hesc ξ true] with z h₁ h₂
  change rootedAssignedPayoff payoff (reverseState a) z =
    payoff (stateAt (read z).1 a (read z).2.2) at h₁
  change rootedAssignedPayoff payoff a z =
    payoff (stateAtInt (read z).1 a (-((read z).2.1 : ℤ))) at h₂
  rw [h₁,h₂]
  rw [show ∀ x y : ℂ, payoffPair x y = (x * star y).re from by
    intro x y
    simp [payoffPair,Complex.mul_re]]
  change (predictionMidpointPhase ξ a _ * star (predictionMidpointPhase ξ a _)).re = _
  rw [predictionMidpointPhase_mul_conj]
  rfl

/-- Read the forward clock at a specified port on the original signed
escape gate and erase the auxiliary marks and signs exactly. -/
theorem portPhysicalFirstPhase_eq (b : ℕ) [NeZero b] (p : ℝ) (v : Port d)
    (hesc : environmentLaw d p {ω | Nonreturning ω (0,v)} ≠ 0)
    (rank : State d → ℕ) (s : ℝ) (hs : 0 < s) (N : ℕ) (ξ : Space d) :
    let a : State d := (0,v)
    let ν := cond (rootedSignedLaw b d p (physicalWindowRate s N)) (predictionEscapingGate a rank)
    let read := physicalClockReadoutAt a ∘ predictionGeometry (b := b)
    let η := geometricStepLaw s N
    (∫ z, predictionMidpointPhase ξ a (stateAt (read z).1 a (read z).2.2) ∂ν) =
    ∫ z : Environment d × (ℕ × ℕ), spatialPhase ξ (midpointDisplacement z.2.2 (z.1,v))
      ∂(portEscapeLaw p v).prod (η.prod η) := by
  intro a ν read η
  let J (z : Environment d × (ℕ × ℕ)) :=
    spatialPhase ξ (midpointDisplacement z.2.2 (z.1,v))
  have hJ : Measurable J := measurable_from_prod_countable_left fun q =>
    (continuous_spatialPhase ξ).measurable.comp
      ((measurable_midpointDisplacement q.2).comp (measurable_id.prodMk measurable_const))
  have hm : Measurable read :=
    (measurable_physicalClockReadoutAt a).comp measurable_predictionGeometry
  have hmap : ν.map read = (portEscapeLaw p v).prod (η.prod η) :=
    predictionEscapingGate_map_clocksAt p a (physicalWindowRate s N)
      (physicalWindowRate_pos s N) (physicalWindowRate_lt_one s N) rank hesc s hs
  change (∫ z, J (read z) ∂ν) = ∫ z, J z ∂_
  rw [← hmap,integral_map hm.aemeasurable hJ.aestronglyMeasurable]

set_option maxHeartbeats 450000 in
/-- The original signed physical exit covariances, summed over the
initial ports, have the common squared resolvent as their average.
The only asymptotic input here is the physical first-stop amplitude
from (28) for all rates. -/
theorem physicalCovariance_portSum_tendsto_of_amplitude {b B : ℕ} [NeZero b] [NeZero B]
    (L M K slope : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (p : ℝ) (hd : 0 < d) (hesc : environmentLaw d p (escapeEvent hd) ≠ 0)
    (htight : IsTightMeasureSet {ρ : Measure (Path d) | ∃ N : ℕ, 0 < N ∧
      ρ = (stationaryEscapeLaw d p).map (centeredInterpolatedPath p N)})
    (boxes : ℕ → Finset (Site d)) (hex : ∀ x, ∀ᶠ n in atTop, x ∈ boxes n)
    (ξ : Space d) (a : ℝ) (ha : 0 ≤ a)
    (h28 : ∀ s > 0, ∀ v : Port d,
      let q : State d := (0,v)
      Tendsto (fun N : ℕ => ∫ z, ‖reportedWalkMean (reverseState q)
        (predictionMidpointPhase (Real.sqrt (p/(N:ℝ)) • ξ) q)
        (rootedGraphReport (B := B) L M K slope rank z) - ((s/(s+a) : ℝ) : ℂ)‖
        ∂predictionDoubleSourceLaw (b := b) p (physicalWindowRate s N) q rank) atTop (𝓝 0))
    (s : ℝ) (hs : 0 < s) :
    let C (N : ℕ) (v : Port d) :=
      let q : State d := (0,v)
      let f := predictionMidpointPhase (Real.sqrt (p/(N:ℝ)) • ξ) q
      ∫ z, payoffPair (rootedAssignedPayoff f (reverseState q) z) (rootedAssignedPayoff f q z)
        ∂cond (rootedSignedLaw b d p (physicalWindowRate s N)) (predictionEscapingGate q rank)
    Tendsto (fun N => ∑ v : Port d, C N v) atTop (𝓝 (∑ _ : Port d, (s/(s+a))^2)) := by
  intro C
  have hescAt (v : Port d) : environmentLaw d p {ω | Nonreturning ω (0,v)} ≠ 0 := by
    rw [LatticeSymmetry.nonreturning_mass_direction_independent p v (root hd).2]
    exact hesc
  have hθAt (v : Port d) : 0 < (environmentLaw d p).real {ω | Nonreturning ω (0,v)} :=
    ENNReal.toReal_pos (hescAt v) (measure_ne_top _ _)
  have hfirst (r : ℝ) (hr₀ : 0 < r) (v : Port d) :
      Tendsto (fun N : ℕ => ∫ z : Environment d × (ℕ × ℕ),
          spatialPhase (Real.sqrt (p/(N:ℝ)) • ξ) (midpointDisplacement z.2.2 (z.1,v))
          ∂(portEscapeLaw p v).prod ((geometricStepLaw r N).prod (geometricStepLaw r N)))
        atTop (𝓝 ((r/(r+a) : ℝ) : ℂ)) := by
    have ht := actualStoppedPhase_tendsto_of_amplitudeAt (B := B) (b := b)
      L M K slope rank hr (0,v) false (fun N => Real.sqrt (p/(N:ℝ)) • ξ)
      ((r/(r+a) : ℝ) : ℂ) hb p r hr₀ (hθAt v) boxes hex (h28 r hr₀ v)
    refine ht.congr fun N => ?_
    exact portPhysicalFirstPhase_eq b p v (hescAt v) rank r hr₀ N _
  have havg (r : ℝ) (hr₀ : 0 < r) :
      Tendsto (fun N : ℕ => ∫ z : CenteredState d × (ℕ × ℕ),
          spatialPhase (Real.sqrt (p/(N:ℝ)) • ξ) (midpointDisplacement z.2.2 z.1)
          ∂(stationaryEscapeLaw d p).prod ((geometricStepLaw r N).prod (geometricStepLaw r N)))
        atTop (𝓝 ((r/(r+a) : ℝ) : ℂ)) := by
    have hcard : (Fintype.card (Port d) : ℂ) ≠ 0 := by
      haveI : Nonempty (Port d) := ⟨(root hd).2⟩
      exact_mod_cast Fintype.card_ne_zero (α := Port d)
    have h := (tendsto_finsetSum Finset.univ fun v _ => hfirst r hr₀ v).div_const (Fintype.card (Port d) : ℂ)
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _ hcard] at h
    refine h.congr fun N => ?_
    let η := geometricStepLaw r N
    letI : IsProbabilityMeasure η := geometricStepLaw_isProbability r hr₀ N
    let A (z : CenteredState d × (ℕ × ℕ)) :=
      spatialPhase (Real.sqrt (p/(N:ℝ)) • ξ) (midpointDisplacement z.2.2 z.1)
    have hA : Measurable A := measurable_from_prod_countable_left fun q =>
      (continuous_spatialPhase _).measurable.comp (measurable_midpointDisplacement q.2)
    exact (stationaryClock_integral_eq_portAverage p hd (η.prod η) A hA 1
      (fun _ => le_of_eq (norm_spatialPhase _ _))).symm
  have hclock := stationaryTwoClockPhase_tendsto_of_first p hd
    (stationaryEscape_probability_pos p hd hesc) htight ξ a ha havg s hs
  have hre := Complex.continuous_re.continuousAt.tendsto.comp hclock
  let J (N : ℕ) (z : CenteredState d × (ℕ × ℕ)) :=
    spatialPhase (Real.sqrt (p/(N:ℝ)) • ξ) (predictionTwoClockDisplacement z.2.1 z.2.2 z.1)
  have e (N : ℕ) :
      (∫ z, J N z ∂(stationaryEscapeLaw d p).prod
        ((geometricStepLaw s N).prod (geometricStepLaw s N))).re =
        (∑ v : Port d, C N v) / (Fintype.card (Port d) : ℝ) := by
    haveI := geometricStepLaw_isProbability s hs N
    have hJ : Measurable (J N) := measurable_from_prod_countable_left fun q =>
      (continuous_spatialPhase _).measurable.comp (measurable_predictionTwoClockDisplacement q.1 q.2)
    have he := stationaryClock_integral_eq_portAverage p hd ((geometricStepLaw s N).prod (geometricStepLaw s N)) (J N) hJ 1
      (fun _ => le_of_eq (norm_spatialPhase _ _))
    rw [he,div_eq_mul_inv,← Complex.ofReal_natCast,← Complex.ofReal_inv,Complex.mul_re]
    simp only [Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,div_eq_mul_inv]
    rw [Complex.re_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro v _
    letI : IsFiniteMeasure (portEscapeLaw p v) := by unfold portEscapeLaw; infer_instance
    have hi : Integrable (fun z : Environment d × (ℕ × ℕ) => J N ((z.1,v),z.2))
        ((portEscapeLaw p v).prod ((geometricStepLaw s N).prod (geometricStepLaw s N))) :=
      Integrable.of_bound
        (hJ.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)).aestronglyMeasurable
        1 (ae_of_all _ fun _ => le_of_eq (norm_spatialPhase _ _))
    refine (Complex.reCLM.integral_comp_comm hi).symm.trans ?_
    exact (portPhysicalCovariance_eq b p v (hescAt v) rank s hs N _).symm
  have hreal : Tendsto (fun N => (∑ v : Port d, C N v) / (Fintype.card (Port d) : ℝ))
      atTop (𝓝 ((s/(s+a))^2)) := hre.congr e
  have hcard : (Fintype.card (Port d) : ℝ) ≠ 0 := by
    haveI : Nonempty (Port d) := ⟨(root hd).2⟩
    exact_mod_cast Fintype.card_ne_zero (α := Port d)
  have h := hreal.mul_const (Fintype.card (Port d) : ℝ)
  simpa only [div_mul_cancel₀ _ hcard,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm] using h

end
end LorentzMirror.Homogenization
