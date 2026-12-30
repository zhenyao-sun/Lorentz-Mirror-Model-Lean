import LorentzMirror.Homogenization.TwoClockWeakCovariance
import LorentzMirror.Homogenization.PredictionMidpointMesh
import LorentzMirror.Homogenization.PredictionClockReroot
import Mathlib.MeasureTheory.Measure.Prokhorov

open Filter MeasureTheory ProbabilityTheory
open scoped Classical Topology ENNReal NNReal unitInterval

namespace LorentzMirror.Homogenization
open Moments
noncomputable section
variable {d : ℕ}

def stationaryPathProbability (p : ℝ) (hd : 0 < d)
    (hθ : 0 < (stationaryLaw d p).real (centeredEscape d)) (N : ℕ) :
    ProbabilityMeasure (Path d) :=
  letI := isProbabilityMeasure_stationaryEscape p hd hθ
  ProbabilityMeasure.map ⟨stationaryEscapeLaw d p,inferInstance⟩
    (centeredInterpolatedPath p N)

/-- The geometric clock readout in integer steps with the exact cut rate. -/
def geometricStepLaw (s : ℝ) (N : ℕ) : Measure ℕ :=
  (expMeasure s).map (exponentialCutSteps s (physicalWindowRate s N))

theorem geometricStepLaw_isProbability (s : ℝ) (hs : 0 < s) (N : ℕ) :
    IsProbabilityMeasure (geometricStepLaw s N) := by
  letI := isProbabilityMeasure_expMeasure hs
  exact (Measure.isProbabilityMeasure_map_iff (measurable_exponentialCutSteps _ _).aemeasurable).mpr
    inferInstance

theorem geometricStepLaw_map_scale (s : ℝ) (hs : 0 < s) (N : ℕ) :
    (geometricStepLaw s N).map (fun n : ℕ => (n:ℝ)/N) = forwardClockProbability s hs N := by
  rw [geometricStepLaw,Measure.map_map (measurable_of_countable _) (measurable_exponentialCutSteps _ _)]
  rfl

/-- Quantitative comparison from the single physical forward displacement
to its continuous weak-readout counterpart. It holds for the first clock
and for the sum of the two clocks with a bound uniform in their sizes. -/
theorem norm_stationaryClockPhase_sub_weak_le (p : ℝ) (hd : 0 < d)
    (hθ : 0 < (stationaryLaw d p).real (centeredEscape d)) (N : ℕ) (hN : N ≠ 0)
    (s : ℝ) (hs : 0 < s) (ξ : Space d) (sum : Bool) :
    let η := geometricStepLaw s N
    let t (q : ℕ × ℕ) := if sum then q.1+q.2 else q.2
    let T (r : ℝ × ℝ) := if sum then r.1+r.2 else r.2
    let scaling := Real.sqrt (p/(N:ℝ))
    let S := stationaryPathProbability p hd hθ N
    let G := forwardClockProbability s hs N
    ‖(∫ z : CenteredState d × (ℕ × ℕ),
        spatialPhase (scaling • ξ) (midpointDisplacement (t z.2) z.1)
        ∂(stationaryEscapeLaw d p).prod (η.prod η)) -
      (∫ q, clockPhase ξ q.1 (T q.2) ∂(S.prod (G.prod G) : Measure (Path d × (ℝ × ℝ))))‖
        ≤ ‖ξ‖ * scaling := by
  intro η t T scaling S G
  letI := isProbabilityMeasure_stationaryEscape p hd hθ
  letI : IsProbabilityMeasure η := geometricStepLaw_isProbability s hs N
  let μ := (stationaryEscapeLaw d p).prod (η.prod η)
  let time (k : ℕ) : ℝ := (k:ℝ)/N
  let read := Prod.map (centeredInterpolatedPath (d := d) p N) (Prod.map time time)
  let F (q : Path d × (ℝ × ℝ)) := clockPhase ξ q.1 (T q.2)
  have ht : Continuous T := by
    dsimp only [T]
    split
    · exact continuous_fst.add continuous_snd
    · exact continuous_snd
  have hF : Continuous F :=
    continuous_clockPhase_comp ξ Prod.fst (T ∘ Prod.snd) continuous_fst (ht.comp continuous_snd)
  have htime : Measurable time := measurable_of_countable _
  have hread : Measurable read := (measurable_centeredInterpolatedPath p N).prodMap (htime.prodMap htime)
  have hmap : μ.map read = (S.prod (G.prod G) : Measure (Path d × (ℝ × ℝ))) := by
    change μ.map read = ((stationaryEscapeLaw d p).map _).prod ((G : Measure ℝ).prod G)
    unfold μ read
    rw [← Measure.map_prod_map _ _ (measurable_centeredInterpolatedPath p N) (htime.prodMap htime),
      ← Measure.map_prod_map _ _ htime htime, geometricStepLaw_map_scale s hs N]
  let W (z : CenteredState d × (ℕ × ℕ)) :=
    spatialPhase (scaling • ξ) (midpointDisplacement (t z.2) z.1)
  have hW : Measurable W := measurable_from_prod_countable_left fun q =>
    (continuous_spatialPhase _).measurable.comp (measurable_midpointDisplacement (t q))
  have hFi : Integrable (F ∘ read) μ := Integrable.of_bound
    (hF.measurable.comp hread).aestronglyMeasurable 1 (ae_of_all _ fun z => le_of_eq (norm_clockPhase _ _ _))
  have hWi : Integrable W μ := Integrable.of_bound hW.aestronglyMeasurable 1
    (ae_of_all _ fun z => le_of_eq (norm_spatialPhase _ _))
  change ‖(∫ z, W z ∂μ) - ∫ q, F q ∂_‖ ≤ _
  rw [← hmap,integral_map hread.aemeasurable hF.measurable.aestronglyMeasurable]
  change ‖(∫ z, W z ∂μ) - ∫ z, (F ∘ read) z ∂μ‖ ≤ _
  rw [← integral_sub hWi hFi]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← show (∫ _ : CenteredState d × (ℕ × ℕ), ‖ξ‖ * scaling ∂μ) = ‖ξ‖ * scaling by simp]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (integrable_const _) ?_
  refine ae_of_all _ fun z => ?_
  have hT : T (Prod.map time time z.2) = time (t z.2) := by
    cases sum <;> simp [T,t,time,add_div]
  have hNN (k : ℕ) : (time k).toNNReal = (k : ℝ≥0)/N := by
    apply NNReal.eq
    rw [Real.coe_toNNReal _ (by unfold time; positivity)]
    rfl
  change ‖W z - clockPhase ξ (centeredInterpolatedPath p N z.1) (T (Prod.map time time z.2))‖ ≤ _
  rw [hT]
  unfold clockPhase
  rw [hNN]
  simpa [W,scaling,midpointDisplacement,predictionMidpointPhase,spatialPhase] using
    (norm_predictionMidpointPhase_sub_centeredMesh_le p N hN z.1 ξ 0 (t z.2))

/-- The actual stationary two-clock midpoint phase equals its forward
sum-clock phase with the same geometric law of the split. -/
theorem stationaryTwoClockPhase_eq_forwardSum (p : ℝ) (hd : 0 < d) (N : ℕ)
    (s : ℝ) (hs : 0 < s) (ξ : Space d) :
    let η := geometricStepLaw s N
    let q := Real.sqrt (p/(N:ℝ)) • ξ
    (∫ z : CenteredState d × (ℕ × ℕ),
      spatialPhase q (predictionTwoClockDisplacement z.2.1 z.2.2 z.1)
      ∂(stationaryEscapeLaw d p).prod (η.prod η)) =
    ∫ z : CenteredState d × (ℕ × ℕ), spatialPhase q (midpointDisplacement (z.2.1+z.2.2) z.1)
      ∂(stationaryEscapeLaw d p).prod (η.prod η) := by
  intro η q
  letI : IsProbabilityMeasure η := geometricStepLaw_isProbability s hs N
  let P (z : CenteredState d × (ℕ × ℕ)) := predictionTwoClockDisplacement z.2.1 z.2.2 z.1
  let Q (z : CenteredState d × (ℕ × ℕ)) := midpointDisplacement (z.2.1+z.2.2) z.1
  have hP : Measurable P := measurable_from_prod_countable_left
    (fun t => measurable_predictionTwoClockDisplacement t.1 t.2)
  have hQ : Measurable Q := measurable_from_prod_countable_left
    (fun t => measurable_midpointDisplacement (t.1+t.2))
  change (∫ z, spatialPhase q (P z) ∂_) = ∫ z, spatialPhase q (Q z) ∂_
  have hg := (continuous_spatialPhase q).measurable
  rw [← integral_map hP.aemeasurable hg.aestronglyMeasurable,
    ← integral_map hQ.aemeasurable hg.aestronglyMeasurable,
    predictionTwoClockDisplacement_map_avg p hd (η.prod η)]

private theorem tendsto_geom_mesh_error (p : ℝ) (ξ : Space d) :
    Tendsto (fun N : ℕ => ‖ξ‖ * Real.sqrt (p/(N:ℝ))) atTop (𝓝 0) := by
  have h₀ := tendsto_const_div_atTop_nhds_zero_nat p
  have h : Tendsto (fun N : ℕ => Real.sqrt (p/(N:ℝ))) atTop (𝓝 (Real.sqrt 0)) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp h₀
  rw [Real.sqrt_zero] at h
  have hc := h.const_mul ‖ξ‖
  rwa [mul_zero] at hc

/-- Stationary two-stop phase convergence from actual first-stop
amplitudes on that same stationary escaping path. The geometric pair
enters through exact stationarity, with one vertex interpolation
used for all first-clock rates. -/
theorem stationaryTwoClockPhase_tendsto_of_first (p : ℝ) (hd : 0 < d)
    (hθ : 0 < (stationaryLaw d p).real (centeredEscape d))
    (htight : IsTightMeasureSet {ρ : Measure (Path d) | ∃ N : ℕ, 0 < N ∧
      ρ = (stationaryEscapeLaw d p).map (centeredInterpolatedPath p N)})
    (ξ : Space d) (a : ℝ) (ha : 0 ≤ a)
    (hfirst : ∀ s (hs : 0 < s),
      Tendsto (fun N : ℕ =>
        ∫ z : CenteredState d × (ℕ × ℕ),
          spatialPhase (Real.sqrt (p/(N:ℝ)) • ξ) (midpointDisplacement z.2.2 z.1)
          ∂(stationaryEscapeLaw d p).prod ((geometricStepLaw s N).prod (geometricStepLaw s N)))
        atTop (𝓝 ((s/(s+a) : ℝ) : ℂ)))
    (s : ℝ) (hs : 0 < s) :
    Tendsto (fun N : ℕ => ∫ z : CenteredState d × (ℕ × ℕ),
      spatialPhase (Real.sqrt (p/(N:ℝ)) • ξ) (predictionTwoClockDisplacement z.2.1 z.2.2 z.1)
        ∂(stationaryEscapeLaw d p).prod ((geometricStepLaw s N).prod (geometricStepLaw s N)))
        atTop (𝓝 (((s/(s+a))^2 : ℝ) : ℂ)) := by
  let μ := stationaryPathProbability p hd hθ
  let S : Set (ProbabilityMeasure (Path d)) := {ν | ∃ N : ℕ, 0 < N ∧ ν = μ N}
  have hS : IsCompact (closure S) := by
    apply isCompact_closure_of_isTightMeasureSet
    convert htight using 1
    ext ρ
    constructor
    · rintro ⟨ν,⟨N,hN,rfl⟩,rfl⟩
      exact ⟨N,hN,rfl⟩
    · rintro ⟨N,hN,rfl⟩
      exact ⟨μ N,⟨N,hN,rfl⟩,rfl⟩
  have hmem : ∀ᶠ N in atTop, μ N ∈ closure S := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
    exact subset_closure ⟨N,hN,rfl⟩
  have hweak (r : ℝ) (hr : 0 < r) :
      Tendsto (fun N => ∫ q, clockPhase ξ q.1 q.2.2 ∂((μ N).prod
        ((forwardClockProbability r hr N).prod (forwardClockProbability r hr N)) :
        Measure (Path d × (ℝ × ℝ)))) atTop (𝓝 ((r/(r+a) : ℝ) : ℂ)) := by
    refine (hfirst r hr).congr_dist ?_
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ (tendsto_geom_mesh_error p ξ)
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
    rw [dist_eq_norm]
    exact norm_stationaryClockPhase_sub_weak_le p hd hθ N hN.ne' r hr ξ false
  have hsum := clockPhase_pair_sum_tendsto_of_first_of_compact μ (closure S) hS hmem ξ a ha hweak s hs
  refine hsum.congr_dist ?_
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ (tendsto_geom_mesh_error p ξ)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  rw [dist_comm,dist_eq_norm,stationaryTwoClockPhase_eq_forwardSum p hd N s hs ξ]
  exact norm_stationaryClockPhase_sub_weak_le p hd hθ N hN.ne' s hs ξ true

end
end LorentzMirror.Homogenization
