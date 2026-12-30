import LorentzMirror.Homogenization.PredictionAllPortCentering
import LorentzMirror.Homogenization.PredictionAbsoluteMixed

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical Topology ENNReal

namespace LorentzMirror.Homogenization

open Moments
noncomputable section
variable {d b B : ℕ} [NeZero b] [NeZero B]

/-- The common original-law (28) amplitude supplies every bounded
directed past test on each port, under its exact escape and geometric
future-clock product. -/
theorem physicalPortHistory_tendsto_of_allPortAmplitudes
    (L M K slope : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (p : ℝ) (hd : 0 < d) (hesc : environmentLaw d p (escapeEvent hd) ≠ 0)
    (htight : IsTightMeasureSet {ρ : Measure (Path d) | ∃ N : ℕ, 0 < N ∧
      ρ = (stationaryEscapeLaw d p).map (centeredInterpolatedPath p N)})
    (boxes : ℕ → Finset (Site d)) (hex : ∀ x, ∀ᶠ n in atTop, x ∈ boxes n)
    (ξ : Space d) (a : ℝ) (ha : 0 ≤ a)
    (h28 : ∀ s > 0, ∀ (v : Port d) (past : Bool),
      let q : State d := (0,v)
      Tendsto (fun N : ℕ => ∫ z, ‖reportedWalkMean (if past then q else reverseState q)
        (predictionMidpointPhase (Real.sqrt (p/(N:ℝ)) • ξ) q)
        (rootedGraphReport (B := B) L M K slope rank z) - ((s/(s+a) : ℝ) : ℂ)‖
        ∂predictionDoubleSourceLaw (b := b) p (physicalWindowRate s N) q rank) atTop (𝓝 0))
    (s : ℝ) (hs : 0 < s) (v : Port d) (u : ℝ) (hu : 0 ≤ u)
    (J : (N : ℕ) → (Fin (⌊u*(N:ℝ)⌋₊+1) → State d) → ℂ) (hJ : ∀ N x, ‖J N x‖ ≤ 1) :
    let q : State d := (0,v)
    let c := ((s/(s+a) : ℝ) : ℂ)
    Tendsto (fun N => ∫ z : Environment d × (ℕ × ℕ),
      J N (physicalPastPrefix q ⌊u*(N:ℝ)⌋₊ z.1) *
      (spatialPhase (Real.sqrt (p/(N:ℝ)) • ξ) (midpointDisplacement z.2.2 (z.1,v)) - c)
      ∂(portEscapeLaw p v).prod ((geometricStepLaw s N).prod (geometricStepLaw s N)))
      atTop (𝓝 0) := by
  intro q c
  have hescAt : environmentLaw d p {ω | Nonreturning ω q} ≠ 0 := by
    change environmentLaw d p {ω | Nonreturning ω (0,v)} ≠ 0
    rw [LatticeSymmetry.nonreturning_mass_direction_independent p v (root hd).2]
    exact hesc
  have ht := physicalMixedHistory_tendsto_of_absolutePastAt (B := B) (b := b)
    L M K slope rank p q hescAt s hs u hu (fun N => Real.sqrt (p/(N:ℝ)) • ξ) c J hJ
    (centeredPhysicalPrediction_tendsto_of_allPortAmplitudes
      L M K slope rank hr hb p hd hesc htight boxes hex ξ a ha h28 s hs v)
  refine ht.congr fun N => ?_
  let ν := cond (rootedSignedLaw b d p (physicalWindowRate s N)) (predictionEscapingGate q rank)
  let read := physicalClockReadoutAt q ∘ predictionGeometry (b := b)
  let η := geometricStepLaw s N
  let G (z : Environment d × (ℕ × ℕ)) :=
    J N (physicalPastPrefix q ⌊u*(N:ℝ)⌋₊ z.1) *
      (spatialPhase (Real.sqrt (p/(N:ℝ)) • ξ) (midpointDisplacement z.2.2 (z.1,v)) - c)
  have hmap : ν.map read = (portEscapeLaw p v).prod (η.prod η) :=
    predictionEscapingGate_map_clocksAt p q (physicalWindowRate s N)
      (physicalWindowRate_pos s N) (physicalWindowRate_lt_one s N) rank hescAt s hs
  have hm : Measurable read :=
    (measurable_physicalClockReadoutAt q).comp measurable_predictionGeometry
  have hG : Measurable G := by
    apply measurable_from_prod_countable_left
    intro k
    exact ((measurable_of_countable (J N)).comp
      (measurable_pi_iff.mpr fun j => measurable_stateAtInt q (-(j.val:ℤ)))).mul
      (((continuous_spatialPhase _).measurable.comp
        ((measurable_midpointDisplacement k.2).comp (measurable_id.prodMk measurable_const))).sub
        measurable_const)
  change (∫ z, G (read z) ∂ν) = ∫ z, G z ∂_
  rw [← hmap,integral_map hm.aemeasurable hG.aestronglyMeasurable]

/-- The actual past test may depend on its initial direction. Averaging
the port result gives the stationary two-sided increment relation. -/
theorem stationaryPortHistory_tendsto_of_allPortAmplitudes
    (L M K slope : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (p : ℝ) (hd : 0 < d) (hesc : environmentLaw d p (escapeEvent hd) ≠ 0)
    (htight : IsTightMeasureSet {ρ : Measure (Path d) | ∃ N : ℕ, 0 < N ∧
      ρ = (stationaryEscapeLaw d p).map (centeredInterpolatedPath p N)})
    (boxes : ℕ → Finset (Site d)) (hex : ∀ x, ∀ᶠ n in atTop, x ∈ boxes n)
    (ξ : Space d) (a : ℝ) (ha : 0 ≤ a)
    (h28 : ∀ s > 0, ∀ (v : Port d) (past : Bool),
      let q : State d := (0,v)
      Tendsto (fun N : ℕ => ∫ z, ‖reportedWalkMean (if past then q else reverseState q)
        (predictionMidpointPhase (Real.sqrt (p/(N:ℝ)) • ξ) q)
        (rootedGraphReport (B := B) L M K slope rank z) - ((s/(s+a) : ℝ) : ℂ)‖
        ∂predictionDoubleSourceLaw (b := b) p (physicalWindowRate s N) q rank) atTop (𝓝 0))
    (s : ℝ) (hs : 0 < s) (u : ℝ) (hu : 0 ≤ u)
    (J : (N : ℕ) → (Fin (⌊u*(N:ℝ)⌋₊+1) → State d) → ℂ) (hJ : ∀ N x, ‖J N x‖ ≤ 1) :
    let c := ((s/(s+a) : ℝ) : ℂ)
    Tendsto (fun N => ∫ z : CenteredState d × (ℕ × ℕ),
      J N (physicalPastPrefix (0,z.1.2) ⌊u*(N:ℝ)⌋₊ z.1.1) *
      (spatialPhase (Real.sqrt (p/(N:ℝ)) • ξ) (midpointDisplacement z.2.2 z.1) - c)
      ∂(stationaryEscapeLaw d p).prod ((geometricStepLaw s N).prod (geometricStepLaw s N)))
      atTop (𝓝 0) := by
  intro c
  have hp (v : Port d) := physicalPortHistory_tendsto_of_allPortAmplitudes
    L M K slope rank hr hb p hd hesc htight boxes hex ξ a ha h28 s hs v u hu J hJ
  have ht := (tendsto_finsetSum Finset.univ fun v _ => hp v).div_const (Fintype.card (Port d) : ℂ)
  simp only [Finset.sum_const,nsmul_zero,zero_div] at ht
  refine ht.congr fun N => ?_
  let η := geometricStepLaw s N
  letI : IsProbabilityMeasure η := geometricStepLaw_isProbability s hs N
  let f (z : CenteredState d × (ℕ × ℕ)) :=
    J N (physicalPastPrefix (0,z.1.2) ⌊u*(N:ℝ)⌋₊ z.1.1) *
      (spatialPhase (Real.sqrt (p/(N:ℝ)) • ξ) (midpointDisplacement z.2.2 z.1) - c)
  have hf : Measurable f := by
    apply measurable_from_prod_countable_left
    intro k
    refine Measurable.mul ?_ (((continuous_spatialPhase _).measurable.comp
      (measurable_midpointDisplacement k.2)).sub measurable_const)
    apply measurable_from_prod_countable_left
    intro v
    exact (measurable_of_countable (J N)).comp
      (measurable_pi_iff.mpr fun j => measurable_stateAtInt (0,v) (-(j.val:ℤ)))
  have hb : ∀ z, ‖f z‖ ≤ 1+‖c‖ := by
    intro z
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hJ N _)).trans
      (by simpa only [norm_spatialPhase] using (norm_sub_le
        (spatialPhase (Real.sqrt (p/(N:ℝ)) • ξ) (midpointDisplacement z.2.2 z.1)) c))
  exact (stationaryClock_integral_eq_portAverage p hd (η.prod η) f hf (1+‖c‖) hb).symm

end
end LorentzMirror.Homogenization
