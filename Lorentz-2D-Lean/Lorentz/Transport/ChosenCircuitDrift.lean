module

public import Lorentz.Transport.ChosenRemovalDrift
public import Lorentz.Transport.CircuitBandSum
public import Lorentz.Transport.ChosenIntegration

@[expose] public section

namespace Lorentz.Transport

open Exposure Geometry Network Network.PhysicalEnergy ScaleParameterBudget MeasureTheory Filter Set
open scoped Classical ENNReal Topology

variable {q : ℝ} {hq : 0 < q ∧ q < 1} {n : ℕ → ℕ} {j : ℕ}

/-- Actual expected star cost of the physical circuits in one diameter
bin, with the prescribed cutoff on active visits. -/
noncomputable def chosenExpectedCircuitBin (input : EnergyInput q hq n j) (code : Dart ↪ ℕ)
    (s : ℝ) (v : ℕ) : ℝ :=
  let inside := square input.anchor (energyRadius n j)
  let geo := energyGeometry q hq n input.anchor j
  let cap := depthScoreCap (moderate q hq n j)
  let sample := SquareSample.fromExposure input.sites inside input.exterior Finset.univ
    (centerDistance q hq n input.anchor j) (proximity q hq n j) (startTime q hq n j) s (alpha q hq n j)
  ∫ a, let ω := fill input.sites input.exterior a.1
    ∑ tag ∈ (transportCircuits code inside (sample a).active ω cap).filter
        (fun tag ↦ circuitInBin (circuitTrace ω tag) v),
      circuitStarCharge (inside := inside) (active := (sample a).active) geo ω tag
    ∂finiteExposureLaw input.sites input.exterior input.tile q hq input.mass input.cap

/-- Actual expected circuit-star cost outside the chosen band. -/
noncomputable def chosenExpectedCircuitOutside (input : EnergyInput q hq n j) (code : Dart ↪ ℕ) (s : ℝ) : ℝ :=
  ∑ v ∈ Finset.range (n j+3) \ chosenTransportBand q hq n j s,
    chosenExpectedCircuitBin input code s v

theorem chosenExpectedCircuitTotal_eq_band (input : EnergyInput q hq n j) (code : Dart ↪ ℕ) {s : ℝ}
    (hM : 0 < moderate q hq n j) (hs : startTime q hq n j ≤ s) :
    chosenExpectedCircuitTotal input code (depthScoreCap (moderate q hq n j)) s =
      chosenExpectedCircuitOutside input code s +
        ∑ v ∈ chosenTransportBand q hq n j s, chosenExpectedCircuitBin input code s v := by
  classical
  let inside := square input.anchor (energyRadius n j)
  let geo := energyGeometry q hq n input.anchor j
  let cap := depthScoreCap (moderate q hq n j)
  let sample := SquareSample.fromExposure input.sites inside input.exterior Finset.univ
    (centerDistance q hq n input.anchor j) (proximity q hq n j) (startTime q hq n j) s (alpha q hq n j)
  let μ := finiteExposureLaw input.sites input.exterior input.tile q hq input.mass input.cap
  let X := ExposureOutcome (Center q hq n j) input.sites
  let Y := (input.sites → Pairing) × SquareSample inside
  let test (a : X) : Y := (a.1,sample a)
  let cost (v : ℕ) (p : Y) := let ω := fill input.sites input.exterior p.1
    ∑ tag ∈ (transportCircuits code inside p.2.active ω cap).filter
        (fun tag ↦ circuitInBin (circuitTrace ω tag) v),
      circuitStarCharge (inside := inside) (active := p.2.active) geo ω tag
  let V := Finset.range (n j+3)
  let band := chosenTransportBand q hq n j s
  have hband : band ⊆ V := by
    intro v hv
    have hu := (Finset.mem_Icc.mp ((Finset.mem_filter.mp hv).1)).2
    exact Finset.mem_range.mpr (by omega)
  let : IsProbabilityMeasure μ := by
    constructor
    rw [show μ = finiteExposureLaw input.sites input.exterior input.tile q hq input.mass input.cap from rfl,
      finiteExposureLaw, Measure.bind_apply MeasurableSet.univ
        (measurable_of_finite _).aemeasurable]
    simp
  have hSample : Measurable sample := SquareSample.measurable_fromExposure _ _ _ _ _ _ _ _ _
    hs (proximity_mono q hq n hM) (proximity_nonneg q hq n hM s) (alpha_nonneg q hq n j)
  have hTest : Measurable test := measurable_fst.prodMk hSample
  have hI (v : ℕ) : Integrable (cost v ∘ test) μ := integrable_finite_test μ test hTest (cost v)
  have hpart (a : X) :
      physicalCircuitTotal (inside := inside) (active := (sample a).active)
          (fill input.sites input.exterior a.1) code cap geo = ∑ v ∈ V, cost v (test a) :=
    physicalCircuitTotal_eq_bins n j input.anchor (fill input.sites input.exterior a.1) (sample a).active code cap geo
  change (∫ a, physicalCircuitTotal (inside := inside) (active := (sample a).active)
        (fill input.sites input.exterior a.1) code cap geo ∂μ) =
      (∑ v ∈ V \ band, ∫ a, cost v (test a) ∂μ) + ∑ v ∈ band, ∫ a, cost v (test a) ∂μ
  simp_rw [hpart]
  have hsplit : (∫ a, ∑ v ∈ V, (cost v ∘ test) a ∂μ) =
      ∑ v ∈ V, ∫ a, (cost v ∘ test) a ∂μ :=
    integral_finsetSum V (fun v _ ↦ hI v)
  exact hsplit.trans (Finset.sum_sdiff hband).symm

/-- The chosen derivative inequality in the exact form required by the
time integration, with the true inside-band and outside-band costs. -/
theorem chosenLogEnergy_deriv_ae_band_le (input : EnergyInput q hq n j)
    (hanchor : input.anchor = 0) (hb : selectedMeshIndex q hq n j ≤ n j)
    (hpad : square 0 (1024*2^(n j)) ⊆ input.sites)
    (htile : ∀ (i : Center q hq n j) x, x ∈ (input.tile i).sites →
      dist (ArmCollisionSums.tileCenter input.anchor (selectedMeshIndex q hq n j) i.val).toPoint x.toPoint ≤
        mesh q hq n j)
    (hM : 1 ≤ moderate q hq n j) (hα : alpha q hq n j ≤ 1/8)
    (code : Dart ↪ ℕ) (hS : 0 ≤ startTime q hq n j) :
    let M := moderate q hq n j
    ∀ᵐ s : ℝ ∂volume, startTime q hq n j < s →
      deriv (fun t ↦ Real.log (input.expectedEnergy t)) s ≤
        8004 * ((M^2)⁻¹ + (chosenExpectedCircuitOutside input code s +
          ∑ v ∈ chosenTransportBand q hq n j s, chosenExpectedCircuitBin input code s v) / input.expectedEnergy s) := by
  intro M
  filter_upwards [chosenExpectedEnergy_log_deriv_ae_le input hanchor hb hpad htile hM hα code hS] with s h hs
  rw [← chosenExpectedCircuitTotal_eq_band input code (zero_lt_one.trans_le hM) hs.le]
  exact h hs

end Lorentz.Transport
