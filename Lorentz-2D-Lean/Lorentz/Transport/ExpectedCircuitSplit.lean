module

public import Lorentz.Transport.ExpectedContactCost

@[expose] public section

namespace Lorentz.Transport

open Exposure Geometry MeasureTheory ScaleParameterBudget Network.PhysicalEnergy
open scoped Classical ENNReal

private theorem ofReal_integral_split {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f g b : X → ℝ) (hf : Integrable f μ) (hg : Measurable g)
    (hG : ∀ x, 0 ≤ g x) (hB : ∀ x, 0 ≤ b x) (he : ∀ x, f x = g x + b x) :
    ENNReal.ofReal (∫ x, f x ∂μ) =
      (∫⁻ x, ENNReal.ofReal (g x) ∂μ) + (∫⁻ x, ENNReal.ofReal (b x) ∂μ) := by
  rw [ofReal_integral_eq_lintegral_ofReal hf
    (ae_of_all μ fun x ↦ (he x).symm ▸ add_nonneg (hG x) (hB x))]
  rw [← lintegral_add_left hg.ennreal_ofReal]
  exact lintegral_congr (fun x ↦ by
    change ENNReal.ofReal (f x) = _
    rw [he,ENNReal.ofReal_add (hG x) (hB x)])

variable {q : ℝ} {hq : 0 < q ∧ q < 1} {n : ℕ → ℕ} {j : ℕ}

local notation "I" => Center q hq n j
local notation "Exposure" => ExposureOutcome I

set_option maxHeartbeats 650000 in
/-- The expected circuit-bin cost separates exactly into the
exceptional trial charge and the remaining good source-atom charge. -/
theorem chosenExpectedCircuitBin_ofReal_eq_good_add_bad (input : EnergyInput q hq n j)
    (code : Dart ↪ ℕ) (s : ℝ) (v count : ℕ) (hs : startTime q hq n j ≤ s)
    (hM : 0 < moderate q hq n j) :
    let inside := square input.anchor (energyRadius n j)
    let μ := finiteExposureLaw input.sites input.exterior input.tile q hq input.mass input.cap
    let sample := SquareSample.fromExposure input.sites inside input.exterior Finset.univ
      (centerDistance q hq n input.anchor j) (proximity q hq n j)
      (startTime q hq n j) s (alpha q hq n j)
    ENNReal.ofReal (chosenExpectedCircuitBin input code s v) =
      (∫⁻ o, ENNReal.ofReal (goodContactCircuitCharge input code s v count o.1 (sample o) o.2.2) ∂μ) +
      (∫⁻ o, ENNReal.ofReal (badContactCircuitCharge input code s v count o) ∂μ) := by
  classical
  intro inside μ sample
  let geo := energyGeometry q hq n input.anchor j
  let cap := depthScoreCap (moderate q hq n j)
  let data (o : Exposure input.sites) := (o.1,sample o)
  let binCost (y : (input.sites → Pairing) × SquareSample inside) :=
    let ω := fill input.sites input.exterior y.1
    ∑ tag ∈ (transportCircuits code inside y.2.active ω cap).filter
      (fun tag ↦ circuitInBin (circuitTrace ω tag) v), circuitStarCharge (inside := inside) (active := y.2.active) geo ω tag
  let good (o : Exposure input.sites) := goodContactCircuitCharge input code s v count o.1 (sample o) o.2.2
  let bad (o : Exposure input.sites) := badContactCircuitCharge input code s v count o
  have hsample : Measurable sample := SquareSample.measurable_fromExposure _ _ _ _ _ _ _ _ _
    hs (proximity_mono q hq n hM) (proximity_nonneg q hq n hM s) (alpha_nonneg q hq n j)
  have hData : Measurable data := measurable_fst.prodMk hsample
  let : IsProbabilityMeasure μ := ArmCollisionSums.finiteExposureLaw_isProbabilityMeasure
    input.sites input.exterior input.tile q hq input.mass input.cap
  have hInt : Integrable (binCost ∘ data) μ := integrable_finite_test μ data hData binCost
  have hClock : Measurable (fun o : Exposure input.sites ↦ o.2.2) := measurable_snd.comp measurable_snd
  let read (o : Exposure input.sites) : (input.sites → Pairing) × SquareSample inside × (I ⊕ I → ℝ) :=
    (o.1,sample o,o.2.2)
  have hRead : Measurable read := measurable_fst.prodMk (hsample.prodMk hClock)
  let cost (p : (input.sites → Pairing) × SquareSample inside × (I ⊕ I → ℝ)) :=
    goodContactCircuitCharge input code s v count p.1 p.2.1 p.2.2
  have hCost : Measurable cost := measurable_goodContactCircuitCharge input code s v count
  have hGood : Measurable good := by
    change Measurable (cost ∘ read)
    exact hCost.comp hRead
  have hStar (active : Finset Vertex) (ω : Config) (e : Dart) :
      0 ≤ circuitStarCharge (inside := inside) (active := active) geo ω e := by
    unfold circuitStarCharge H activeStar stepSq
    positivity
  have hG (o : Exposure input.sites) : 0 ≤ good o := by
    unfold good goodContactCircuitCharge
    exact Finset.sum_nonneg fun tag _ ↦ hStar _ _ tag
  have hB (o : Exposure input.sites) : 0 ≤ bad o := by
    unfold bad badContactCircuitCharge
    dsimp only
    exact Finset.sum_nonneg (fun _ _ ↦ Finset.sum_nonneg (fun _ _ ↦ by unfold H activeStar stepSq; positivity))
  have hEq (o : Exposure input.sites) : binCost (data o) = good o + bad o :=
    chosenCircuitBin_integrand_eq_good_add_bad input code s v count o
  exact ofReal_integral_split μ (binCost ∘ data) good bad hInt hGood hG hB hEq

end Lorentz.Transport
