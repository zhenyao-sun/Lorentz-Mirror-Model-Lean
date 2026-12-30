module

public import Lorentz.Transport.ChosenAboveBand
public import Lorentz.Transport.ChosenBelowBandGlobal

@[expose] public section

namespace Lorentz.Transport

open Exposure ScaleParameterBudget MeasureTheory Network.PhysicalEnergy Filter Set
open scoped Classical ENNReal Topology

variable {q : ℝ} {hq : 0 < q ∧ q < 1} {n : ℕ → ℕ} {j : ℕ}

local notation "M" => moderate q hq n
local notation "L" => blockSide q hq n
local notation "d" => mesh q hq n

private theorem chosenRegionalCost_eq_cutBins (input : EnergyInput q hq n j) (code : Dart ↪ ℕ)
    (s : ℝ) (a : SquareSample (square input.anchor (energyRadius n j))) (bins : Set ℕ) :
    regionalTransportCost a code (energyGeometry q hq n input.anchor j) input.exterior
      (depthScoreCap (M j)) bins (square input.anchor (energyRadius n j)) =
        regionalTransportCost a code (energyGeometry q hq n input.anchor j) input.exterior
          (depthScoreCap (M j)) ((Finset.range (n j+3)).filter (fun v ↦ v ∈ bins) : Set ℕ)
          (square input.anchor (energyRadius n j)) := by
  classical
  let inside := square input.anchor (energyRadius n j)
  let ω := a.field input.exterior
  unfold regionalTransportCost
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext e
  simp only [Finset.mem_filter]
  refine and_congr_right (fun he ↦ ?_)
  have hData := (Finset.mem_filter.mp he).2
  obtain ⟨u,hu,hU⟩ := chosenCircuit_has_bin n j input.anchor ω e hData.1.1 hData.2.1
  constructor
  · rintro ⟨v,hv,hV⟩
    have heq := circuitInBin_index_unique hV hU
    exact ⟨v,Finset.mem_filter.mpr ⟨heq.symm ▸ hu,hv⟩,hV⟩
  · rintro ⟨v,hv,hV⟩
    exact ⟨v,(Finset.mem_filter.mp hv).2,hV⟩

set_option maxHeartbeats 650000 in
/-- The expected below-band cost is exactly the finite sum of actual
circuit-bin costs below the cutoff, with the same law as the drift. -/
theorem chosenExpectedCircuitBelow_eq_bins (input : EnergyInput q hq n j) (code : Dart ↪ ℕ)
    {s : ℝ} (hs : startTime q hq n j ≤ s) (hm : 0 < M j) :
    chosenExpectedCircuitBelow input code s =
      ∑ v ∈ (Finset.range (n j+3)).filter
        (fun v ↦ (2 : ℝ)^v < proximity q hq n j s * (M j)^(-(1/10 : ℝ))),
        chosenExpectedCircuitBin input code s v := by
  classical
  let inside := square input.anchor (energyRadius n j)
  let geo := energyGeometry q hq n input.anchor j
  let cap := depthScoreCap (M j)
  let bins : Set ℕ := {v | (2 : ℝ)^v < proximity q hq n j s * (M j)^(-(1/10 : ℝ))}
  let V := (Finset.range (n j+3)).filter (fun v ↦ v ∈ bins)
  let sample := SquareSample.fromExposure input.sites inside input.exterior Finset.univ
    (centerDistance q hq n input.anchor j) (proximity q hq n j) (startTime q hq n j) s (alpha q hq n j)
  let μ := finiteExposureLaw input.sites input.exterior input.tile q hq input.mass input.cap
  let X := ExposureOutcome (Center q hq n j) input.sites
  let Y := SquareSample inside
  let T (v : ℕ) (a : Y) :=
    ∑ e ∈ (transportCircuits code inside a.active (a.field input.exterior) cap).filter
        (fun e ↦ circuitInBin (Geometry.circuitTrace (a.field input.exterior) e) v),
      circuitStarCharge (inside := inside) (active := a.active) geo (a.field input.exterior) e
  let S (a : Y) := regionalTransportCost a code geo input.exterior cap bins inside
  have hsamp : Measurable sample := SquareSample.measurable_fromExposure _ _ _ _ _ _ _ _ _
    hs (proximity_mono q hq n hm) (proximity_nonneg q hq n hm s) (alpha_nonneg q hq n j)
  have hLaw : input.law s = μ.map sample := rfl
  let : IsProbabilityMeasure (input.law s) := input.law_probability hm hs
  let : IsProbabilityMeasure μ := by
    constructor
    have h := Measure.map_apply (μ := μ) hsamp (MeasurableSet.univ : MeasurableSet (Set.univ : Set Y))
    rw [Set.preimage_univ,← hLaw,measure_univ] at h
    exact h.symm
  have hbin (v : ℕ) : chosenExpectedCircuitBin input code s v = ∫ o : X, (T v ∘ sample) o ∂μ := by
    unfold chosenExpectedCircuitBin
    apply integral_congr_ae
    exact ae_of_all _ (fun o ↦ physicalCircuitBin_eq_of_inside_agree
      (fun x hx ↦ (SquareSample.fromExposure_field_eq_of_mem _ _ _ _ _ _ _ _ _ o hx).symm)
      code cap v geo)
  change (∫ a, S a ∂input.law s) = ∑ v ∈ V, chosenExpectedCircuitBin input code s v
  rw [hLaw,integral_map hsamp.aemeasurable (measurable_of_finite _).aestronglyMeasurable]
  simp_rw [hbin]
  rw [← integral_finsetSum V (fun v _ ↦ integrable_finite_test μ sample hsamp (T v))]
  apply integral_congr_ae
  exact ae_of_all _ (fun o ↦ (chosenRegionalCost_eq_cutBins input code s (sample o) bins).trans
    (circuitBinSum_eq_cutRegionalCost (sample o) code geo input.exterior cap V).symm)

/-- The below-band and above-band sums exhaust the chosen outside cost,
using the checked lower cutoff relative to the physical mesh. -/
theorem chosenExpectedCircuitOutside_eq_below_add_above (input : EnergyInput q hq n j)
    (code : Dart ↪ ℕ) {s : ℝ} (hm : 0 < M j) (hs : startTime q hq n j ≤ s)
    (hl : d j ≤ proximity q hq n j s * (M j)^(-(1/10 : ℝ)))
    (hu : proximity q hq n j s * (M j)^(-(1/10 : ℝ)) ≤ L j s) :
    chosenExpectedCircuitOutside input code s =
      chosenExpectedCircuitBelow input code s + chosenExpectedCircuitAbove input code s := by
  classical
  let l := proximity q hq n j s * (M j)^(-(1/10 : ℝ))
  let V := Finset.range (n j+3)
  let B := V.filter (fun v ↦ (2:ℝ)^v < l)
  let A := V.filter (fun v ↦ L j s < (2:ℝ)^v)
  have hp : (M j)^(6 : ℝ) = (M j)^(6 : ℕ) := Real.rpow_natCast _ 6
  have hd : Disjoint B A := Finset.disjoint_left.mpr (fun v hv hw ↦
    (not_lt_of_ge (hu.trans (Finset.mem_filter.mp hw).2.le)) (Finset.mem_filter.mp hv).2)
  have he : V \ chosenTransportBand q hq n j s = B ∪ A := by
    ext v
    simp only [B,A,Finset.mem_sdiff,Finset.mem_union,Finset.mem_filter]
    constructor
    · rintro ⟨hv,hv'⟩
      by_cases hLo : (2 : ℝ)^v < l
      · exact Or.inl ⟨hv,hLo⟩
      · have hV : selectedMeshIndex q hq n j ≤ v := by
          apply (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
          exact hl.trans (le_of_not_gt hLo)
        have hvU : v ≤ n j + 2 := by
          have hvR := Finset.mem_range.mp hv
          omega
        right
        refine ⟨hv,lt_of_not_ge (fun hHi ↦ hv' (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hV,hvU⟩,
          le_of_not_gt hLo,?_⟩))⟩
        simpa only [blockSide,hp] using hHi
    · rintro (⟨hv,hLo⟩ | ⟨hv,hHi⟩)
      · exact ⟨hv,fun h ↦ (not_lt_of_ge (Finset.mem_filter.mp h).2.1) hLo⟩
      · refine ⟨hv,fun h ↦ not_lt_of_ge ?_ hHi⟩
        simpa only [blockSide,hp] using (Finset.mem_filter.mp h).2.2
  rw [chosenExpectedCircuitBelow_eq_bins input code hs hm]
  change (∑ v ∈ V \ chosenTransportBand q hq n j s, chosenExpectedCircuitBin input code s v) =
    (∑ v ∈ B, chosenExpectedCircuitBin input code s v) + ∑ v ∈ A, chosenExpectedCircuitBin input code s v
  rw [he,Finset.sum_union hd]

/-- The entire actual cost outside the window of transport scales is
an inverse-cubic error relative to the physical expected energy. -/
theorem chosenExpectedCircuitOutside_eventually_le
    (h : Tendsto (fun j ↦ packing q hq n j / heightBudget (n j)) atTop atTop)
    (input : ∀ j, EnergyInput q hq n j) (code : Dart ↪ ℕ)
    (htile : ∀ j (i : Center q hq n j) x, x ∈ ((input j).tile i).sites →
      dist (ArmCollisionSums.tileCenter (input j).anchor (selectedMeshIndex q hq n j) i.val).toPoint x.toPoint ≤
        d j)
    (hcap : ∀ j ω i, (∑ x ∈ ((input j).tile i).sites, ((input j).tile i).siteMass q (input j).mass ω x) ≤ 1)
    {Cwire cwire : ℝ} (hCwire : 0 ≤ Cwire) (hcwire : 0 < cwire)
    (hwire : ∀ᶠ j in atTop, ∀ s, startTime q hq n j ≤ s → s ≤ endTime q hq n j →
      (input j).law s (chosenWireFailure (input j).exterior (L j s / M j)) ≤
        ENNReal.ofReal (Cwire * Real.exp (-cwire * (M j)^2))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j in atTop, ∀ s, startTime q hq n j ≤ s → s ≤ endTime q hq n j →
      chosenExpectedCircuitOutside (input j) code s ≤ C * ((M j)^3)⁻¹ * (input j).expectedEnergy s := by
  let C₁ : ℝ := 162 * (4+20*14401) * (2*9^2 + 2*61^2 + 4312*12^2) +
    41472 * (1+Cwire)
  refine ⟨C₁ + 2304 * Cwire, by unfold C₁; positivity, ?_⟩
  have hM := moderate_tendsto q hq n (packing_tendsto q hq n h)
  filter_upwards [chosenExpectedCircuitBelow_eventually_le h input code htile hcap hCwire hcwire hwire,
    chosenExpectedCircuitAbove_eventually_le h input code hCwire hcwire hwire,
    chosenBand_mesh_le_eventually q hq n h, hM.eventually_ge_atTop 2, time_order_eventually q hq n h]
    with j hlow hupl hmesh hm ht
  intro s hs hst
  have hm₁ : 1 ≤ M j := (by norm_num : (1:ℝ) ≤ 2).trans hm
  have hm₀ := zero_lt_one.trans_le hm₁
  have hα : (M j)^(-(1/10 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hm₁ (by norm_num)
  have hg := proximity_nonneg q hq n hm₀ s
  have hhalo := chosenResampling_activity_halo_le hs (ht.1.trans hs) hm
  have hd : 0 ≤ d j := by unfold mesh; positivity
  have hU : proximity q hq n j s * (M j)^(-(1/10 : ℝ)) ≤ L j s :=
    (mul_le_of_le_one_right hg hα).trans
      (by linarith only [hhalo,hd,mul_nonneg (alpha_nonneg q hq n j) hg])
  rw [chosenExpectedCircuitOutside_eq_below_add_above (input j) code hm₀ hs (hmesh s) hU]
  exact (add_le_add (hlow s hs hst) (hupl s hs hst)).trans_eq (by unfold C₁; ring)

end Lorentz.Transport
