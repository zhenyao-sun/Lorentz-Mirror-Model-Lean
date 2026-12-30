module

public import Lorentz.Transport.CircuitWireBound
public import Lorentz.Transport.CircuitCutLocality
public import Lorentz.Transport.ChosenCircuitDrift
public import Lorentz.Transport.ChosenBelowBand

@[expose] public section

namespace Lorentz.Transport

open Exposure Geometry Network.PhysicalEnergy ScaleParameterBudget MeasureTheory Filter Set
open scoped Classical ENNReal Topology

variable {q : ℝ} {hq : 0 < q ∧ q < 1} {n : ℕ → ℕ} {j : ℕ}

local notation "M" => moderate q hq n
local notation "L" => blockSide q hq n
local notation "Cen" => Center q hq n

/-- The actual sum of circuit-star contributions above the dyadic
transport band. -/
noncomputable def chosenExpectedCircuitAbove (input : EnergyInput q hq n j)
    (code : Dart ↪ ℕ) (s : ℝ) : ℝ :=
  ∑ v ∈ (Finset.range (n j+3)).filter (fun v ↦ L j s < (2 : ℝ)^v),
    chosenExpectedCircuitBin input code s v

theorem circuitBinSum_eq_cutRegionalCost {inside : Finset Vertex} (a : SquareSample inside)
    (code : Dart ↪ ℕ) (geo : Network.PhysicalEnergy.Geometry) (exterior : Config)
    (cap : ℕ) (V : Finset ℕ) :
    (∑ v ∈ V, ∑ tag ∈ (transportCircuits code inside a.active (a.field exterior) cap).filter
      (fun tag ↦ circuitInBin (circuitTrace (a.field exterior) tag) v),
        circuitStarCharge (inside := inside) (active := a.active) geo (a.field exterior) tag) =
      regionalTransportCost a code geo exterior cap (V : Set ℕ) inside := by
  classical
  let ω := a.field exterior
  let C := transportCircuits code inside a.active ω cap
  unfold regionalTransportCost
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm (s := V)]
  apply Finset.sum_congr rfl
  intro tag _
  have he : (∑ x : Active inside a.active,
        if x.val ∈ inside ∧ x.val ∈ circuitActiveHeads a.active (circuitTrace ω tag) then
          H geo ω x else 0) = circuitStarCharge (inside := inside) (active := a.active) geo ω tag := by
    unfold circuitStarCharge
    apply Finset.sum_congr rfl
    intro x _
    congr 1
    exact propext (and_iff_right (Finset.mem_inter.mp x.property).1)
  rw [he]
  split
  · rename_i hx
    obtain ⟨v,hv,hbin⟩ := hx
    rw [Finset.sum_eq_single v]
    · rw [if_pos hbin]
    · exact fun w _ hw ↦ if_neg (fun hb ↦ hw (circuitInBin_index_unique hb hbin))
    · exact fun h ↦ (h hv).elim
  · rename_i hx
    apply Finset.sum_eq_zero
    intro v hv
    exact if_neg (fun h ↦ hx ⟨v,hv,h⟩)

set_option maxHeartbeats 850000 in
/-- All full-bond wires shorter than the window span exclude any capped
circuit above the transport band. The exceptional expected cost is at
most the actual wire-failure probability times the uniform star bound. -/
theorem chosenExpectedCircuitAbove_le_wireFailure (input : EnergyInput q hq n j)
    (code : Dart ↪ ℕ) {s : ℝ} (hs : startTime q hq n j ≤ s)
    (hM : 0 < M j) (hb : selectedMeshIndex q hq n j ≤ n j)
    (hcap : 4 * ((depthScoreCap (M j) : ℝ) + 1) ≤ M j) :
    chosenExpectedCircuitAbove input code s ≤
      (256 * (Fintype.card (Cen j) : ℝ)) *
        (input.law s (chosenWireFailure input.exterior (L j s / M j))).toReal := by
  classical
  let r := energyRadius n j
  let inside := square input.anchor r
  let geo := energyGeometry q hq n input.anchor j
  let cap := depthScoreCap (M j)
  let V := (Finset.range (n j+3)).filter (fun v ↦ L j s < (2 : ℝ)^v)
  let sample := SquareSample.fromExposure input.sites inside input.exterior Finset.univ
    (centerDistance q hq n input.anchor j) (proximity q hq n j) (startTime q hq n j) s (alpha q hq n j)
  let μ := finiteExposureLaw input.sites input.exterior input.tile q hq input.mass input.cap
  let X := ExposureOutcome (Cen j) input.sites
  let Y := SquareSample inside
  let E : Set Y := chosenWireFailure input.exterior (L j s / M j)
  let test (v : ℕ) (a : Y) :=
    ∑ e ∈ (transportCircuits code inside a.active (a.field input.exterior) cap).filter
        (fun e ↦ circuitInBin (circuitTrace (a.field input.exterior) e) v),
      circuitStarCharge (inside := inside) (active := a.active) geo (a.field input.exterior) e
  let cost (a : Y) := regionalTransportCost a code geo input.exterior cap (V : Set ℕ) inside
  let B : ℝ := 256 * (Fintype.card (Cen j) : ℝ)
  have hsample : Measurable sample := SquareSample.measurable_fromExposure _ _ _ _ _ _ _ _ _
    hs (proximity_mono q hq n hM) (proximity_nonneg q hq n hM s) (alpha_nonneg q hq n j)
  have hLaw : input.law s = μ.map sample := rfl
  letI : IsProbabilityMeasure (input.law s) := input.law_probability hM hs
  letI : IsProbabilityMeasure μ := by
    constructor
    have h := Measure.map_apply (μ := μ) hsample (MeasurableSet.univ : MeasurableSet (Set.univ : Set Y))
    rw [Set.preimage_univ,← hLaw,measure_univ] at h
    exact h.symm
  have hsum : chosenExpectedCircuitAbove input code s = ∫ o : X, cost (sample o) ∂μ := by
    have hop (v : ℕ) : chosenExpectedCircuitBin input code s v = ∫ o : X, (test v ∘ sample) o ∂μ := by
      unfold chosenExpectedCircuitBin
      apply integral_congr_ae
      exact ae_of_all _ (fun o ↦
        physicalCircuitBin_eq_of_inside_agree
          (fun x hx ↦ (SquareSample.fromExposure_field_eq_of_mem _ _ _ _ _ _ _ _ _ o hx).symm)
          code cap v geo)
    unfold chosenExpectedCircuitAbove
    simp_rw [hop]
    rw [← integral_finsetSum V (fun v _ ↦ integrable_finite_test μ sample hsample (test v))]
    exact integral_congr_ae (ae_of_all _ (fun o ↦
      circuitBinSum_eq_cutRegionalCost (sample o) code geo input.exterior cap V))
  have hspan : 0 ≤ L j s / M j := by
    unfold blockSide lambda scale mesh
    exact div_nonneg (mul_nonneg (pow_nonneg hM.le _) (mul_nonneg (by positivity) (Real.exp_nonneg _))) hM.le
  have hwidth : 4 * ((cap : ℝ)+1) * (L j s / M j) ≤ L j s := by
    calc
      _ ≤ M j * (L j s / M j) := mul_le_mul_of_nonneg_right hcap hspan
      _ = _ := by field_simp
  have hmesh : (geo.mesh : ℝ) ≤ geo.side := by
    apply le_trans _ (energyGeometry_side_ge q hq n input.anchor j)
    simp only [geo,energyGeometry,finalSide,Int.cast_pow,Int.cast_ofNat]
    exact pow_le_pow_right₀ (by norm_num) hb
  have hpoint (o : X) : cost (sample o) ≤ E.indicator (fun _ ↦ B) (sample o) := by
    by_cases he : sample o ∈ E
    · rw [indicator_of_mem he]
      exact (regionalTransportCost_le_two_stars _ _ _ _ _ _ _).trans
        ((mul_le_mul_of_nonneg_left (physicalRegionalStar_fromExposure_le input.anchor r geo rfl
          hmesh input.sites inside input.exterior Finset.univ _ _ _ _ _ o) (by norm_num)).trans_eq
            (by simp [B]; ring))
    · rw [indicator_of_notMem he]
      have hgood (w : WireEnd inside (sample o).active) :
          ¬ w.hasSpan ((sample o).field input.exterior) 0 1 (L j s / M j) :=
        fun h ↦ he ⟨w,h⟩
      unfold cost regionalTransportCost
      apply (Finset.sum_eq_zero (fun tag ht ↦ ?_)).le
      simp only [Finset.mem_filter] at ht
      obtain ⟨htag,v,hv,hbin⟩ := ht
      have hbin' : L j s < (2 : ℝ)^v := (Finset.mem_filter.mp hv).2
      have hd := transportCircuit_diameter_le_wireCap ((sample o).field input.exterior)
        code cap tag hspan hgood htag
      obtain ⟨_,⟨i,u,hu,rfl⟩,_,⟨k,t,ht,rfl⟩,hh⟩ := hbin.1
      let trace := circuitTrace ((sample o).field input.exterior) tag
      have hle := hd (trace.get i) (List.get_mem _ i) (trace.get k) (List.get_mem _ k) u
        (by simpa [TraceSegment.lower,TraceSegment.upper] using hu)
        t (by simpa [TraceSegment.lower,TraceSegment.upper] using ht)
      exact (not_lt_of_ge ((hh.trans hle).trans hwidth) hbin').elim
  have hE : MeasurableSet E := (Set.to_countable _).measurableSet
  rw [hsum]
  calc
    _ ≤ ∫ o : X, E.indicator (fun _ ↦ B) (sample o) ∂μ :=
      integral_mono (integrable_finite_test μ sample hsample cost)
        (integrable_finite_test μ sample hsample (E.indicator (fun _ ↦ B))) hpoint
    _ = ∫ a : Y, E.indicator (fun _ ↦ B) a ∂input.law s := by
      rw [hLaw, integral_map hsample.aemeasurable (measurable_of_finite _).aestronglyMeasurable]
    _ = _ := by rw [integral_indicator_const B hE, smul_eq_mul, mul_comm]; rfl

/-- For the divergent maximizing sequence the actual exponential
wire tail absorbs the number of centers and leaves an inverse-cubic
error relative to expected energy. -/
theorem chosenExpectedCircuitAbove_eventually_le
    (h : Tendsto (fun j ↦ packing q hq n j / heightBudget (n j)) atTop atTop)
    (input : ∀ j, EnergyInput q hq n j) (code : Dart ↪ ℕ)
    {Cwire cwire : ℝ} (hC : 0 ≤ Cwire) (hc : 0 < cwire)
    (hwire : ∀ᶠ j in atTop, ∀ s, startTime q hq n j ≤ s → s ≤ endTime q hq n j →
      (input j).law s (chosenWireFailure (input j).exterior (L j s / M j)) ≤
        ENNReal.ofReal (Cwire * Real.exp (-cwire * (M j)^2))) :
    ∀ᶠ j in atTop, ∀ s, startTime q hq n j ≤ s → s ≤ endTime q hq n j →
      chosenExpectedCircuitAbove (input j) code s ≤
        (2304 * Cwire) * ((M j)^3)⁻¹ * (input j).expectedEnergy s := by
  have hM := moderate_tendsto q hq n (packing_tendsto q hq n h)
  have hlog3 := Real.log_pos (show (1 : ℝ) < 3 by norm_num)
  have hlog := (Asymptotics.isLittleO_iff.mp Real.isLittleO_log_id_atTop)
    (show 0 < Real.log 3 / 32 by positivity)
  have hlogM : ∀ᶠ j in atTop, ‖Real.log (M j)‖ ≤ Real.log 3 / 32 * ‖M j‖ := hM hlog
  have hdecay := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp hM).eventually_le_const
    (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [hwire, hlogM, hdecay,
    hM.eventually_ge_atTop (max 48 (3 / cwire)), lastIndex_eventually q hq n h,
    (logSide_div_mesh_div_moderate_tendsto q hq n h).eventually_le_const
      (show (0 : ℝ) < 1 by norm_num)] with j hw hlog hdec hm hi hratio
  intro s hs ht
  have hm48 : (48 : ℝ) ≤ M j := (le_max_left _ _).trans hm
  have hm1 : (1 : ℝ) ≤ M j := (by norm_num : (1 : ℝ) ≤ 48).trans hm48
  have hm0 := zero_lt_one.trans_le hm1
  have hca := depthScoreCap_log_le hm1
  have hlog' : Real.log (M j) ≤ (Real.log 3 / 32) * M j := by
    change ‖Real.log (M j)‖ ≤ _ at hlog
    exact (Real.le_norm_self _).trans (by simpa [Real.norm_eq_abs,abs_of_nonneg hm0.le] using hlog)
  have hcap : 4 * ((depthScoreCap (M j) : ℝ) + 1) ≤ M j := by
    have hbound : (4 / Real.log 3) * Real.log (M j) ≤ M j / 8 := by
      refine (mul_le_mul_of_nonneg_left hlog' (by positivity : 0 ≤ 4 / Real.log 3)).trans_eq ?_
      field_simp
      ring
    linarith only [hca,hbound,hm48]
  have hb : selectedMeshIndex q hq n j ≤ n j :=
    (meshIndex_le (selectedIndex q hq n j) (M j)).trans hi.1.le
  let R := finalSide n j / mesh q hq n j
  have hR : 0 < R := by unfold R finalSide mesh; positivity
  have hRexp : R ≤ Real.exp (M j) := by
    rw [← Real.log_le_log_iff hR (Real.exp_pos _), Real.log_exp]
    simpa using (div_le_iff₀ hm0).mp hratio
  have hce : 3 ≤ cwire * M j := by
    rw [mul_comm cwire]
    exact (div_le_iff₀ hc).mp ((le_max_right (48 : ℝ) (3 / cwire)).trans hm)
  have hce' := mul_le_mul_of_nonneg_right hce hm0.le
  have hpow : R^2 * Real.exp (-cwire * (M j)^2) ≤ ((M j)^3)⁻¹ := by
    calc
      _ ≤ (Real.exp (M j))^2 * Real.exp (-cwire * (M j)^2) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR.le hRexp 2) (Real.exp_nonneg _)
      _ = Real.exp (2 * M j - cwire * (M j)^2) := by
        rw [pow_two, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      _ ≤ Real.exp (-M j) := Real.exp_le_exp.mpr (by nlinarith only [hce'])
      _ ≤ ((M j)^3)⁻¹ := by
        rw [inv_eq_one_div,le_div_iff₀ (by positivity)]
        simpa [mul_comm] using hdec
  have hfail := ENNReal.toReal_mono (ENNReal.ofReal_ne_top) (hw s hs ht)
  rw [ENNReal.toReal_ofReal (mul_nonneg hC (Real.exp_nonneg _))] at hfail
  have hcenter : (Fintype.card (Cen j) : ℝ) ≤ 9 * R^2 := by
    simpa only [Finset.card_univ] using center_card q hq n j hb
  calc
    _ ≤ (256 * (Fintype.card (Cen j) : ℝ)) *
        ((input j).law s (chosenWireFailure (input j).exterior (L j s / M j))).toReal :=
      chosenExpectedCircuitAbove_le_wireFailure (input j) code hs hm0 hb hcap
    _ ≤ (256 * (9 * R^2)) * (Cwire * Real.exp (-cwire * (M j)^2)) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hcenter (by norm_num)) hfail
        ENNReal.toReal_nonneg (by positivity)
    _ = (2304 * Cwire) * (R^2 * Real.exp (-cwire * (M j)^2)) := by ring
    _ ≤ (2304 * Cwire) * ((M j)^3)⁻¹ := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ ≤ _ := le_mul_of_one_le_right (by positivity) ((input j).one_le_expectedEnergy hm0 hs)

end Lorentz.Transport
