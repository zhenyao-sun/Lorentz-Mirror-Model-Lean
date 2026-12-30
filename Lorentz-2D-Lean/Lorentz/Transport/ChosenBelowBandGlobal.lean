module

public import Lorentz.Transport.ChosenBelowBand
public import Lorentz.Transport.ChosenBoxCover
public import Lorentz.Transport.DepthEntry
public import Lorentz.Transport.RemovalTimeStep

@[expose] public section

namespace Lorentz.Transport

open Exposure ScaleParameterBudget MeasureTheory Network.PhysicalEnergy Filter Set
open scoped Classical ENNReal Topology

variable {q : ℝ} {hq : 0 < q ∧ q < 1} {n : ℕ → ℕ} {j : ℕ}

local notation "M" => moderate q hq n
local notation "L" => blockSide q hq n
local notation "d" => mesh q hq n
local notation "Cen" => Center q hq n

private theorem physicalStars_nonneg {inside active : Finset Vertex}
    (geo : Geometry) (ω : Config) (a : Active inside active) : 0 ≤ H geo ω a := by
  unfold H activeStar stepSq
  positivity

/-- Covering each active vertex suffices to sum the true regional
circuit charges, with repeated regional charges harmless. -/
theorem regionalTransportCost_le_sum_cover {inside : Finset Vertex}
    (a : SquareSample inside) (code : Dart ↪ ℕ) (geo : Geometry) (exterior : Config)
    (cap : ℕ) (bins : Set ℕ) (boxes : Finset Vertex) (region : Vertex → Finset Vertex)
    (hcover : ∀ x ∈ inside, ∃ b ∈ boxes, x ∈ region b) :
    regionalTransportCost a code geo exterior cap bins inside ≤
      ∑ b ∈ boxes, regionalTransportCost a code geo exterior cap bins (region b) := by
  classical
  unfold regionalTransportCost
  rw [Finset.sum_comm (s := boxes)]
  apply Finset.sum_le_sum
  intro e _
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm (s := boxes)]
  apply Finset.sum_le_sum
  intro x _
  obtain ⟨b,hb,hr⟩ := hcover x.val (Finset.mem_inter.mp x.property).1
  split
  · rename_i hx
    apply (le_of_eq ?_).trans (Finset.single_le_sum (f := fun t ↦
      if x.val ∈ region t ∧ x.val ∈ circuitActiveHeads a.active (Geometry.circuitTrace (a.field exterior) e)
      then H geo (a.field exterior) x else 0)
      (fun t _ ↦ by split <;> first | exact physicalStars_nonneg geo _ x | exact le_rfl) hb)
    rw [if_pos ⟨hr,hx.2⟩]
  · apply Finset.sum_nonneg
    intro b _
    split
    · exact physicalStars_nonneg geo _ x
    · rfl

private theorem regionalTransportCost_nonneg {inside : Finset Vertex}
    (a : SquareSample inside) (code : Dart ↪ ℕ) (geo : Geometry) (exterior : Config)
    (cap : ℕ) (bins : Set ℕ) (region : Finset Vertex) :
    0 ≤ regionalTransportCost a code geo exterior cap bins region :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun x _ ↦ physicalStars_nonneg geo _ x

/-- Expected whole-cut circuit charge for the physical bins below the
lower chosen transport cutoff. -/
noncomputable def chosenExpectedCircuitBelow (input : EnergyInput q hq n j)
    (code : Dart ↪ ℕ) (s : ℝ) : ℝ :=
  ∫ a, regionalTransportCost a code (energyGeometry q hq n input.anchor j) input.exterior
    (depthScoreCap (M j)) {v | (2 : ℝ)^v < proximity q hq n j s * (M j)^(-(1/10 : ℝ))}
    (square input.anchor (energyRadius n j)) ∂input.law s

theorem chosenBelowBand_patch_budget (input : EnergyInput q hq n j) {s : ℝ}
    (hs : 0 ≤ s) (ht : s ≤ endTime q hq n j) (hm : 2 ≤ M j) :
    let m := 4 * chosenResamplingStep q hq n j s
    let step := chosenResamplingPhysicalStep q hq n j s
    3 * L j s + L j s / M j ≤ d j * (m : ℝ) ∧
      5 * (m + 2) ≤ 30 * chosenResamplingStep q hq n j s ∧
      (m + 2 : ℕ) * d j ≤ (12 * (M j)^6) *
        min (energyGeometry q hq n input.anchor j).side (step : ℝ) ∧
      (m : ℝ) ≤ 8 * (M j)^6 * (finalSide n j / d j) := by
  intro m p
  let k := chosenResamplingStep q hq n j s
  have hk : 1 ≤ k := le_max_left _ _
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hm1 : 1 ≤ M j := (by norm_num : (1 : ℝ) ≤ 2).trans hm
  have hd : 0 < d j := by unfold mesh; positivity
  obtain ⟨hL,hU⟩ := chosenBlockSide_bounds hs ht hm1
  obtain ⟨hP,hP'⟩ := chosenResamplingPhysicalStep_bounds q hq n j s hL
  have hPosM : (0 : ℝ) ≤ (M j)^6 := by positivity
  have hOneM : (1 : ℝ) ≤ (M j)^6 := one_le_pow₀ hm1
  have hstep : (p : ℝ) = d j * (k : ℝ) := by simp [p,k,chosenResamplingPhysicalStep,mesh]
  have hmK : (m : ℝ) = 4 * (k : ℝ) := by simp [m,k]
  have hmK' : ((m+2 : ℕ) : ℝ) ≤ 6 * (k : ℝ) := by push_cast; linarith only [hmK,hkR]
  have hlarge : (p : ℝ) ≤ 2 * (M j)^6 * finalSide n j := by
    change (p : ℝ) ≤ L j s + d j at hP'
    linarith only [hP',hL,hU]
  have he : (m + 2 : ℕ) * d j ≤ 6 * (p : ℝ) := by
    rw [hstep]
    have hh := mul_le_mul_of_nonneg_right hmK' hd.le
    linarith only [hh]
  refine ⟨?_,?_,?_,?_⟩
  · have hspan := div_le_self (hd.le.trans hL) hm1
    change L j s ≤ (p : ℝ) at hP
    rw [hmK, show d j * (4 * (k : ℝ)) = 4 * (p : ℝ) by rw [hstep]; ring]
    linarith only [hspan,hP]
  · change 5 * (4 * k + 2) ≤ 30 * k
    omega
  · rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ 12 * (M j)^6)]
    apply le_min
    · exact he.trans ((mul_le_mul_of_nonneg_left hlarge (by norm_num)).trans
        ((by ring : 6 * (2 * (M j)^6 * finalSide n j) = (12 * (M j)^6) * finalSide n j).le.trans
          (mul_le_mul_of_nonneg_left (energyGeometry_side_ge q hq n input.anchor j) (by positivity))))
    · exact he.trans (mul_le_mul_of_nonneg_right (by linarith only [hOneM]) (Nat.cast_nonneg _))
  · rw [hmK,show 8 * (M j)^6 * (finalSide n j / d j) = (8 * (M j)^6 * finalSide n j) / d j by ring,
      le_div_iff₀ hd]
    have ht := mul_le_mul_of_nonneg_left hlarge (by norm_num : (0:ℝ) ≤ 4)
    rw [hstep] at ht
    linarith only [ht]


theorem physicalRegionalTrialBudget_nonneg {inside : Finset Vertex}
    (geo : Geometry) (exterior : Config) (region : Finset Vertex) (center : Vertex) (m : ℕ)
    (a : SquareSample inside) :
    0 ≤ physicalRegionalTrialBudget geo exterior region center m a := by
  unfold physicalRegionalTrialBudget reducedRegionalOrdinaryEnergy physicalResamplingBudget
    regionalResamplingGridEnergy regionalResamplingConnections
  apply add_nonneg
  · apply Finset.sum_nonneg
    intro axis _
    apply Finset.sum_nonneg
    intro e _
    split
    · exact mul_nonneg (Network.Wire.weight_nonneg _) (sq_nonneg _)
    · rfl
  · apply Finset.sum_nonneg
    intro axis _
    have hgrid : 0 ≤ ∑ k ∈ localCoarseWireKeys center (5 * m),
        let w := Network.PhysicalGrid.coarseWire (cells geo inside) axis
          (position geo axis geo.origin) ((geo.mesh : ℝ) / geo.side) k
        w.weight * w.step (fun z ↦ commonPhysicalLabel geo
          (minimizer (inside := inside) (active := a.active) geo axis (a.field exterior)) (.inl z))^2 :=
      Finset.sum_nonneg (fun _ _ ↦ mul_nonneg (Network.Wire.weight_nonneg _) (sq_nonneg _))
    have hw := geo.weak_nonneg
    positivity

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Summing the measured below-band scores over the rounded cut cover
charges the ordinary and weak-grid budgets at bounded multiplicity.
The additive patch term is allowed a polynomial enlargement when the
physical blocks exceed the energy square. -/
theorem chosenExpectedCircuitBelow_global_le
    (h : Tendsto (fun j ↦ packing q hq n j / heightBudget (n j)) atTop atTop) :
    ∀ᶠ j in atTop, ∀ (input : EnergyInput q hq n j) (code : Dart ↪ ℕ) (s : ℝ),
      0 ≤ s → startTime q hq n j ≤ s → s ≤ endTime q hq n j →
      26 ≤ M j → selectedMeshIndex q hq n j ≤ n j →
      (∀ (i : Cen j) x, x ∈ (input.tile i).sites →
        dist (ArmCollisionSums.tileCenter input.anchor (selectedMeshIndex q hq n j) i.val).toPoint x.toPoint ≤ d j) →
      (∀ ω i, (∑ x ∈ (input.tile i).sites, (input.tile i).siteMass q input.mass ω x) ≤ 1) →
      ∀ η : ℝ, 0 ≤ η →
      input.law s (chosenWireFailure input.exterior (L j s / M j)) ≤ ENNReal.ofReal η →
      let m := 4 * chosenResamplingStep q hq n j s
      let T := 3 * (2 * ((M j)^2 + 1) + (6 * Real.log (((2 * (m + 2) : ℕ) : ℝ) + 1) + 24))
      let K := max 1 (12 * (⌈(M j)^14⌉₊ : ℝ) * T)
      let budget := 2 * (9 : ℝ)^2 + 2 * (61 : ℝ)^2 + 4312 * (12 * (M j)^6)^2
      chosenExpectedCircuitBelow input code s ≤
        162 * (4 + 20*K) * (M j)^(-88 : ℝ) * budget * input.expectedEnergy s +
        512 * (Fintype.card (Cen j) : ℝ) * ((chosenResamplingBoxes input s).card : ℝ) *
          (Real.exp (-(M j)^2) + η) := by
  classical
  filter_upwards [chosenBelowBand_localCost_eventually_le q hq n h] with j hlocal
  intro input code s hs hstart ht hm hb htile hcap η hη hwire m T K C
  have hm2 : (2 : ℝ) ≤ M j := by linarith only [hm]
  have hm1 : (1 : ℝ) ≤ M j := by linarith only [hm]
  have hm0 : 0 < M j := zero_lt_one.trans_le hm1
  let inside := square input.anchor (energyRadius n j)
  let geo := energyGeometry q hq n input.anchor j
  let boxes := chosenResamplingBoxes input s
  let step := chosenResamplingPhysicalStep q hq n j s
  let box (b : Vertex) := input.anchor + resamplingBoxAnchor step b
  let score (b : Vertex) := chosenTrialRegion input (box b) (L j s)
  let region (b : Vertex) := chosenTrialRegion input (box b) (3 * L j s + L j s / M j)
  let cap := depthScoreCap (M j)
  let bins : Set ℕ := {v | (2 : ℝ)^v < proximity q hq n j s * (M j)^(-(1/10 : ℝ))}
  let sample := SquareSample.fromExposure input.sites inside input.exterior Finset.univ
    (centerDistance q hq n input.anchor j) (proximity q hq n j) (startTime q hq n j) s (alpha q hq n j)
  let X := ExposureOutcome (Cen j) input.sites
  let Y := SquareSample inside
  let μ := finiteExposureLaw input.sites input.exterior input.tile q hq input.mass input.cap
  let trial (b : Vertex) : Y → ℝ := physicalRegionalTrialBudget geo input.exterior (region b)
    (resamplingBoxAnchor (chosenResamplingStep q hq n j s) b) (m+2)
  let charge (b : Vertex) (a : Y) := regionalTransportCost a code geo input.exterior cap bins (score b)
  let total (a : Y) := regionalTransportCost a code geo input.exterior cap bins inside
  let P : ℝ := (4+20*K) * (81*(M j)^(-88 : ℝ))
  let E : ℝ := (128 * (Fintype.card (Cen j) : ℝ)) * (2*(Real.exp (-(M j)^2) + η))
  let F : Y → ℝ := SquareSample.fullEnergy geo input.exterior
  have hsample : Measurable sample := SquareSample.measurable_fromExposure _ _ _ _ _ _ _ _ _
    hstart (proximity_mono q hq n hm0) (proximity_nonneg q hq n hm0 s) (alpha_nonneg q hq n j)
  have hLaw : input.law s = μ.map sample := rfl
  let : IsProbabilityMeasure (input.law s) := input.law_probability hm0 hstart
  let : IsProbabilityMeasure μ := by
    constructor
    have he := Measure.map_apply (μ := μ) hsample
      (MeasurableSet.univ : MeasurableSet (Set.univ : Set Y))
    rw [Set.preimage_univ,← hLaw,measure_univ] at he
    exact he.symm
  obtain ⟨hreach,hpatch,hclip,_⟩ := chosenBelowBand_patch_budget input hs ht hm2
  obtain ⟨hL,_⟩ := chosenBlockSide_bounds hs ht hm1
  have hmesh : (geo.mesh : ℝ) ≤ geo.side := by
    apply le_trans _ (energyGeometry_side_ge q hq n input.anchor j)
    simp only [geo,energyGeometry,finalSide,Int.cast_pow,Int.cast_ofNat]
    exact pow_le_pow_right₀ (by norm_num) hb
  have hcount : 4 * (2 * (2 + 2) + 5)^2 ≤ (M j)^2 := by
    norm_num
    exact (by norm_num : (676 : ℝ) = 26^2).le.trans (pow_le_pow_left₀ (by norm_num) hm 2)
  have hcover (x : Vertex) (hx : x ∈ inside) : ∃ b ∈ boxes, x ∈ score b := by
    obtain ⟨b,hb,hd⟩ := chosenResamplingBoxes_covers input s hL x hx
    exact ⟨b,hb,Finset.mem_filter.mpr ⟨hx,hd⟩⟩
  have htrial (a : Y) : ∑ b ∈ boxes, trial b a ≤ C * F a := by
    apply chosenResampling_totalTrialBudget_le input s boxes 4 m 30 region a hL ?_ hpatch
      (chosenResamplingBoxes_center_mem input s) hclip
    intro b _ x hx
    have hx' := (Finset.mem_filter.mp hx).2
    exact hx'.trans (by norm_num; linarith only [div_le_self (show 0 ≤ L j s by
      exact (show 0 ≤ d j by unfold mesh; positivity).trans hL) hm1])
  have htrial0 (b : Vertex) (a : Y) : 0 ≤ trial b a :=
    physicalRegionalTrialBudget_nonneg _ _ _ _ _ _
  have htop (a : Y) : total a ≤ ∑ b ∈ boxes, charge b a :=
    regionalTransportCost_le_sum_cover a code geo input.exterior cap bins boxes score hcover
  have hInteg (f : Y → ℝ) : Integrable (f ∘ sample) μ := integrable_finite_test μ sample hsample f
  have hReal (f : Y → ℝ) (hf : ∀ a, 0 ≤ f a) :
      ENNReal.ofReal (∫ a, f a ∂input.law s) = ∫⁻ o : X, ENNReal.ofReal (f (sample o)) ∂μ := by
    rw [hLaw,integral_map hsample.aemeasurable (measurable_of_finite _).aestronglyMeasurable]
    exact ofReal_integral_eq_lintegral_ofReal (hInteg f) (ae_of_all _ (fun o ↦ hf (sample o)))
  have hSum (f : Vertex → Y → ℝ) (hf : ∀ b a, 0 ≤ f b a) :
      (∫⁻ o : X, ENNReal.ofReal (∑ b ∈ boxes, f b (sample o)) ∂μ) =
        ∑ b ∈ boxes, ∫⁻ o : X, ENNReal.ofReal (f b (sample o)) ∂μ := by
    simp_rw [ENNReal.ofReal_sum_of_nonneg (fun b _ ↦ hf b _)]
    apply lintegral_finsetSum
    exact fun b _ ↦ (measurable_of_finite (fun a ↦ ENNReal.ofReal (f b a))).comp hsample
  have hK : 0 ≤ K := zero_le_one.trans (le_max_left _ _)
  have hP : 0 ≤ P := by unfold P; positivity
  have hE : 0 ≤ E := by unfold E; positivity
  have hC : 0 ≤ C := by unfold C; positivity
  have hlocal' (b : Vertex) :
      (∫⁻ o : X, ENNReal.ofReal (charge b (sample o)) ∂μ) ≤
        2 * (ENNReal.ofReal P * (∫⁻ o : X, ENNReal.ofReal (trial b (sample o)) ∂μ) + ENNReal.ofReal E) := by
    have hl := hlocal input (box b) m s hs hstart hm2 hcount htile
      hcap hmesh hreach (ENNReal.ofReal η) hwire code cap
    dsimp only at hl
    simp only [energyGeometry,weak,inv_inv] at hl
    have hP' : ENNReal.ofReal (4+20*K) * ENNReal.ofReal (81*(M j)^(-88 : ℝ)) = ENNReal.ofReal P :=
      (ENNReal.ofReal_mul (by positivity)).symm
    have hE' : ENNReal.ofReal (128 * (Fintype.card (Cen j) : ℝ)) *
        (2 * (ENNReal.ofReal (Real.exp (-(M j)^2)) + ENNReal.ofReal η)) = ENNReal.ofReal E := by
      unfold E
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 128 * (Fintype.card (Cen j) : ℝ)), ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)),
        ENNReal.ofReal_add (Real.exp_nonneg _) hη, ENNReal.ofReal_ofNat]
    have hc : Network.PhysicalGrid.cellOf input.anchor ((2 : ℤ)^selectedMeshIndex q hq n j)
        (input.anchor + resamplingBoxAnchor step b) =
          resamplingBoxAnchor (chosenResamplingStep q hq n j s) b :=
      chosenResamplingAnchor_cell q hq n j s input.anchor b
    rw [hc] at hl
    change (∫⁻ o : X, ENNReal.ofReal (charge b (sample o)) ∂μ) ≤
      2 * (ENNReal.ofReal (4+20*K) * ENNReal.ofReal (81*(M j)^(-88 : ℝ)) *
        (∫⁻ o : X, ENNReal.ofReal (trial b (sample o)) ∂μ) +
        ENNReal.ofReal (128 * (Fintype.card (Cen j) : ℝ)) *
          (2 * (ENNReal.ofReal (Real.exp (-(M j)^2)) + ENNReal.ofReal η))) at hl
    rwa [hP',hE'] at hl
  have hfull : 0 ≤ input.expectedEnergy s := zero_le_one.trans (input.one_le_expectedEnergy hm0 hstart)
  have hfullpoint (a : Y) : 0 ≤ F a :=
    zero_le_one.trans (one_le_F _ _)
  have hUInt := hReal F hfullpoint
  have hEcost : 0 ≤ chosenExpectedCircuitBelow input code s := by
    unfold chosenExpectedCircuitBelow
    exact integral_nonneg (fun a ↦ regionalTransportCost_nonneg a _ _ _ _ _ _)
  have hcost := hReal total (fun a ↦ regionalTransportCost_nonneg a _ _ _ _ _ _)
  change ENNReal.ofReal (chosenExpectedCircuitBelow input code s) = _ at hcost
  have hRhs : 0 ≤ 2 * (P * (C * input.expectedEnergy s) + (boxes.card : ℝ) * E) := by positivity
  suffices hle : chosenExpectedCircuitBelow input code s ≤
      2 * (P * (C * input.expectedEnergy s) + (boxes.card : ℝ) * E) by
    apply hle.trans_eq
    unfold P C E boxes
    ring
  apply (ENNReal.ofReal_le_ofReal_iff hRhs).mp
  rw [hcost]
  calc
    _ ≤ ∫⁻ o : X, ENNReal.ofReal (∑ b ∈ boxes, charge b (sample o)) ∂μ :=
      lintegral_mono (fun o ↦ ENNReal.ofReal_le_ofReal (htop (sample o)))
    _ = _ := hSum charge (fun b a ↦ regionalTransportCost_nonneg a _ _ _ _ _ _)
    _ ≤ ∑ b ∈ boxes, 2 * (ENNReal.ofReal P *
        (∫⁻ o : X, ENNReal.ofReal (trial b (sample o)) ∂μ) + ENNReal.ofReal E) :=
      Finset.sum_le_sum (fun b _ ↦ hlocal' b)
    _ = 2 * (ENNReal.ofReal P * (∫⁻ o : X, ENNReal.ofReal (∑ b ∈ boxes, trial b (sample o)) ∂μ) +
        (boxes.card : ℝ≥0∞) * ENNReal.ofReal E) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← hSum trial htrial0,
        Finset.sum_const,nsmul_eq_mul]
    _ ≤ 2 * (ENNReal.ofReal P * (∫⁻ o : X, ENNReal.ofReal (C * F (sample o)) ∂μ) +
        (boxes.card : ℝ≥0∞) * ENNReal.ofReal E) := by
      gcongr with o
      exact htrial (sample o)
    _ = _ := by
      rw [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ← hReal (fun a ↦ C * F a) (fun a ↦ mul_nonneg hC (hfullpoint a)),
        integral_const_mul, ← ENNReal.ofReal_mul hP]
      change ENNReal.ofReal 2 *
        (ENNReal.ofReal (P * (C * input.expectedEnergy s)) + ENNReal.ofReal ((boxes.card : ℝ) * E)) = _
      rw [← ENNReal.ofReal_add (mul_nonneg hP (mul_nonneg hC hfull)) (mul_nonneg (Nat.cast_nonneg _) hE),
        ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ))]


private theorem chosenBelowBand_logCoefficient_le {x R meshLen : ℝ} (hx : 1 ≤ x)
    (hd : 0 < meshLen) (hdR : meshLen ≤ R) (hlog : Real.log (R/meshLen) ≤ x)
    (m : ℕ) (hm : (m : ℝ) ≤ 8 * x^6 * (R/meshLen)) :
    3 * (2 * (x^2 + 1) + (6 * Real.log (((2 * (m + 2) : ℕ) : ℝ) + 1) + 24)) ≤
      600 * x^2 := by
  have hx₀ := zero_lt_one.trans_le hx
  have hr : 1 ≤ R/meshLen := (one_le_div hd).2 hdR
  have hp : 1 ≤ x^6 * (R/meshLen) := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hx) hr
  have harg : (((2 * (m + 2) : ℕ) : ℝ) + 1) ≤ 21 * x^6 * (R/meshLen) := by
    push_cast
    linarith only [hm,hp]
  have htmp := Real.log_le_log (by positivity) harg
  rw [Real.log_mul (mul_ne_zero (by norm_num) (pow_ne_zero _ hx₀.ne')) (zero_lt_one.trans_le hr).ne',
    Real.log_mul (by norm_num) (pow_ne_zero _ hx₀.ne')] at htmp
  rw [Real.log_pow] at htmp
  have hlogx : Real.log x ≤ x := (Real.log_le_sub_one_of_pos hx₀).trans (sub_le_self _ zero_le_one)
  have hlog21 : Real.log 21 ≤ 21 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have hsq : x ≤ x^2 := by nlinarith only [sq_nonneg (x-1),hx]
  linarith only [htmp,hlog,hlogx,hlog21,hsq,hx]

set_option maxHeartbeats 900000 in
/-- The actual below-band contribution is an inverse-cubic error on the
entire chosen time window. Polynomial loss for large grid patches and
the count of all relevant boxes are absorbed by the physical tail. -/
theorem chosenExpectedCircuitBelow_eventually_le
    (h : Tendsto (fun j ↦ packing q hq n j / heightBudget (n j)) atTop atTop)
    (input : ∀ j, EnergyInput q hq n j) (code : Dart ↪ ℕ)
    (htile : ∀ j (i : Cen j) x, x ∈ ((input j).tile i).sites →
      dist (ArmCollisionSums.tileCenter (input j).anchor (selectedMeshIndex q hq n j) i.val).toPoint x.toPoint ≤ d j)
    (hcap : ∀ j ω i, (∑ x ∈ ((input j).tile i).sites, ((input j).tile i).siteMass q (input j).mass ω x) ≤ 1)
    {Cwire cwire : ℝ} (hCwire : 0 ≤ Cwire) (hcwire : 0 < cwire)
    (hwire : ∀ᶠ j in atTop, ∀ s, startTime q hq n j ≤ s → s ≤ endTime q hq n j →
      (input j).law s (chosenWireFailure (input j).exterior (L j s / M j)) ≤
        ENNReal.ofReal (Cwire * Real.exp (-cwire * (M j)^2))) :
    ∀ᶠ j in atTop, ∀ s, startTime q hq n j ≤ s → s ≤ endTime q hq n j →
      chosenExpectedCircuitBelow (input j) code s ≤
        (162 * (4+20*14401) * (2 * (9 : ℝ)^2 + 2 * (61 : ℝ)^2 + 4312 * 12^2) +
          41472 * (1+Cwire)) * ((M j)^3)⁻¹ * (input j).expectedEnergy s := by
  have hM := moderate_tendsto q hq n (packing_tendsto q hq n h)
  let a := min 1 cwire
  have ha : 0 < a := lt_min one_pos hcwire
  have ha₁ : a ≤ 1 := min_le_left _ _
  have ha₂ : a ≤ cwire := min_le_right _ _
  have hdecay := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp hM).eventually_le_const
    (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [chosenExpectedCircuitBelow_global_le h, hwire,
    hM.eventually_ge_atTop (max 26 (5/a)), lastIndex_eventually q hq n h, time_order_eventually q hq n h,
    (height_div_moderate_tendsto q hq n h).eventually_le_const (show (0 : ℝ) < 1 by norm_num), hdecay] with
      j hglobal hw hm hj htime hn hdec
  intro s hs ht
  have hm26 := (le_max_left (26:ℝ) (5/a)).trans hm
  have hm1 : 1 ≤ M j := by linarith only [hm26]
  have hm0 := zero_lt_one.trans_le hm1
  let x := M j
  let R := finalSide n j
  let D := d j
  have hD : 1 ≤ D := one_le_pow₀ (by norm_num)
  have hd := zero_lt_one.trans_le hD
  have hR : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hb : selectedMeshIndex q hq n j ≤ n j :=
    (meshIndex_le (selectedIndex q hq n j) x).trans hj.1.le
  have hdR : D ≤ R := pow_le_pow_right₀ (by norm_num) hb
  have hn' : (n j : ℝ) ≤ x := by
    exact ((div_le_iff₀ hm0).mp hn).trans_eq (one_mul _)
  have hlogR : Real.log R ≤ x := by
    unfold R finalSide
    rw [Real.log_pow]
    have hl₂ : Real.log 2 ≤ 1 := by
      simpa only [show (2:ℝ)-1 = 1 by norm_num] using Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) hl₂).trans hn'
  have hlog := (Real.log_le_log (div_pos (zero_lt_one.trans_le hR) hd)
    (div_le_self (zero_le_one.trans hR) hD)).trans hlogR
  have hRexp : R ≤ Real.exp x := by
    rw [← Real.log_le_log_iff (zero_lt_one.trans_le hR) (Real.exp_pos _),Real.log_exp]
    exact hlogR
  let m := 4 * chosenResamplingStep q hq n j s
  let T := 3 * (2 * (x^2+1) + (6*Real.log (((2*(m+2) : ℕ) : ℝ)+1)+24))
  let K := max 1 (12 * (⌈x^14⌉₊ : ℝ) * T)
  let B : ℝ := 2 * 9^2 + 2 * 61^2 + 4312 * (12 * x^6)^2
  let B₀ : ℝ := 2 * 9^2 + 2 * 61^2 + 4312 * 12^2
  let E := (input j).expectedEnergy s
  have hE := (input j).one_le_expectedEnergy hm0 hs
  have hs' : 0 ≤ s := htime.1.trans hs
  have hU := (chosenBelowBand_patch_budget (input j) hs' ht (by linarith only [hm26])).2.2.2
  have hT : T ≤ 600*x^2 := chosenBelowBand_logCoefficient_le hm1 hd hdR hlog m hU
  have hc : (⌈x^14⌉₊ : ℝ) ≤ 2 * x^14 := by
    have hceil := (Nat.ceil_lt_add_one (by positivity : 0 ≤ x^14)).le
    have h14 : 1 ≤ x^14 := one_le_pow₀ hm1
    linarith only [hceil,h14]
  have hT0 : 0 ≤ T := by
    have hlog : 0 ≤ Real.log (((2 * (m + 2) : ℕ) : ℝ) + 1) :=
      Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _))
    unfold T
    positivity
  have hK : K ≤ 14401 * x^16 := by
    apply max_le
    · have h16 : 1 ≤ x^16 := one_le_pow₀ hm1
      linarith only [h16]
    · calc
        _ ≤ (12*(2*x^14)) * (600*x^2) := mul_le_mul (mul_le_mul_of_nonneg_left hc (by norm_num)) hT
          hT0 (by positivity)
        _ = 14400 * x^16 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hB : B ≤ B₀*x^12 := by
    have h12 : 1 ≤ x^12 := one_le_pow₀ hm1
    unfold B B₀
    nlinarith only [h12]
  have hK' : 4 + 20*K ≤ (4+20*14401)*x^16 := by
    have h16 : 1 ≤ x^16 := one_le_pow₀ hm1
    linarith only [hK,h16]
  have hpow : x^16 * x^(-88 : ℝ) * x^12 ≤ (x^3)⁻¹ := by
    rw [show (-88 : ℝ) = -((88 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (zero_le_one.trans hm1), Real.rpow_natCast]
    rw [show x^16 * (x^88)⁻¹ * x^12 = ((x^60)⁻¹) by field_simp]
    apply inv_anti₀ (by positivity)
    exact pow_le_pow_right₀ hm1 (by norm_num)
  have hxc : 5 ≤ x*a := (div_le_iff₀ ha).mp ((le_max_right (26:ℝ) (5/a)).trans hm)
  have hexp (b : ℝ) (hb : a ≤ b) : R^4 * Real.exp (-b*x^2) ≤ (x^3)⁻¹ := by
    have hc := mul_le_mul_of_nonneg_right hxc (zero_le_one.trans hm1)
    have hab := mul_le_mul_of_nonneg_right hb (sq_nonneg x)
    calc
      _ ≤ (Real.exp x)^4 * Real.exp (-b*x^2) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans hR) hRexp 4) (Real.exp_nonneg _)
      _ = Real.exp (4*x - b*x^2) := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by nlinarith only [hc,hab])
      _ ≤ _ := by
        rw [inv_eq_one_div,le_div_iff₀ (by positivity)]
        simpa [x,mul_comm] using hdec
  have hboxN : ((chosenResamplingBoxes (input j) s).card : ℝ) ≤ 9 * R^2 := by
    have hr : (energyRadius n j : ℝ) ≤ R := by
      unfold energyRadius R finalSide
      push_cast
      exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
    have hh := chosenResamplingBoxes_card_le (input j) s
    have hcast : ((chosenResamplingBoxes (input j) s).card : ℝ) ≤ (2*(energyRadius n j : ℝ)+1)^2 := by
      exact_mod_cast hh
    exact hcast.trans ((pow_le_pow_left₀ (by positivity) (show 2*(energyRadius n j : ℝ)+1 ≤ 3*R by
      linarith only [hr,hR]) 2).trans_eq (by ring))
  have hcenterN : (Fintype.card (Cen j) : ℝ) ≤ 9 * R^2 := by
    have hc := center_card q hq n j hb
    exact (by simpa only [Finset.card_univ] using hc : (Fintype.card (Cen j) : ℝ) ≤ 9*(R/D)^2).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (div_le_self (by positivity) hD) 2) (by norm_num))
  let η := Cwire * Real.exp (-cwire*x^2)
  have hη : 0 ≤ η := by unfold η; positivity
  have hG := hglobal (input j) code s hs' hs ht hm26 hb (htile j) (hcap j) η hη (hw s hs ht)
  change chosenExpectedCircuitBelow (input j) code s ≤
    162 * (4 + 20*K) * x^(-88 : ℝ) * B * E +
      512 * (Fintype.card (Cen j) : ℝ) * ((chosenResamplingBoxes (input j) s).card : ℝ) *
        (Real.exp (-x^2) + η) at hG
  have hE0 := zero_le_one.trans hE
  have hFirst : 162 * (4 + 20*K) * x^(-88 : ℝ) * B * E ≤
      162 * (4+20*14401) * B₀ * ((x^3)⁻¹) * E := by
    calc
      _ ≤ 162 * ((4+20*14401)*x^16) * x^(-88 : ℝ) * (B₀*x^12) * E := by
        have hK0 : 0 ≤ K := zero_le_one.trans (le_max_left _ _)
        have hBnonneg : 0 ≤ B := by unfold B; positivity
        gcongr
      _ = (162 * (4+20*14401) * B₀) * (x^16*x^(-88 : ℝ)*x^12) * E := by ring
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by unfold B₀; positivity)) hE0
  have hSecond : 512 * (Fintype.card (Cen j) : ℝ) * ((chosenResamplingBoxes (input j) s).card : ℝ) *
        (Real.exp (-x^2) + η) ≤ 41472 * (1+Cwire) * ((x^3)⁻¹) * E := by
    calc
      _ ≤ 512 * (9*R^2) * (9*R^2) * (Real.exp (-x^2) + η) := by gcongr
      _ = 41472 * (R^4 * Real.exp (-1*x^2) + Cwire*(R^4 * Real.exp (-cwire*x^2))) := by unfold η; ring_nf
      _ ≤ 41472 * ((x^3)⁻¹ + Cwire*(x^3)⁻¹) :=
        mul_le_mul_of_nonneg_left (add_le_add (hexp 1 ha₁)
          (mul_le_mul_of_nonneg_left (hexp cwire ha₂) hCwire)) (by norm_num)
      _ = 41472 * (1+Cwire) * (x^3)⁻¹ := by ring
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hE
  exact hG.trans ((add_le_add hFirst hSecond).trans_eq (by unfold B₀ x E; ring))

end Lorentz.Transport
