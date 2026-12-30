module

public import Lorentz.Transport.ContactExceptionLocality
public import Lorentz.Transport.ChosenBelowBandGlobal

@[expose] public section

namespace Lorentz.Transport

open ArmCollisionSums Exposure Geometry MeasureTheory ScaleParameterBudget Function Filter Network.PhysicalEnergy
open scoped Classical ENNReal

variable {q : ℝ} {hq : 0 < q ∧ q < 1} {n : ℕ → ℕ} {j : ℕ}
local notation "M" => moderate q hq n
local notation "L" => blockSide q hq n
local notation "d" => mesh q hq n
local notation "Cen" => Center q hq n

private theorem contactTrial_patch_budget (input : EnergyInput q hq n j) {s : ℝ}
    (hs : 0 ≤ s) (ht : s ≤ endTime q hq n j) (hm : 2 ≤ M j) :
    let k := chosenResamplingStep q hq n j s
    let m := 18 * k
    let p := chosenResamplingPhysicalStep q hq n j s
    17 * L j s + L j s / M j ≤ d j * (m : ℝ) ∧
      5 * (m + 2) ≤ 100 * k ∧
      (m + 2 : ℕ) * d j ≤ (40 * (M j)^6) *
        min (energyGeometry q hq n input.anchor j).side (p : ℝ) ∧
      (m : ℝ) ≤ 36 * (M j)^6 * (finalSide n j / d j) := by
  intro k m p
  have hk : 1 ≤ k := le_max_left _ _
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hm₁ : 1 ≤ M j := by linarith only [hm]
  have hd : 0 < d j := by unfold mesh; positivity
  obtain ⟨hL,hU⟩ := chosenBlockSide_bounds hs ht hm₁
  obtain ⟨hP,hP'⟩ := chosenResamplingPhysicalStep_bounds q hq n j s hL
  have hstep : (p : ℝ) = d j * (k : ℝ) := by simp [p,k,chosenResamplingPhysicalStep,mesh]
  have hmK : (m : ℝ) = 18 * (k : ℝ) := by simp [m,k]
  have hmK' : ((m+2 : ℕ) : ℝ) ≤ 20 * (k : ℝ) := by push_cast; linarith only [hmK,hkR]
  have hL' : L j s ≤ (p : ℝ) := hP
  have hlarge : (p : ℝ) ≤ 2 * (M j)^6 * finalSide n j := by
    change (p : ℝ) ≤ L j s + d j at hP'
    linarith only [hP',hL,hU]
  have he : (m + 2 : ℕ) * d j ≤ 20 * (p : ℝ) := by
    rw [hstep]
    linarith only [mul_le_mul_of_nonneg_right hmK' hd.le]
  refine ⟨?_,?_,?_,?_⟩
  · have hspan := div_le_self (hd.le.trans hL) hm₁
    rw [hmK,show d j * (18 * (k : ℝ)) = 18 * (p : ℝ) by rw [hstep]; ring]
    linarith only [hspan,hL']
  · change 5 * (18*k+2) ≤ 100*k
    omega
  · rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ 40 * (M j)^6)]
    apply le_min
    · exact he.trans ((mul_le_mul_of_nonneg_left hlarge (by norm_num)).trans
        ((by ring : 20 * (2 * (M j)^6 * finalSide n j) = (40 * (M j)^6) * finalSide n j).le.trans
          (mul_le_mul_of_nonneg_left (energyGeometry_side_ge q hq n input.anchor j) (by positivity))))
    · exact he.trans (mul_le_mul_of_nonneg_right (by linarith only [one_le_pow₀ (n := 6) hm₁]) (Nat.cast_nonneg _))
  · rw [hmK,show 36 * (M j)^6 * (finalSide n j / d j) = (36 * (M j)^6 * finalSide n j) / d j by ring,
      le_div_iff₀ hd]
    have hh := mul_le_mul_of_nonneg_left hlarge (by norm_num : (0 : ℝ) ≤ 18)
    rw [hstep] at hh
    linarith only [hh]

noncomputable def contactTrialBoxCenter (input : EnergyInput q hq n j) (s : ℝ) (b : Vertex) : Vertex :=
  input.anchor + resamplingBoxAnchor (chosenResamplingPhysicalStep q hq n j s) b

noncomputable def contactTrialBoxBudget (input : EnergyInput q hq n j)
    (code : Dart ↪ ℕ) (b : Vertex) (v count : ℕ) (s : ℝ) : ℝ≥0∞ :=
  let geo := energyGeometry q hq n input.anchor j
  let inside := square input.anchor (energyRadius n j)
  let center := contactTrialBoxCenter input s b
  let window := chosenTrialRegion input center (14 * L j s)
  let score := chosenTrialRegion input center (L j s)
  let sample := SquareSample.fromExposure input.sites inside input.exterior Finset.univ
    (centerDistance q hq n input.anchor j) (proximity q hq n j) (startTime q hq n j) s (alpha q hq n j)
  let event := chosenContactException input code center window (energyRadius n j) v count s 16
  ∫⁻ o, event.indicator (fun p ↦ ENNReal.ofReal (physicalRegionalStar geo input.exterior score (sample p))) o
    ∂finiteExposureLaw input.sites input.exterior input.tile q hq input.mass input.cap

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The full in-band exception under the actual chosen law pays the
sum of physical regional trial budgets. The polynomial growth in the
patch and grid budgets is explicit, even if a block exceeds the cut. -/
theorem chosenContactTrialBoxBudget_sum_le
    (h : Tendsto (fun j ↦ packing q hq n j / heightBudget (n j)) atTop atTop)
    (hmax : ∀ j v, v ≤ n j → κ q hq v ≤ packing q hq n j) :
    ∃ ζ C : ℝ, 0 < ζ ∧ 0 ≤ C ∧
      ∀ᶠ j in atTop, ∀ (input : EnergyInput q hq n j) (code : Dart ↪ ℕ) (s : ℝ) (v : ℕ),
        v ∈ chosenTransportBand q hq n j s →
        input.anchor = 0 → square 0 (1024 * 2^(n j)) ⊆ input.sites →
        0 ≤ startTime q hq n j → startTime q hq n j ≤ s → s ≤ endTime q hq n j →
        82 ≤ M j → selectedMeshIndex q hq n j ≤ n j →
        (∀ (i : Cen j) x, x ∈ (input.tile i).sites →
          dist (tileCenter input.anchor (selectedMeshIndex q hq n j) i.val).toPoint x.toPoint ≤ d j) →
        (∀ ω i, (∑ x ∈ (input.tile i).sites, (input.tile i).siteMass q input.mass ω x) ≤ 1) →
        ∀ η : ℝ≥0∞, input.law s (chosenWireFailure input.exterior (L j s / M j)) ≤ η →
        let patch := 18 * chosenResamplingStep q hq n j s
        let T := 3 * (2 * ((M j)^2 + 1) + (6 * Real.log (((2*(patch+2) : ℕ) : ℝ)+1) + 24))
        let K := max 1 (12 * (⌈(M j)^14⌉₊ : ℝ) * T)
        let B := 2 * (37 : ℝ)^2 + 2 * (201 : ℝ)^2 + 4312 * (40 * (M j)^6)^2
        let boxes := chosenResamplingBoxes input s
        (∑ b ∈ boxes, contactTrialBoxBudget input code b v ⌈ζ * κ q hq v⌉₊ s) ≤
          ENNReal.ofReal ((4+20*K) * C * ((M j)^34)⁻¹ * B * input.expectedEnergy s) +
          (boxes.card : ℝ≥0∞) * (ENNReal.ofReal (128 * (Fintype.card (Cen j) : ℝ)) *
            (2 * (ENNReal.ofReal (Real.exp (-(M j)^2)) + η))) := by
  classical
  obtain ⟨ζ,C,hζ,hC,hbad⟩ := chosenContactException_eventually_le h hmax (A := 14) (radius := 16)
    (by norm_num) (by norm_num)
  refine ⟨ζ,C,hζ,hC,?_⟩
  filter_upwards [hbad,chosenTransportRouteUnits_eventually q hq n h 0] with j hbad hunit
  intro input code s v hv hanchor hpad hS hstart ht hm hb htile hcap η hw patch T K B boxes
  let inside := square input.anchor (energyRadius n j)
  let geo := energyGeometry q hq n input.anchor j
  let box := contactTrialBoxCenter input s
  let region (b : Vertex) := chosenTrialRegion input (box b) (17 * L j s + L j s / M j)
  let sample := SquareSample.fromExposure input.sites inside input.exterior Finset.univ
    (centerDistance q hq n input.anchor j) (proximity q hq n j) (startTime q hq n j) s (alpha q hq n j)
  let μ := finiteExposureLaw input.sites input.exterior input.tile q hq input.mass input.cap
  let P := (4+20*K) * C * ((M j)^34)⁻¹
  let E := ENNReal.ofReal (128 * (Fintype.card (Cen j) : ℝ)) *
    (2 * (ENNReal.ofReal (Real.exp (-(M j)^2)) + η))
  let trial (b : Vertex) (a : SquareSample inside) := physicalRegionalTrialBudget geo input.exterior
    (region b) (resamplingBoxAnchor (chosenResamplingStep q hq n j s) b) (patch+2) a
  let F (a : SquareSample inside) := a.fullEnergy geo input.exterior
  have hs : 0 ≤ s := hS.trans hstart
  have hm₂ : 2 ≤ M j := by linarith only [hm]
  have hm₁ : 1 ≤ M j := by linarith only [hm]
  have hm₀ := zero_lt_one.trans_le hm₁
  have hL := (chosenBlockSide_bounds hs ht hm₁).1
  have hL₀ : 0 ≤ L j s := (by unfold mesh; positivity : 0 ≤ d j).trans hL
  obtain ⟨hreach,hpatch,hclip,_⟩ := contactTrial_patch_budget input hs ht hm₂
  have hmesh : (geo.mesh : ℝ) ≤ geo.side := by
    apply le_trans _ (energyGeometry_side_ge q hq n input.anchor j)
    simp only [geo,energyGeometry,finalSide,Int.cast_pow,Int.cast_ofNat]
    exact pow_le_pow_right₀ (by norm_num) hb
  have hbudget : 4 * (2 * ((16 : ℝ) + 2) + 5)^2 ≤ (M j)^2 := by
    exact (by norm_num : (4 * (2 * ((16 : ℝ) + 2) + 5)^2) = 82^2).le.trans
      (pow_le_pow_left₀ (by norm_num) hm 2)
  have hu := (hunit s v (Finset.mem_filter.mp hv).2.1).1
  have hbox (b : Vertex) : contactTrialBoxBudget input code b v ⌈ζ * κ q hq v⌉₊ s ≤
      ENNReal.ofReal P * (∫⁻ o, ENNReal.ofReal (trial b (sample o)) ∂μ) + E := by
    let win := chosenTrialRegion input (box b) (14 * L j s)
    let r := ⌈14 * L j s⌉₊
    have hr : (r : ℝ) ≤ 14 * L j s + 1 :=
      (Nat.ceil_lt_add_one (mul_nonneg (by norm_num) hL₀)).le
    have hwin : win ⊆ square 0 (energyRadius n j) := by
      intro y hy
      simpa [hanchor] using (Finset.mem_filter.mp hy).1
    have hwin' : win ⊆ square (box b) r := by
      intro y hy
      exact vertex_mem_square_of_dist ((Finset.mem_filter.mp hy).2.trans (Nat.le_ceil _))
    have hξ := hbad input code (box b) win r v s hv hanchor hpad hwin hwin' hr hs hS htile hcap
    have hl := chosenContactException_trial_le input code (box b) win patch (energyRadius n j) v
      ⌈ζ * κ q hq v⌉₊ s 16 16 hv hu hm₂ hs hstart (by norm_num) (by norm_num)
      (fun w h ↦ by simpa only [show (16 : ℝ)-2 = 14 by norm_num] using (Finset.mem_filter.mp h).2)
      hbudget htile hcap hmesh (by simpa only [show (16 : ℝ)+1 = 17 by norm_num] using hreach)
      η _ hw hξ
    dsimp only at hl
    have hc := chosenResamplingAnchor_cell q hq n j s input.anchor b
    change Network.PhysicalGrid.cellOf geo.origin geo.mesh (box b) =
      resamplingBoxAnchor (chosenResamplingStep q hq n j s) b at hc
    rw [hc] at hl
    simp only [energyGeometry,weak,inv_inv,show (16 : ℝ)+1 = 17 by norm_num] at hl
    change _ ≤ ENNReal.ofReal (4 + 20*K) * ENNReal.ofReal (C * ((M j)^34)⁻¹) *
      (∫⁻ o, ENNReal.ofReal (trial b (sample o)) ∂μ) + E at hl
    have hp : ENNReal.ofReal (4+20*K) * ENNReal.ofReal (C * ((M j)^34)⁻¹) = ENNReal.ofReal P := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      unfold P
      congr 1
      ring
    rwa [hp] at hl
  have htrial (a : SquareSample inside) : ∑ b ∈ boxes, trial b a ≤ B * F a := by
    apply chosenResampling_totalTrialBudget_le input s boxes 18 patch 100 region a hL ?_ hpatch
      (chosenResamplingBoxes_center_mem input s) hclip
    intro b _ x hx
    have h := (Finset.mem_filter.mp hx).2
    exact h.trans (by norm_num; linarith only [div_le_self hL₀ hm₁])
  have htrial₀ (b : Vertex) (a : SquareSample inside) : 0 ≤ trial b a := by
    exact physicalRegionalTrialBudget_nonneg _ _ _ _ _ _
  have hsample : Measurable sample := SquareSample.measurable_fromExposure _ _ _ _ _ _ _ _ _ hstart
    (proximity_mono q hq n hm₀) (proximity_nonneg q hq n hm₀ s) (alpha_nonneg q hq n j)
  have hlaw : μ.map sample = input.law s := rfl
  let : IsProbabilityMeasure (input.law s) := input.law_probability hm₀ hstart
  let : IsProbabilityMeasure (μ.map sample) := by rw [hlaw]; infer_instance
  let : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_of_map hsample.aemeasurable
  have hInt : (∫⁻ o, ENNReal.ofReal (B * F (sample o)) ∂μ) = ENNReal.ofReal (B * input.expectedEnergy s) := by
    let f (a : SquareSample inside) := B * F a
    have hf : Integrable (f ∘ sample) μ := integrable_finite_test μ sample hsample f
    have hn (a : SquareSample inside) : 0 ≤ f a :=
      mul_nonneg (by unfold B; positivity) (zero_le_one.trans (one_le_F geo (a.field input.exterior)))
    change (∫⁻ o, ENNReal.ofReal ((f ∘ sample) o) ∂μ) = _
    rw [← ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ (fun o ↦ hn (sample o)))]
    change ENNReal.ofReal (∫ o, f (sample o) ∂μ) = _
    rw [← integral_map hsample.aemeasurable (measurable_of_finite f).aestronglyMeasurable,hlaw]
    simp [f,F,geo,EnergyInput.expectedEnergy,integral_const_mul] <;> rfl
  change (∑ b ∈ boxes, contactTrialBoxBudget input code b v ⌈ζ * κ q hq v⌉₊ s) ≤
    ENNReal.ofReal (P * B * input.expectedEnergy s) + (boxes.card : ℝ≥0∞) * E
  calc
    _ ≤ ∑ b ∈ boxes, (ENNReal.ofReal P * (∫⁻ o, ENNReal.ofReal (trial b (sample o)) ∂μ) + E) :=
      Finset.sum_le_sum fun b _ ↦ hbox b
    _ = ENNReal.ofReal P * (∫⁻ o, ENNReal.ofReal (∑ b ∈ boxes, trial b (sample o)) ∂μ) +
        (boxes.card : ℝ≥0∞) * E := by
      simp_rw [ENNReal.ofReal_sum_of_nonneg (fun b _ ↦ htrial₀ b _)]
      have hmeas (b : Vertex) : Measurable (fun o : ExposureOutcome (Cen j) input.sites ↦
          ENNReal.ofReal (trial b (sample o))) :=
        (measurable_of_finite (fun a ↦ ENNReal.ofReal (trial b a))).comp hsample
      rw [lintegral_finsetSum boxes (fun b _ ↦ hmeas b),
        Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
    _ ≤ ENNReal.ofReal P * (∫⁻ o, ENNReal.ofReal (B * F (sample o)) ∂μ) +
        (boxes.card : ℝ≥0∞) * E := by
      gcongr with o
      exact htrial (sample o)
    _ = _ := by
      rw [hInt,← ENNReal.ofReal_mul (by unfold P K; positivity),← mul_assoc]

private theorem contactTrial_logCoefficient_le {x R meshLen : ℝ} (hx : 1 ≤ x)
    (hd : 0 < meshLen) (hdR : meshLen ≤ R) (hlog : Real.log (R/meshLen) ≤ x)
    (m : ℕ) (hm : (m : ℝ) ≤ 36 * x^6 * (R/meshLen)) :
    3 * (2 * (x^2+1) + (6 * Real.log (((2 * (m+2) : ℕ) : ℝ)+1) + 24)) ≤ 1600*x^2 := by
  have hx₀ := zero_lt_one.trans_le hx
  have hr : 1 ≤ R/meshLen := (one_le_div hd).mpr hdR
  have hp : 1 ≤ x^6 * (R/meshLen) := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hx) hr
  have harg : (((2*(m+2) : ℕ) : ℝ)+1) ≤ 77 * x^6 * (R/meshLen) := by
    push_cast
    linarith only [hm,hp]
  have htmp := Real.log_le_log (by positivity) harg
  rw [Real.log_mul (mul_ne_zero (by norm_num) (pow_ne_zero _ hx₀.ne')) (zero_lt_one.trans_le hr).ne',
    Real.log_mul (by norm_num) (pow_ne_zero _ hx₀.ne'),Real.log_pow] at htmp
  have hlogx : Real.log x ≤ x := (Real.log_le_sub_one_of_pos hx₀).trans (sub_le_self _ zero_le_one)
  have hlog77 : Real.log 77 ≤ 77 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have hsq : x ≤ x^2 := by nlinarith only [sq_nonneg (x-1),hx]
  linarith only [htmp,hlog,hlogx,hlog77,hsq,hx]

set_option maxHeartbeats 950000 in
/-- Summing the exceptional in-band stars across physical blocks costs
at most inverse-cubic relative energy on the chosen time window. The
actual regional wire tail absorbs every box and center in the cut. -/
theorem chosenContactTrialBoxBudget_eventually_le
    (h : Tendsto (fun j ↦ packing q hq n j / heightBudget (n j)) atTop atTop)
    (hmax : ∀ j v, v ≤ n j → κ q hq v ≤ packing q hq n j)
    (input : ∀ j, EnergyInput q hq n j) (code : Dart ↪ ℕ)
    (hanchor : ∀ j, (input j).anchor = 0)
    (hpad : ∀ j, square 0 (1024 * 2^(n j)) ⊆ (input j).sites)
    (htile : ∀ j (i : Cen j) x, x ∈ ((input j).tile i).sites →
      dist (tileCenter (input j).anchor (selectedMeshIndex q hq n j) i.val).toPoint x.toPoint ≤ d j)
    (hcap : ∀ j ω i, (∑ x ∈ ((input j).tile i).sites, ((input j).tile i).siteMass q (input j).mass ω x) ≤ 1)
    {Cwire cwire : ℝ} (hCwire : 0 ≤ Cwire) (hcwire : 0 < cwire)
    (hwire : ∀ᶠ j in atTop, ∀ s, startTime q hq n j ≤ s → s ≤ endTime q hq n j →
      (input j).law s (chosenWireFailure (input j).exterior (L j s / M j)) ≤
        ENNReal.ofReal (Cwire * Real.exp (-cwire * (M j)^2))) :
    ∃ ζ C : ℝ, 0 < ζ ∧ 0 ≤ C ∧
      ∀ᶠ j in atTop, ∀ s, startTime q hq n j ≤ s → s ≤ endTime q hq n j →
        ∀ v ∈ chosenTransportBand q hq n j s,
          (∑ b ∈ chosenResamplingBoxes (input j) s,
            contactTrialBoxBudget (input j) code b v ⌈ζ * κ q hq v⌉₊ s) ≤
            ENNReal.ofReal (C * ((M j)^3)⁻¹ * (input j).expectedEnergy s) := by
  obtain ⟨ζ,C₀,hζ,hC₀,hsum⟩ := chosenContactTrialBoxBudget_sum_le h hmax
  let A : ℝ := 2 * (37 : ℝ)^2 + 2 * (201 : ℝ)^2 + 4312 * 40^2
  let C := (4+20*38401) * C₀ * A + 20736 * (1+Cwire)
  refine ⟨ζ,C,hζ,by unfold C A; positivity,?_⟩
  have hM := moderate_tendsto q hq n (packing_tendsto q hq n h)
  let a := min 1 cwire
  have ha : 0 < a := lt_min one_pos hcwire
  have ha₁ : a ≤ 1 := min_le_left _ _
  have ha₂ : a ≤ cwire := min_le_right _ _
  have hdecay := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp hM).eventually_le_const
    (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [hsum,hwire,hM.eventually_ge_atTop (max 82 (5/a)),lastIndex_eventually q hq n h,
    time_order_eventually q hq n h,
    (height_div_moderate_tendsto q hq n h).eventually_le_const (show (0 : ℝ) < 1 by norm_num),
    hdecay] with j hsum hw hM hj ht hn hdec
  intro s hs hs' v hv
  let x := M j
  let R := finalSide n j
  let D := d j
  let E := (input j).expectedEnergy s
  let m := 18 * chosenResamplingStep q hq n j s
  let T := 3 * (2 * (x^2+1) + (6 * Real.log (((2*(m+2) : ℕ) : ℝ)+1) + 24))
  let K := max 1 (12 * (⌈x^14⌉₊ : ℝ) * T)
  let B := 2 * (37 : ℝ)^2 + 2 * (201 : ℝ)^2 + 4312 * (40 * x^6)^2
  let η := Cwire * Real.exp (-cwire*x^2)
  let boxes := chosenResamplingBoxes (input j) s
  have h82 : 82 ≤ x := (le_max_left _ _).trans hM
  have h1 : 1 ≤ x := by linarith only [h82]
  have h0 := zero_lt_one.trans_le h1
  have hE := (input j).one_le_expectedEnergy h0 hs
  have hd₁ : 1 ≤ D := one_le_pow₀ (by norm_num)
  have hd := zero_lt_one.trans_le hd₁
  have hR : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hb : selectedMeshIndex q hq n j ≤ n j := (meshIndex_le (selectedIndex q hq n j) x).trans hj.1.le
  have hdR : D ≤ R := pow_le_pow_right₀ (by norm_num) hb
  have hlogR : Real.log R ≤ x := by
    unfold R finalSide
    rw [Real.log_pow]
    have hn' : (n j : ℝ) ≤ x := ((div_le_iff₀ h0).mp hn).trans_eq (one_mul _)
    have hl₂ : Real.log 2 ≤ 1 := by
      simpa only [show (2:ℝ)-1 = 1 by norm_num] using Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) hl₂).trans hn'
  have hlog := (Real.log_le_log (div_pos (zero_lt_one.trans_le hR) hd)
    (div_le_self (zero_le_one.trans hR) hd₁)).trans hlogR
  have hRexp := (Real.log_le_iff_le_exp (zero_lt_one.trans_le hR)).mp hlogR
  have hs₀ : 0 ≤ s := ht.1.trans hs
  have hm := (contactTrial_patch_budget (input j) hs₀ hs' (by linarith only [h82])).2.2.2
  have hT : T ≤ 1600*x^2 := contactTrial_logCoefficient_le h1 hd hdR hlog m hm
  have hc : (⌈x^14⌉₊ : ℝ) ≤ 2*x^14 := by
    have hceil := (Nat.ceil_lt_add_one (by positivity : 0 ≤ x^14)).le
    have hh := one_le_pow₀ (n := 14) h1
    linarith only [hceil,hh]
  have hT₀ : 0 ≤ T := by
    have hL : 0 ≤ Real.log (((2 * (m+2) : ℕ) : ℝ) + 1) :=
      Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _))
    unfold T
    positivity
  have hK : K ≤ 38401*x^16 := by
    apply max_le
    · have hh := one_le_pow₀ (n := 16) h1
      linarith only [hh]
    · calc
        _ ≤ (12 * (2*x^14)) * (1600*x^2) := mul_le_mul (mul_le_mul_of_nonneg_left hc (by norm_num))
          hT hT₀ (by positivity)
        _ = 38400*x^16 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hK' : 4+20*K ≤ (4+20*38401)*x^16 := by
    have hh := one_le_pow₀ (n := 16) h1
    linarith only [hK,hh]
  have hB : B ≤ A*x^12 := by
    have hh := one_le_pow₀ (n := 12) h1
    unfold B A
    nlinarith only [hh]
  have hPow : x^16 * (x^34)⁻¹ * x^12 ≤ (x^3)⁻¹ := by
    rw [show x^16 * (x^34)⁻¹ * x^12 = (x^6)⁻¹ by field_simp]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by decide))
  have hη : 0 ≤ η := by unfold η; positivity
  have hRaw := hsum (input j) code s v hv (hanchor j) (hpad j) ht.1 hs hs' h82 hb (htile j)
    (hcap j) (ENNReal.ofReal η) (hw s hs hs')
  change _ ≤ ENNReal.ofReal ((4+20*K) * C₀ * (x^34)⁻¹ * B * E) +
      (boxes.card : ℝ≥0∞) * (ENNReal.ofReal (128 * (Fintype.card (Cen j) : ℝ)) *
        (2 * (ENNReal.ofReal (Real.exp (-x^2)) + ENNReal.ofReal η))) at hRaw
  have hboxN : (boxes.card : ℝ) ≤ 9 * R^2 := by
    have hr : (energyRadius n j : ℝ) ≤ R := by
      unfold energyRadius R finalSide
      push_cast
      exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
    have hh := chosenResamplingBoxes_card_le (input j) s
    have hcast : (boxes.card : ℝ) ≤ (2*(energyRadius n j : ℝ)+1)^2 := by exact_mod_cast hh
    exact hcast.trans ((pow_le_pow_left₀ (by positivity) (show 2*(energyRadius n j : ℝ)+1 ≤ 3*R by
      linarith only [hr,hR]) 2).trans_eq (by ring))
  have hcenterN : (Fintype.card (Cen j) : ℝ) ≤ 9*R^2 := by
    have h := center_card q hq n j hb
    exact (by simpa only [Finset.card_univ] using h : (Fintype.card (Cen j) : ℝ) ≤ 9*(R/D)^2).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (div_le_self (by positivity) hd₁) 2) (by norm_num))
  have hxA : 5 ≤ x*a := (div_le_iff₀ ha).mp ((le_max_right (82 : ℝ) (5/a)).trans hM)
  have hexp (z : ℝ) (hz : a ≤ z) : R^4 * Real.exp (-z*x^2) ≤ (x^3)⁻¹ := by
    have hh := mul_le_mul_of_nonneg_right hxA (zero_le_one.trans h1)
    have hz' := mul_le_mul_of_nonneg_right hz (sq_nonneg x)
    calc
      _ ≤ (Real.exp x)^4 * Real.exp (-z*x^2) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans hR) hRexp 4) (Real.exp_nonneg _)
      _ = Real.exp (4*x-z*x^2) := by rw [← Real.exp_nat_mul,← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by nlinarith only [hh,hz'])
      _ ≤ _ := by
        rw [inv_eq_one_div,le_div_iff₀ (by positivity)]
        simpa [x,mul_comm] using hdec
  have hFirst : (4+20*K) * C₀ * (x^34)⁻¹ * B * E ≤
      (4+20*38401) * C₀ * A * ((x^3)⁻¹) * E := by
    have hE₀ : 0 ≤ E := zero_le_one.trans hE
    calc
      _ ≤ ((4+20*38401)*x^16) * C₀ * (x^34)⁻¹ * (A*x^12) * E := by
        have : 0 ≤ B := by unfold B; positivity
        gcongr
      _ = ((4+20*38401)*C₀*A) * (x^16 * (x^34)⁻¹ * x^12) * E := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow (by unfold A; positivity)) hE₀
  have hSecond : (boxes.card : ℝ) * (128 * (Fintype.card (Cen j) : ℝ)) *
      (2 * (Real.exp (-x^2) + η)) ≤ 20736 * (1+Cwire) * ((x^3)⁻¹) * E := by
    calc
      _ ≤ (9*R^2) * (128 * (9*R^2)) * (2 * (Real.exp (-x^2) + η)) := by gcongr
      _ = 20736 * (R^4 * Real.exp (-1*x^2) + Cwire * (R^4 * Real.exp (-cwire*x^2))) := by unfold η; ring_nf
      _ ≤ 20736 * ((x^3)⁻¹ + Cwire * (x^3)⁻¹) :=
        mul_le_mul_of_nonneg_left (add_le_add (hexp 1 ha₁)
          (mul_le_mul_of_nonneg_left (hexp cwire ha₂) hCwire)) (by norm_num)
      _ = 20736 * (1+Cwire) * ((x^3)⁻¹) := by ring
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hE
  apply hRaw.trans
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_ofNat,← ENNReal.ofReal_add (Real.exp_nonneg _) hη,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _),← ENNReal.ofReal_add (by
      have : 0 ≤ K := zero_le_one.trans (le_max_left _ _)
      unfold B
      positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hh := add_le_add hFirst hSecond
  convert hh using 1 <;> (simp only [C,x,E]; ring)

end Lorentz.Transport
