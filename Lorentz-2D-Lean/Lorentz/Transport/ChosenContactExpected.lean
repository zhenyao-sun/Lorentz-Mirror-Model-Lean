module

public import Lorentz.Transport.ContactMarkBudget
public import Lorentz.Transport.ContactLaneScoreSum
public import Lorentz.Transport.GoodCircuitSourceLaw
public import Lorentz.Transport.ExpectedCircuitSplit

@[expose] public section

namespace Lorentz.Transport

open Exposure Geometry MeasureTheory ScaleParameterBudget Network.PhysicalEnergy Filter
open ContactSourceLane
open scoped Classical ENNReal

variable {q : ℝ} {hq : 0 < q ∧ q < 1} {n : ℕ → ℕ}

local notation "M" => moderate q hq n
local notation "S" => startTime q hq n
local notation "T" => endTime q hq n

/-- A positive fixed threshold eventually bounds the small activity
coefficient on the actual chosen maximizing sequence. -/
theorem chosenAlpha_eventually_le
    (h : Tendsto (fun j ↦ packing q hq n j / heightBudget (n j)) atTop atTop)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ j in atTop, alpha q hq n j ≤ ε := by
  have hM := moderate_tendsto q hq n (packing_tendsto q hq n h)
  have hPow := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 20)).comp hM).inv_tendsto_atTop
  filter_upwards [hPow.eventually_le_const hε,hM.eventually_ge_atTop (1 : ℝ)] with j hj hM
  unfold alpha
  rw [Real.rpow_neg (zero_le_one.trans hM)]
  exact hj

/-- A comparison coefficient in the finite measure calculation.
Every factor is a uniform finite quantity at the physical iid law. -/
noncomputable def goodContactCoefficient (q : ℝ) : ℝ≥0∞ :=
  42498432 * (((orientedHeadMultiplicity + 8 : ℕ) : ℝ≥0∞) * contactClockComparison q)

theorem goodContactCoefficient_ne_top (q : ℝ) (hq : 0 < q ∧ q < 1) : goodContactCoefficient q ≠ ∞ := by
  have hF := finiteEnergy_ne_top q hq
  unfold goodContactCoefficient contactClockComparison
  exact ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top hF (ENNReal.pow_ne_top (by norm_num)),ENNReal.mul_ne_top (by norm_num) hF⟩,hF⟩))

set_option maxHeartbeats 1100000 in
/-- The actual expected good-circuit cost in the chosen band times its
retained-count threshold is bounded by the physical expected energy. -/
theorem chosenGoodContactExpected_eventually_le
    (h : Tendsto (fun j ↦ packing q hq n j / heightBudget (n j)) atTop atTop)
    (input : ∀ j, EnergyInput q hq n j) (code : Dart ↪ ℕ)
    (hanchor : ∀ j, (input j).anchor = 0)
    (hpad : ∀ j, square 0 (1024 * 2^(n j)) ⊆ (input j).sites)
    (htile : ∀ j (i : Center q hq n j) x, x ∈ ((input j).tile i).sites →
      dist (ArmCollisionSums.tileCenter (input j).anchor (selectedMeshIndex q hq n j) i.val).toPoint x.toPoint ≤ mesh q hq n j)
    (hcap : ∀ j ω i, (∑ x ∈ ((input j).tile i).sites, ((input j).tile i).siteMass q (input j).mass ω x) ≤ 1/2)
    {ζ : ℝ} (hζ : 0 < ζ) :
    ∀ᶠ j in atTop, ∀ s, S j ≤ s → s ≤ T j → ∀ v ∈ chosenTransportBand q hq n j s,
      let E := (input j).expectedEnergy s
      let count := ⌈ζ * κ q hq v⌉₊
      let inside := square (input j).anchor (energyRadius n j)
      let sample := SquareSample.fromExposure (input j).sites inside (input j).exterior Finset.univ
        (centerDistance q hq n (input j).anchor j) (proximity q hq n j) (S j) s (alpha q hq n j)
      let μ := finiteExposureLaw (input j).sites (input j).exterior (input j).tile q hq (input j).mass (input j).cap
      (count : ℝ≥0∞) * (∫⁻ o, ENNReal.ofReal
        (goodContactCircuitCharge (input j) code s v count o.1 (sample o) o.2.2) ∂μ) ≤
        ENNReal.ofReal ((goodContactCoefficient q).toReal * contactMarkBudget * E) := by
  have hM := moderate_tendsto q hq n (packing_tendsto q hq n h)
  filter_upwards [hM.eventually_ge_atTop (1 : ℝ),chosenAlpha_eventually_le h (show (0 : ℝ) < 1/4 by norm_num),
    chosenGoodBin_le_transportedLanes_eventually h,chosenContactLane_editCertificate_eventually h,
    time_order_eventually q hq n h,lastIndex_eventually q hq n h,
    chosenTransportRouteUnits_eventually q hq n h 1,
    depthCap_le_packing_on_chosenBand_eventually q hq n h (div_pos hζ (by norm_num : (0 : ℝ) < 4))]
      with j hM hα hGood hCert hTime hLast hRoute hDepth
  intro s hs hT v hv E count inside sample μ
  have hM₀ := zero_lt_one.trans_le hM
  have hv' := Finset.mem_filter.mp hv
  have hV := (hRoute s v hv'.2.1).1
  have hb : selectedMeshIndex q hq n j ≤ n j := (meshIndex_le _ _).trans hLast.1.le
  have hS : 0 ≤ s := hTime.1.trans hs
  have hin : inside ⊆ (input j).sites := by
    unfold inside
    rw [hanchor j]
    exact (square_mono 0 ((Nat.pow_le_pow_right (by decide) (Nat.sub_le (n j) 1)).trans
      (by omega : (2 : ℕ)^(n j) ≤ 1024*2^(n j)))).trans (hpad j)
  have hCount : 0 < count := Nat.ceil_pos.mpr (mul_pos hζ (zero_lt_one.trans_le (one_le_κ q hq v)))
  have hCountCap : (depthScoreCap (M j) : ℝ) ≤ (count : ℝ) / 4 := by
    have h := hDepth v hv'.1
    have hceil := Nat.le_ceil (ζ * κ q hq v)
    dsimp only [count]
    linarith only [h,hceil]
  let geo := energyGeometry q hq n (input j).anchor j
  have hweak : 0 < geo.weak := by
    change 0 < ((M j)^2)⁻¹
    positivity
  have hUniform (axis : Bool) := exists_uniform_responseBinScale inside geo axis hweak
  let B (axis : Bool) := (hUniform axis).choose
  have hB (active : Finset Vertex) (ha : active ⊆ inside) (axis : Bool) (η : Config)
      (i l : Network.ExposedVertex inside active) :
      32 * (1 + responseResistance geo axis η hweak i l) ≤ responseBinScale (B axis) :=
    (hUniform axis).choose_spec active ha η i l
  have hG := hGood (input j) code v count (hanchor j) hV s hs hT hS hv hin (htile j) hCount hCountCap B hweak hB
  dsimp only at hG
  refine hG.trans ?_
  have hTile (i : Center q hq n j) x (hx : x ∈ ((input j).tile i).sites) :
      dist (chosenContactCenter (input j) i) x.toPoint ≤ mesh q hq n j := htile j i x hx
  have hLane := chosenLaneScoreSum_le_contactMarks (input := input j) (code := code) (hanchor := hanchor j)
    hV hin s hs hM₀ count B hweak hTile (hcap j)
    (fun x t hn ht ↦ hCert (input j) code v count (hanchor j) hV hin (htile j) s hs hT hS hv x t hn ht)
  refine (mul_le_mul' le_rfl hLane).trans ?_
  have hMarks := completedContactMarks_atoms_le (input j) (hanchor j) hb (hpad j) (htile j) hM hα hs v hV B hweak
  refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl hMarks)).trans_eq ?_
  have hC : ENNReal.ofReal (goodContactCoefficient q).toReal = goodContactCoefficient q :=
    ENNReal.ofReal_toReal (goodContactCoefficient_ne_top q hq)
  have hE : 0 ≤ E := zero_le_one.trans ((input j).one_le_expectedEnergy hM₀ hs)
  change 42498432 * ((((orientedHeadMultiplicity + 8 : ℕ) : ℝ≥0∞) * contactClockComparison q) *
    ENNReal.ofReal (contactMarkBudget * E)) = _
  calc
    _ = ENNReal.ofReal (goodContactCoefficient q).toReal * ENNReal.ofReal (contactMarkBudget * E) := by
      rw [hC]
      simp only [goodContactCoefficient,mul_assoc]
    _ = _ := by
      rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
      congr 1
      ring

private theorem lintegral_bound_div_threshold {X : ℝ≥0∞} {c D E : ℝ} (hc : 0 < c) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (h : ENNReal.ofReal c * X ≤ ENNReal.ofReal (D * E)) : X ≤ ENNReal.ofReal (D / c * E) := by
  have hₙ : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  have hX : X ≠ ∞ := by
    intro hX
    rw [hX,ENNReal.mul_top hₙ] at h
    exact ENNReal.ofReal_ne_top (top_le_iff.mp h)
  have hR := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hc.le,ENNReal.toReal_ofReal (mul_nonneg hD hE)] at hR
  rw [← ENNReal.ofReal_toReal hX]
  apply ENNReal.ofReal_le_ofReal
  have hR' : X.toReal * c ≤ D * E := by simpa only [mul_comm c X.toReal] using hR
  calc
    _ ≤ D * E / c := (le_div_iff₀ hc).mpr hR'
    _ = _ := by ring

set_option maxHeartbeats 1050000 in
/-- The expected star charge in every chosen physical diameter bin
has the required inverse packing rate and the inverse-cubic error. -/
theorem chosenExpectedCircuitBin_eventually_le
    (h : Tendsto (fun j ↦ packing q hq n j / heightBudget (n j)) atTop atTop)
    (hmax : ∀ j v, v ≤ n j → κ q hq v ≤ packing q hq n j)
    (input : ∀ j, EnergyInput q hq n j) (code : Dart ↪ ℕ)
    (hanchor : ∀ j, (input j).anchor = 0)
    (hpad : ∀ j, square 0 (1024 * 2^(n j)) ⊆ (input j).sites)
    (htile : ∀ j (i : Center q hq n j) x, x ∈ ((input j).tile i).sites →
      dist (ArmCollisionSums.tileCenter (input j).anchor (selectedMeshIndex q hq n j) i.val).toPoint x.toPoint ≤ mesh q hq n j)
    (hcap : ∀ j ω i, (∑ x ∈ ((input j).tile i).sites, ((input j).tile i).siteMass q (input j).mass ω x) ≤ 1/2)
    {Cwire cwire : ℝ} (hCwire : 0 ≤ Cwire) (hcwire : 0 < cwire)
    (hwire : ∀ᶠ j in atTop, ∀ s, S j ≤ s → s ≤ T j →
      (input j).law s (chosenWireFailure (input j).exterior (blockSide q hq n j s / M j)) ≤
        ENNReal.ofReal (Cwire * Real.exp (-cwire * (M j)^2))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j in atTop, ∀ s, S j ≤ s → s ≤ T j → ∀ v ∈ chosenTransportBand q hq n j s,
      chosenExpectedCircuitBin (input j) code s v ≤ C * ((κ q hq v)⁻¹ + ((M j)^3)⁻¹) * (input j).expectedEnergy s := by
  have hCapOne j ω i := (hcap j ω i).trans ENNReal.half_le_self
  obtain ⟨ζ,Cbad,hζ,hCbad,hBad⟩ := chosenBadContactCircuitCharge_eventually_le h hmax input code hanchor hpad
    htile hCapOne hCwire hcwire hwire
  let D := (goodContactCoefficient q).toReal * contactMarkBudget
  have hD : 0 ≤ D := mul_nonneg ENNReal.toReal_nonneg contactMarkBudget_nonneg
  let C := D / ζ + Cbad
  have hC : 0 ≤ C := add_nonneg (div_nonneg hD hζ.le) hCbad
  refine ⟨C,hC,?_⟩
  have hM := moderate_tendsto q hq n (packing_tendsto q hq n h)
  filter_upwards [chosenGoodContactExpected_eventually_le h input code hanchor hpad htile hcap hζ,hBad,
    hM.eventually_ge_atTop (1 : ℝ)] with j hGood hBad hM
  intro s hs hT v hv
  let E := (input j).expectedEnergy s
  let c := ζ * κ q hq v
  let count := ⌈c⌉₊
  let inside := square (input j).anchor (energyRadius n j)
  let sample := SquareSample.fromExposure (input j).sites inside (input j).exterior Finset.univ
    (centerDistance q hq n (input j).anchor j) (proximity q hq n j) (S j) s (alpha q hq n j)
  let μ := finiteExposureLaw (input j).sites (input j).exterior (input j).tile q hq (input j).mass (input j).cap
  let X := ∫⁻ o, ENNReal.ofReal (goodContactCircuitCharge (input j) code s v count o.1 (sample o) o.2.2) ∂μ
  let Y := ∫⁻ o, ENNReal.ofReal (badContactCircuitCharge (input j) code s v count o) ∂μ
  have hc : 0 < c := mul_pos hζ (zero_lt_one.trans_le (one_le_κ q hq v))
  have hM₀ := zero_lt_one.trans_le hM
  have hE : 0 ≤ E := zero_le_one.trans ((input j).one_le_expectedEnergy hM₀ hs)
  have hWeight : ENNReal.ofReal c ≤ (count : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (Nat.le_ceil c)
  have hGood' : ENNReal.ofReal c * X ≤ ENNReal.ofReal (D * E) :=
    (mul_le_mul' hWeight le_rfl).trans (hGood s hs hT v hv)
  have hX := lintegral_bound_div_threshold hc hD hE hGood'
  have hY : Y ≤ ENNReal.ofReal (Cbad * ((M j)^3)⁻¹ * E) := hBad s hs hT v hv
  have hκ : 0 ≤ (κ q hq v)⁻¹ := inv_nonneg.mpr (zero_le_one.trans (one_le_κ q hq v))
  have hM3 : 0 ≤ ((M j)^3)⁻¹ := by positivity
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hC (add_nonneg hκ hM3)) hE)).mp
  rw [chosenExpectedCircuitBin_ofReal_eq_good_add_bad (input j) code s v count hs hM₀]
  change X + Y ≤ _
  refine (add_le_add hX hY).trans ?_
  rw [← ENNReal.ofReal_add (mul_nonneg (div_nonneg hD hc.le) hE) (mul_nonneg (mul_nonneg hCbad hM3) hE)]
  apply ENNReal.ofReal_le_ofReal
  have he : D / c = D / ζ * (κ q hq v)⁻¹ := by unfold c; rw [div_mul_eq_div_div,div_eq_mul_inv]
  rw [he]
  have hDζ : 0 ≤ D / ζ := div_nonneg hD hζ.le
  have := mul_nonneg hCbad hκ
  have := mul_nonneg hDζ hM3
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ hE
  unfold C
  nlinarith

end Lorentz.Transport
