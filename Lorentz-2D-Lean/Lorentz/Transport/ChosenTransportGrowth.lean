module

public import Lorentz.Transport.ChosenContactExpected
public import Lorentz.Transport.ChosenOutsideBand
public import Lorentz.Transport.InitialEnergy

@[expose] public section

namespace Lorentz.Transport

open Exposure Geometry MeasureTheory ScaleParameterBudget Network.PhysicalEnergy Filter
open scoped Classical ENNReal

variable {q : ℝ} {hq : 0 < q ∧ q < 1} {n : ℕ → ℕ}

local notation "M" => moderate q hq n
local notation "S" => startTime q hq n
local notation "T" => endTime q hq n

private theorem chosenExpectedCircuitBin_nonneg (j : ℕ) (input : EnergyInput q hq n j)
    (code : Dart ↪ ℕ) (s : ℝ) (v : ℕ) : 0 ≤ chosenExpectedCircuitBin input code s v := by
  unfold chosenExpectedCircuitBin
  apply integral_nonneg
  intro o
  exact Finset.sum_nonneg fun _ _ ↦ by unfold circuitStarCharge H activeStar stepSq; positivity

private theorem chosenExpectedCircuitOutside_nonneg (j : ℕ) (input : EnergyInput q hq n j)
    (code : Dart ↪ ℕ) (s : ℝ) : 0 ≤ chosenExpectedCircuitOutside input code s :=
  Finset.sum_nonneg fun v _ ↦ chosenExpectedCircuitBin_nonneg j input code s v

set_option maxHeartbeats 900000 in
/-- The physical iid circuit charges supply all three inequalities of
chosen-scale centered drift, with the actual uniform wire bound. -/
theorem chosenCircuitDrift_of_physical_output_law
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
    ∃ C : ℝ, 0 ≤ C ∧ ChosenCircuitDrift q hq n input C
      (fun j s v ↦ chosenExpectedCircuitBin (input j) code s v)
      (fun j s ↦ chosenExpectedCircuitOutside (input j) code s) := by
  have hCapOne j ω i := (hcap j ω i).trans ENNReal.half_le_self
  obtain ⟨Cout,hCout,hOut⟩ := chosenExpectedCircuitOutside_eventually_le h input code htile hCapOne hCwire hcwire hwire
  obtain ⟨Cbin,hCbin,hBin⟩ := chosenExpectedCircuitBin_eventually_le h hmax input code hanchor hpad htile
    hcap hCwire hcwire hwire
  let C := Cout + Cbin + 8004
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  unfold ChosenCircuitDrift
  have hM := moderate_tendsto q hq n (packing_tendsto q hq n h)
  filter_upwards [hOut,hBin,hM.eventually_ge_atTop (1 : ℝ),
    chosenAlpha_eventually_le h (show (0 : ℝ) < 1/8 by norm_num),time_order_eventually q hq n h,
    lastIndex_eventually q hq n h] with j hOut hBin hM hα hTime hLast
  have hb : selectedMeshIndex q hq n j ≤ n j := (meshIndex_le _ _).trans hLast.1.le
  filter_upwards [chosenLogEnergy_deriv_ae_band_le (input j) (hanchor j) hb (hpad j) (htile j) hM hα code hTime.1]
    with s hDer hs
  have hE : 0 ≤ (input j).expectedEnergy s := zero_le_one.trans
    ((input j).one_le_expectedEnergy (zero_lt_one.trans_le hM) hs.1.le)
  have hWeak : 0 ≤ ((M j)^2)⁻¹ := by positivity
  have hOne : 0 ≤ ((M j)^3)⁻¹ := by positivity
  have hOutCost := hOut s hs.1.le hs.2
  have hBinCost := hBin s hs.1.le hs.2
  have ho : Cout ≤ C := by unfold C; linarith
  have hi : Cbin ≤ C := by unfold C; linarith
  have hd : 8004 ≤ C := by unfold C; linarith
  refine ⟨hOutCost.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ho hOne) hE),?_,?_⟩
  · intro v hv
    have hPacked : 0 ≤ (κ q hq v)⁻¹ := inv_nonneg.mpr (zero_le_one.trans (one_le_κ q hq v))
    exact (hBinCost v hv).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hi (add_nonneg hPacked hOne)) hE)
  · refine (hDer hs.1).trans (mul_le_mul_of_nonneg_right hd (add_nonneg hWeak (div_nonneg ?_ hE)))
    exact add_nonneg (chosenExpectedCircuitOutside_nonneg j (input j) code s)
      (Finset.sum_nonneg fun v _ ↦ chosenExpectedCircuitBin_nonneg j (input j) code s v)

/-- The actual binary iid pairing model has the stated logarithmic
packing-growth bound on every dyadic index. -/
theorem iid_packing_growth (q : ℝ) (hq : 0 < q ∧ q < 1) :
    ∃ C : ℝ, ∀ k : ℕ, κ q hq k ≤ C * (1 + k * Real.log (2 + k)) := by
  change ∃ C : ℝ, ∀ k : ℕ, κ q hq k ≤ C * heightBudget k
  by_contra hfail
  obtain ⟨n,hmax,h⟩ := exists_maximizing_sequence q hq hfail
  obtain ⟨input,c,U,Cwire,cwire,hc,hCwire,hcwire,hanchor,hpad,hcap,htile,hends,hwire⟩ :=
    exists_chosenEnergy_insertion_input q hq n h hmax
  letI : Encodable Dart := Encodable.ofCountable Dart
  let code : Dart ↪ ℕ := ⟨Encodable.encode,Encodable.encode_injective⟩
  obtain ⟨C,hC,hDrift⟩ := chosenCircuitDrift_of_physical_output_law h hmax input code hanchor hpad htile
    hcap hCwire hcwire hwire
  exact chosenTransport_endpoints_contradict q hq n h hmax input hC hc _ _ hDrift hends

end Lorentz.Transport
