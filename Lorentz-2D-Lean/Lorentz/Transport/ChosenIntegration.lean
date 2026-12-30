module

public import Lorentz.Transport.ChosenPacking
public import Lorentz.Transport.PhysicalDrift

@[expose] public section

namespace Lorentz.Transport

open ScaleParameterBudget MeasureTheory Filter Set
open scoped Topology

variable (q : ℝ) (hq : 0 < q ∧ q < 1) (n : ℕ → ℕ)

local notation "K" => packing q hq n
local notation "M" => moderate q hq n
local notation "b" => selectedMeshIndex q hq n
local notation "d" => mesh q hq n
local notation "g" => proximity q hq n
local notation "S" => startTime q hq n
local notation "T" => endTime q hq n

noncomputable def chosenTransportBand (j : ℕ) (s : ℝ) : Finset ℕ := by
  classical
  exact (Finset.Icc (b j) (n j + 2)).filter fun v ↦
    g j s * M j ^ (-(1/10 : ℝ)) ≤ (2 : ℝ)^v ∧
      (2 : ℝ)^v ≤ M j ^ (6 : ℝ) * lambda q hq n j s

/-- The three local inequalities required from the actual circuit charges.
The time window, the energy, and the tested scale band are the chosen
physical objects. -/
def ChosenCircuitDrift (input : (j : ℕ) → EnergyInput q hq n j)
    (C : ℝ) (W : ℕ → ℝ → ℕ → ℝ) (outside : ℕ → ℝ → ℝ) : Prop :=
  ∀ᶠ j in atTop, ∀ᵐ s ∂volume, s ∈ Ioc (S j) (T j) →
    outside j s ≤ C * (M j ^ 3)⁻¹ * (input j).expectedEnergy s ∧
    (∀ v ∈ chosenTransportBand q hq n j s,
      W j s v ≤ C * ((κ q hq v)⁻¹ + (M j ^ 3)⁻¹) * (input j).expectedEnergy s) ∧
    deriv (fun u ↦ Real.log ((input j).expectedEnergy u)) s ≤
      C * ((M j ^ 2)⁻¹ +
        (outside j s + ∑ v ∈ chosenTransportBand q hq n j s, W j s v) / (input j).expectedEnergy s)

/-- Once the local estimates hold, the integrated growth on the selected
physical energy interval has a vanishing upper bound. The backward budget
and absolute continuity used here are the proved physical results. -/
theorem chosenEnergy_logGrowth_eventually_le
    (h : Tendsto (fun j => K j / heightBudget (n j)) atTop atTop)
    (hmax : ∀ j v, v ≤ n j → κ q hq v ≤ K j)
    (input : (j : ℕ) → EnergyInput q hq n j) {C : ℝ} (hC : 0 ≤ C)
    (W : ℕ → ℝ → ℕ → ℝ) (outside : ℕ → ℝ → ℝ)
    (hcost : ChosenCircuitDrift q hq n input C W outside)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, Real.log ((input j).expectedEnergy (T j)) -
      Real.log ((input j).expectedEnergy (S j)) ≤ ε := by
  let coeff : ℝ := (71 / 5) * (C^2 * (1 + 2892))
  have h0 := (endTime_mul_weak_tendsto q hq n h).const_mul (C * (1 + C))
  have h1 := (chosenBand_reciprocal_mul_log_tendsto q hq n h).const_mul coeff
  have hlim := h0.add h1
  rw [mul_zero, mul_zero, zero_add] at hlim
  have htw := hlim.eventually_le_const hε
  filter_upwards [htw, time_order_eventually q hq n h,
    moderate_sq_eventually q hq n (packing_tendsto q hq n h), hcost] with j hj htime hm hc
  have hm₀ := zero_lt_one.trans_le hm.2
  let V := Finset.Icc (b j) (n j + 2)
  have hU (v : ℕ) (hv : v ∈ V) : 0 < κ q hq v ∧ κ q hq v ≤ 2892 * M j ^ 2 := by
    refine ⟨zero_lt_one.trans_le (one_le_κ q hq v), ?_⟩
    by_cases hle : v ≤ n j
    · exact ((hmax j v hle).trans hm.1).trans
        (le_mul_of_one_le_left (sq_nonneg _) (by norm_num))
    · have htop := (Finset.mem_Icc.mp hv).2
      have hp : (2 : ℝ)^(v-n j) ≤ 4 := by
        exact (pow_le_pow_right₀ (by norm_num) (show v-n j ≤ 2 by omega)).trans_eq (by norm_num)
      calc
        _ ≤ 723 * (2 : ℝ)^(v-n j) * K j := ForwardPacking.kappa_le_forward q hq (by omega)
        _ ≤ 723 * 4 * M j ^ 2 := by
          have hK : 0 ≤ K j := zero_le_one.trans (one_le_κ q hq _)
          gcongr
          exact hm.1
        _ = _ := by ring
  have hd : 0 < d j := by unfold mesh; positivity
  have henergy := logEnergy_sub_le_of_circuitCost V (chosenTransportBand q hq n j) (κ q hq)
    (input j).expectedEnergy (W j) (outside j) (g j) htime.2.le hd hm.2
    (U := 2892) (by norm_num) hC hU
    (chosenEnergy_log_absolutelyContinuous (input j) hm₀ htime.1 htime.2.le) (by
      filter_upwards [hc] with s hs hmem
      obtain ⟨ho,hwi,hder⟩ := hs hmem
      refine ⟨zero_lt_one.trans_le ((input j).one_le_expectedEnergy hm₀ hmem.1.le),
        Finset.filter_subset _ _, le_max_right _ _, ?_, ho, hwi, hder⟩
      intro v hv
      have hv' := (Finset.mem_filter.mp hv).2
      refine ⟨hv'.1, ?_⟩
      have he : M j ^ (6 : ℝ) = M j ^ (6 : ℕ) := Real.rpow_natCast _ 6
      simpa only [he, lambda, Exposure.scale] using hv'.2)
  have hsum : (∑ v ∈ V, (κ q hq v)⁻¹) ≤
      ∑ v ∈ Finset.Icc (b j) (n j+10), (κ q hq v)⁻¹ := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro v hv
      have hp := Finset.mem_Icc.mp hv
      exact Finset.mem_Icc.mpr ⟨hp.1, by omega⟩
    · exact fun v _ _ ↦ inv_nonneg.mpr (zero_le_one.trans (one_le_κ q hq v))
  have hA : (T j-S j) * (C * (1+C) * (M j ^ 2)⁻¹) ≤
      (C * (1+C)) * (T j * weak q hq n j) := calc
    _ ≤ T j * (C*(1+C)*(M j ^ 2)⁻¹) :=
      mul_le_mul_of_nonneg_right (sub_le_self _ htime.1) (by positivity)
    _ = _ := by unfold weak; ring
  have hcoeff : 0 ≤ coeff * Real.log (M j) :=
    mul_nonneg (by unfold coeff; positivity) (Real.log_nonneg hm.2)
  have hB : ((71/5 : ℝ) * Real.log (M j)) *
        (∑ v ∈ V, C^2 * (1+2892) * (κ q hq v)⁻¹) ≤
      coeff * (Real.log (M j) * ∑ v ∈ Finset.Icc (b j) (n j+10), (κ q hq v)⁻¹) := by
    rw [← Finset.mul_sum]
    calc
      _ = (coeff * Real.log (M j)) * (∑ v ∈ V, (κ q hq v)⁻¹) := by unfold coeff; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hsum hcoeff).trans_eq (by ring)
  exact (henergy.trans (add_le_add hA hB)).trans hj

/-- The actual energy endpoints and the integrated local inequalities
cannot coexist on a divergent maximizing packing sequence. -/
theorem chosenTransport_endpoints_contradict
    (h : Tendsto (fun j => K j / heightBudget (n j)) atTop atTop)
    (hmax : ∀ j v, v ≤ n j → κ q hq v ≤ K j)
    (input : (j : ℕ) → EnergyInput q hq n j) {C U c : ℝ}
    (hC : 0 ≤ C) (hc : 0 < c)
    (W : ℕ → ℝ → ℕ → ℝ) (outside : ℕ → ℝ → ℝ)
    (hcost : ChosenCircuitDrift q hq n input C W outside)
    (hends : ∀ᶠ j in atTop, 0 < (input j).expectedEnergy (S j) ∧
      (input j).expectedEnergy (S j) ≤ U * M j ∧
      c * K j ≤ (input j).expectedEnergy (T j)) : False := by
  have hlarge := (packing_div_moderate_tendsto q hq n h).eventually_gt_atTop
    (Real.exp 1 * U / c)
  have hpos := (moderate_tendsto q hq n (packing_tendsto q hq n h)).eventually_ge_atTop 1
  have hx := chosenEnergy_logGrowth_eventually_le q hq n h hmax input hC W outside hcost zero_lt_one
  have hcontra : ∀ᶠ (_ : ℕ) in atTop, False := by
    filter_upwards [hlarge, hpos, hends, hx] with j hj hm he hd
    have hm₀ := zero_lt_one.trans_le hm
    have hl : Real.exp 1 * U * M j < c * K j := by
      have h' := (lt_div_iff₀ hm₀).mp hj
      have hh := (div_mul_eq_mul_div (Real.exp 1 * U) c (M j)).symm
      rw [← hh] at h'
      exact (div_lt_iff₀ hc).mp h' |>.trans_eq (mul_comm _ _)
    have hU' : Real.exp 1 * (input j).expectedEnergy (S j) < (input j).expectedEnergy (T j) := by
      have ha := mul_le_mul_of_nonneg_left he.2.1 (Real.exp_pos 1).le
      nlinarith only [ha, hl, he.2.2]
    have hlogs := Real.log_lt_log (mul_pos (Real.exp_pos _) he.1) hU'
    rw [Real.log_mul (Real.exp_pos _).ne' he.1.ne', Real.log_exp] at hlogs
    linarith only [hlogs, hd]
  exact hcontra.exists.elim (fun _ h ↦ h)

end Lorentz.Transport
