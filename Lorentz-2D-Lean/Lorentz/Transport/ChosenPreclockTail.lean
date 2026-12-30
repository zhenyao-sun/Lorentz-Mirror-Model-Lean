module

public import Lorentz.Transport.PreclockCircuitCount
public import Lorentz.Transport.ChosenIntegration

@[expose] public section

namespace Lorentz.Transport

open Exposure ScaleParameterBudget MeasureTheory Filter
open scoped Classical ENNReal

variable {q : ℝ} {hq : 0 < q ∧ q < 1} {n : ℕ → ℕ}

local notation "M" => moderate q hq n
local notation "L" => blockSide q hq n

theorem le_dyadic_transport_block {j v : ℕ} {s : ℝ} (hM : 1 ≤ M j)
    (hlo : proximity q hq n j s * (M j)^(-(1/10 : ℝ)) ≤ (2 : ℝ)^v) :
    L j s ≤ (2 : ℝ)^v * (M j)^8 := by
  have hm := zero_lt_one.trans_le hM
  have hg := proximity_nonneg q hq n hm s
  have hr : (M j)⁻¹ ≤ (M j)^(-(1/10 : ℝ)) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hM (by norm_num)
  have h₁ : proximity q hq n j s / M j ≤ (2 : ℝ)^v := by
    rw [div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_left hr hg).trans hlo
  have h₂ : lambda q hq n j s / M j ≤ proximity q hq n j s := le_max_right _ _
  have hScale := (div_le_iff₀ hm).mp h₂
  have hG := (div_le_iff₀ hm).mp h₁
  calc
    L j s ≤ (M j)^6 * ((2 : ℝ)^v * M j * M j) :=
      mul_le_mul_of_nonneg_left (hScale.trans (mul_le_mul_of_nonneg_right hG hm.le)) (by positivity)
    _ = _ := by ring

/-- The actual pre-clock list in a chosen-scale local physical window
has the packing tail at the source's M^52 cutoff. -/
theorem chosenPreclockCircuits_count_tail_of_window
    (h : Tendsto (fun j ↦ packing q hq n j / heightBudget (n j)) atTop atTop)
    (hmax : ∀ j v, v ≤ n j → κ q hq v ≤ packing q hq n j)
    {A : ℝ} (hA : 0 ≤ A) :
    ∀ᶠ j in atTop, ∀ (input : EnergyInput q hq n j) (code : Dart ↪ ℕ) (c : Vertex)
      (r : ℕ) (v : ℕ) (s : ℝ) (W : Finset Vertex), W ⊆ square c r → v ∈ chosenTransportBand q hq n j s →
      (r : ℝ) ≤ A * L j s + 1 → W ⊆ input.sites →
      finiteExposureLaw input.sites input.exterior input.tile q hq input.mass input.cap {a |
        (M j)^52 ≤ ((preclockCircuits code W (Exposure.fill input.sites input.exterior a.1) v).card : ℝ)} ≤
        ENNReal.ofReal ((19*(A+2))^2 * 2892 * ((M j)^34)⁻¹) := by
  filter_upwards [moderate_sq_eventually q hq n (packing_tendsto q hq n h)] with j hm
  intro input code c r v s W hW hv hrad hsites
  have hlo := (Finset.mem_filter.mp hv).2.1
  have hvU := (Finset.mem_Icc.mp (Finset.mem_filter.mp hv).1).2
  let D := (2 : ℕ)^v
  let k := r / D + 1
  have hD : 0 < D := by unfold D; positivity
  have hDR : (D : ℝ) = (2 : ℝ)^v := by simp [D]
  have hhD : (1 : ℝ) ≤ D := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) |>.trans_eq hDR.symm
  have hLp : L j s ≤ (D : ℝ) * (M j)^8 := by rw [hDR]; exact le_dyadic_transport_block hm.2 hlo
  have hmod : (r : ℕ) % D < D := Nat.mod_lt _ hD
  have hmul : D * (r / D) + r % D = r := Nat.div_add_mod r D
  have hK : r ≤ D*k := by
    change r ≤ D*(r/D+1)
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have hkr : (k : ℝ) ≤ (A+2)*(M j)^8 := by
    have hkR : ((D : ℝ) * (k : ℝ)) ≤ (r : ℝ) + D := by
      have he : D*k ≤ r+D := by
        change D*(r/D+1) ≤ r+D
        rw [Nat.mul_add,Nat.mul_one]
        omega
      exact_mod_cast he
    have hM8 : (1 : ℝ) ≤ (M j)^8 := one_le_pow₀ hm.2
    apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hhD)
    have hDM := mul_le_mul_of_nonneg_left hM8 (show 0 ≤ (D : ℝ) by positivity)
    calc
      (D : ℝ) * (k : ℝ) ≤ (r : ℝ)+D := hkR
      _ ≤ A * L j s + 1 + D := add_le_add hrad le_rfl
      _ ≤ A * ((D : ℝ) * (M j)^8) + D + D :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left hLp hA) hhD) le_rfl
      _ ≤ (D : ℝ) * ((A+2)*(M j)^8) := by linarith only [hDM]
  have hκ : κ q hq v ≤ 2892 * (M j)^2 := by
    by_cases hv' : v ≤ n j
    · exact ((hmax j v hv').trans hm.1).trans (le_mul_of_one_le_left (sq_nonneg _) (by norm_num))
    · have hp : (2 : ℝ)^(v-n j) ≤ 4 := by
        exact (pow_le_pow_right₀ (by norm_num) (show v-n j ≤ 2 by omega)).trans_eq (by norm_num)
      calc
        _ ≤ 723 * (2 : ℝ)^(v-n j) * packing q hq n j := ForwardPacking.kappa_le_forward q hq (by omega)
        _ ≤ 723*4*(M j)^2 := by
          have hK : 0 ≤ packing q hq n j := zero_le_one.trans (one_le_κ q hq _)
          gcongr
          exact hm.1
        _ = _ := by ring
  have hm0 := zero_lt_one.trans_le hm.2
  have h := preclockCircuits_exposure_count_tail_of_window input.sites input.exterior input.tile q hq
    input.mass input.cap code c r v k W hW hsites (Nat.zero_lt_succ _) (hK.trans (by change D*k ≤ 8*(D*k)+1; omega))
    (show 0 < (M j)^52 by positivity)
  apply h.trans (ENNReal.ofReal_le_ofReal ?_)
  calc
    _ ≤ ((19*((A+2)*(M j)^8))^2 * (2892*(M j)^2)) / (M j)^52 := by
      have hκ0 : 0 ≤ κ q hq v := zero_le_one.trans (one_le_κ q hq v)
      gcongr
    _ = _ := by field_simp <;> ring

theorem chosenPreclockCircuits_count_tail
    (h : Tendsto (fun j ↦ packing q hq n j / heightBudget (n j)) atTop atTop)
    (hmax : ∀ j v, v ≤ n j → κ q hq v ≤ packing q hq n j)
    {A : ℝ} (hA : 0 ≤ A) :
    ∀ᶠ j in atTop, ∀ (input : EnergyInput q hq n j) (code : Dart ↪ ℕ) (c : Vertex)
      (r : ℕ) (v : ℕ) (s : ℝ), v ∈ chosenTransportBand q hq n j s →
      (r : ℝ) ≤ A * L j s + 1 → square c r ⊆ input.sites →
      finiteExposureLaw input.sites input.exterior input.tile q hq input.mass input.cap {a |
        (M j)^52 ≤ ((preclockCircuits code (square c r) (Exposure.fill input.sites input.exterior a.1) v).card : ℝ)} ≤
        ENNReal.ofReal ((19*(A+2))^2 * 2892 * ((M j)^34)⁻¹) := by
  filter_upwards [chosenPreclockCircuits_count_tail_of_window h hmax hA] with j hj
  intro input code c r v s hv hrad hsites
  exact hj input code c r v s _ Finset.Subset.rfl hv hrad hsites

end Lorentz.Transport
