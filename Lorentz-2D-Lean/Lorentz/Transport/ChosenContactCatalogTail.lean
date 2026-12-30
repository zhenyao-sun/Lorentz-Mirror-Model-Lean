module

public import Lorentz.Transport.LocalContactCatalog
public import Lorentz.Transport.ChosenPreclockTail

@[expose] public section

namespace Lorentz.Transport

open Exposure Geometry ScaleParameterBudget MeasureTheory Filter
open scoped Classical ENNReal Topology

variable {q : ℝ} {hq : 0 < q ∧ q < 1} {n : ℕ → ℕ}

local notation "M" => moderate q hq n
local notation "L" => blockSide q hq n

/-- On the chosen in-band scales the actual local return-catalog
failure is at most inverse-34 in the moderate scale under the finite
exposure law, while the number of usable returns is linear in κ_v. -/
theorem chosenRotatedLocalTransportCatalog_tail_eventually
    (h : Tendsto (fun j ↦ packing q hq n j / heightBudget (n j)) atTop atTop)
    {A : ℝ} (hA : 0 ≤ A) :
    ∃ ζ C : ℝ, 0 < ζ ∧ 0 ≤ C ∧
      ∀ᶠ j in atTop, ∀ (input : EnergyInput q hq n j) (extrema : Finset Vertex)
        (c : Vertex) (r r₀ v turn : ℕ) (s : ℝ),
        v ∈ chosenTransportBand q hq n j s →
        extrema ⊆ square c r → extrema ⊆ square 0 r₀ → (r : ℝ) ≤ A * L j s + 1 →
        (∀ k : Fin 256, ∀ x ∈ extrema, ∀ y ∈ square x (9 * transportRouteUnit v k),
          (rotateVertex.symm^[turn]) y ∈ input.sites) →
        ∃ m : ℕ, ζ * κ q hq v ≤ m ∧
          finiteExposureLaw input.sites input.exterior input.tile q hq input.mass input.cap {a |
            ∃ k : Fin 256, ∃ x ∈ extrema,
              (lowerReturnStarts (transportSupportCut r₀ x (transportRouteUnit v k)) x
                (transportRouteUnit v k) ((rotateConfig^[turn])
                  (fill input.sites input.exterior a.1))).card < m} ≤
            ENNReal.ofReal (C * ((M j)^34)⁻¹) := by
  obtain ⟨ζ,K,hζ,hK,hTail⟩ := exists_localTransportCatalog_return_tail q hq
  obtain ⟨c,hc,hPacking⟩ := chosenBand_packing_lower_eventually q hq n h
  let D : ℝ := 256 * (2 * ((2 : ℝ)^524 * (A+1) + 1) + 1)^2
  let b := ζ/c/1536
  have hb : 0 < b := by unfold b; positivity
  refine ⟨ζ/4,D,by positivity,by unfold D; positivity,?_⟩
  have hm := moderate_tendsto q hq n (packing_tendsto q hq n h)
  have hQuarter := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/4)).comp hm
  have hExpLim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 200 b hb).comp hQuarter
  have hExp := hExpLim.eventually_le_const (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [hPacking,hm.eventually_ge_atTop 1,hQuarter.eventually_ge_atTop (K*c),
    hExp,chosenTransportRouteUnits_eventually q hq n h 0] with j hP hm hQ hE hunit
  intro input extrema center r r₀ v turn s hv hnear hcenter hrad hsites
  have hκ := hP v (Finset.mem_filter.mp hv).1
  have hv' := (hunit s v (Finset.mem_filter.mp hv).2.1).1
  have hQ' : K*c ≤ (M j)^(1/4 : ℝ) := hQ
  have hKv : K ≤ κ q hq v := ((le_div_iff₀ hc).mpr hQ').trans hκ
  let u := transportRouteUnit v 0
  let B := r/u+1
  have hu : 0 < u := by unfold u transportRouteUnit; positivity
  have hU : 0 < (u : ℝ) := Nat.cast_pos.mpr hu
  have hDvd := Nat.div_add_mod r u
  have hMd := Nat.mod_lt r hu
  have hB : r ≤ u*B := by
    change r ≤ u*(r/u+1)
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have hB₀ : (B : ℝ) ≤ (r : ℝ)/(u : ℝ)+1 := by
    have hh : ((r/u : ℕ) : ℝ) ≤ (r : ℝ)/(u : ℝ) := by
      apply (le_div_iff₀ hU).mpr
      exact_mod_cast Nat.div_mul_le_self r u
    simpa only [B,Nat.cast_add,Nat.cast_one] using add_le_add hh (le_refl (1 : ℝ))
  have hunitDyad : (u : ℝ) * (2 : ℝ)^524 = (2 : ℝ)^v := by
    unfold u
    rw [transportRouteUnit_eq v 0 hv']
    have hindex : v - (524 - 2 * (0 : Fin 256).val) + 524 = v := by
      change v - 524 + 524 = v
      omega
    push_cast
    rw [← pow_add,hindex]
  have hL := le_dyadic_transport_block hm (Finset.mem_filter.mp hv).2.1
  have h8 : 1 ≤ (M j)^8 := one_le_pow₀ hm
  have hdyad : 1 ≤ (2 : ℝ)^v := one_le_pow₀ (by norm_num)
  have hpow : 1 ≤ (2 : ℝ)^v * (M j)^8 := one_le_mul_of_one_le_of_one_le hdyad h8
  have hBr : (B : ℝ) ≤ ((2 : ℝ)^524 * (A+1) + 1) * (M j)^8 := by
    have hl := mul_le_mul_of_nonneg_left hL hA
    have hh : (r : ℝ) ≤ ((2 : ℝ)^524 * (A+1) * (M j)^8) * (u : ℝ) := by
      calc
        _ ≤ A * L j s + 1 := hrad
        _ ≤ (A+1)*((2 : ℝ)^v * (M j)^8) := by linarith only [hl,hpow]
        _ = _ := by rw [← hunitDyad]; ring
    exact hB₀.trans ((add_le_add ((div_le_iff₀ hU).mpr hh) h8).trans_eq (by ring))
  obtain ⟨m,hmass,hProb⟩ := hTail extrema r₀ v hcenter hKv
  refine ⟨m,hmass,?_⟩
  rw [finiteExposureLaw_rotatedLocalTransportReturns_eq_iid _ _ _ _ _ _ _ _ _ _ _ _ hsites]
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
  apply ENNReal.ofReal_le_ofReal
  have hcc := localTransportCatalog_card_le extrema center r v B hv' hnear hB
  have hcard : ((localTransportCatalog extrema v).card : ℝ) ≤ D * (M j)^16 := by
    have hc₁ : ((localTransportCatalog extrema v).card : ℝ) ≤ 256 * (2*(B : ℝ)+1)^2 := by
      exact_mod_cast hcc
    have hc₂ : 2*(B : ℝ)+1 ≤ (2*((2 : ℝ)^524 * (A+1)+1)+1) * (M j)^8 := by
      linarith only [hBr,h8]
    exact hc₁.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hc₂ 2) (by norm_num)).trans_eq
      (by unfold D; ring))
  have hDecay : Real.exp (-(ζ * κ q hq v)/1536) ≤ ((M j)^50)⁻¹ := by
    have hp : ((M j)^(1/4 : ℝ))^(200 : ℝ) = (M j)^50 := by
      rw [← Real.rpow_mul (by positivity : 0 ≤ M j),show (1/4 : ℝ)*200 = (50 : ℕ) by norm_num,
        Real.rpow_natCast]
    have he : (M j)^50 * Real.exp (-b*(M j)^(1/4 : ℝ)) ≤ 1 := by
      rw [← hp]
      exact hE
    have hn : -(ζ * κ q hq v)/1536 ≤ -b*(M j)^(1/4 : ℝ) := by
      have hh := mul_le_mul_of_nonneg_left hκ hζ.le
      have hn := div_le_div_of_nonneg_right (neg_le_neg hh) (by norm_num : (0 : ℝ) ≤ 1536)
      exact hn.trans_eq (by unfold b; ring)
    refine (Real.exp_le_exp.mpr hn).trans ?_
    rw [inv_eq_one_div,le_div_iff₀ (by positivity)]
    simpa only [mul_comm] using he
  calc
    _ ≤ ((localTransportCatalog extrema v).card : ℝ) * Real.exp (-(ζ * κ q hq v)/1536) := hProb
    _ ≤ D * (M j)^16 * ((M j)^50)⁻¹ :=
      mul_le_mul hcard hDecay (Real.exp_nonneg _) (by unfold D; positivity)
    _ = _ := by field_simp

theorem chosenLocalTransportCatalog_tail_eventually
    (h : Tendsto (fun j ↦ packing q hq n j / heightBudget (n j)) atTop atTop)
    {A : ℝ} (hA : 0 ≤ A) :
    ∃ ζ C : ℝ, 0 < ζ ∧ 0 ≤ C ∧
      ∀ᶠ j in atTop, ∀ (input : EnergyInput q hq n j) (extrema : Finset Vertex)
        (c : Vertex) (r r₀ v : ℕ) (s : ℝ),
        v ∈ chosenTransportBand q hq n j s →
        extrema ⊆ square c r → extrema ⊆ square 0 r₀ → (r : ℝ) ≤ A * L j s + 1 →
        (∀ k : Fin 256, ∀ x ∈ extrema, square x (9 * transportRouteUnit v k) ⊆ input.sites) →
        ∃ m : ℕ, ζ * κ q hq v ≤ m ∧
          finiteExposureLaw input.sites input.exterior input.tile q hq input.mass input.cap {a |
            ∃ k : Fin 256, ∃ x ∈ extrema,
              (lowerReturnStarts (transportSupportCut r₀ x (transportRouteUnit v k)) x
                (transportRouteUnit v k) (fill input.sites input.exterior a.1)).card < m} ≤
            ENNReal.ofReal (C * ((M j)^34)⁻¹) := by
  obtain ⟨ζ,C,hζ,hC,h⟩ := chosenRotatedLocalTransportCatalog_tail_eventually h hA
  refine ⟨ζ,C,hζ,hC,?_⟩
  filter_upwards [h] with j hj
  intro input extrema c r r₀ v s hv hnear hcenter hrad hsites
  exact hj input extrema c r r₀ v 0 s hv hnear hcenter hrad (fun k x hx y hy ↦ hsites k x hx hy)

end Lorentz.Transport
