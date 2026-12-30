import LorentzMirror.Affine.OrderedLimit
import LorentzMirror.Homogenization.TransportCoefficient
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

open MeasureTheory Filter Set
open scoped BigOperators Topology unitInterval

namespace LorentzMirror.Affine

/-- The terminal energy in the affine comparison is exactly the energy in
the homogenization identification, with the same coordinate and cut law. -/
theorem terminalAffineEnergy_cube {d : ℕ} (i : Fin d) (side : ℕ) (p : ℝ)
    (rate : I) :
    terminalAffineEnergy i (Moments.cube d side) p rate =
      Homogenization.coordinateEnergy p side rate i := rfl

/-- This consumes the ordered limit from homogenization at fixed density.
The required comparison is an eventual bound on the actual finite-volume
observable. The intermediate limit is whatever the volume theorem supplies. -/
theorem sqrt_coefficient_of_ordered_bound {d : ℕ} {p theta v bound k : ℝ} (hp : 0 < p)
    {B b : ℕ} {i : Fin d}
    (hlimit : Homogenization.HasOrderedEnergyLimit p B b i ((d : ℝ) * theta * v))
    (hbound : OrderedUpper (𝓝[>] (0 : ℝ))
      (fun n rate => |√(terminalAffineEnergy i (Moments.cube d (B * b ^ n)) p
        (Set.projIcc 0 1 zero_le_one rate)) - √k|) bound) :
    |√((d : ℝ) * theta * v) - √k| ≤ bound := by
  obtain ⟨A, hvol, hcut⟩ := hlimit
  apply abs_sqrt_sub_le_of_orderedUpper (b := A) hbound ?_ hcut
  have he : ∀ᶠ rate : ℝ in 𝓝[>] 0, rate ≤ p :=
    mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hp)
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)), he] with rate hpos hle
  simpa only [terminalAffineEnergy_cube] using hvol rate hpos hle

/-- The bound implies strict positivity and a power error for the very
same function `v` that occurs in the supplied homogenization limit. -/
theorem eventually_dilute_same_coefficient {d : ℕ} (hd : 3 ≤ d)
    {v theta : ℝ → ℝ} {C D gamma : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hg : 0 < gamma) (hg1 : gamma ≤ 1)
    (hv : ∀ᶠ p : ℝ in 𝓝[>] 0, 0 ≤ v p)
    (hescape : ∀ᶠ p : ℝ in 𝓝[>] 0, |1 - theta p| ≤ D * p)
    (hroot : ∀ᶠ p : ℝ in 𝓝[>] 0,
      |√((d : ℝ) * theta p * v p) - √((d : ℝ) * diluteVariance d)| ≤ C * p ^ gamma) :
    ∃ K ≥ 0, ∀ᶠ p : ℝ in 𝓝[>] 0, 0 < v p ∧ |v p - diluteVariance d| ≤ K * p ^ gamma := by
  let k := (d : ℝ) * diluteVariance d
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hk : 0 < k := by
    unfold k diluteVariance
    exact mul_pos hd0 (div_pos (by linarith) (mul_pos hd0 (by linarith)))
  have hp0 : Tendsto (fun p : ℝ => p) (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hDlim := hp0.const_mul D
  have hClim := (hp0.rpow_const_nhds_zero hg).const_mul C
  have hhalf : ∀ᶠ p : ℝ in 𝓝[>] 0, D * p < 1 / 2 :=
    hDlim (by simpa only [mul_zero] using Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
  have hsmall : ∀ᶠ p : ℝ in 𝓝[>] 0, C * p ^ gamma < √k :=
    hClim (by simpa only [mul_zero] using Iio_mem_nhds (Real.sqrt_pos.2 hk) :
      Iio (√k) ∈ 𝓝 (C * 0))
  have hone : ∀ᶠ p : ℝ in 𝓝[>] 0, p ≤ 1 :=
    mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds zero_lt_one)
  refine ⟨2 * (C * (2 * √k + C) + k * D) / (d : ℝ), by positivity, ?_⟩
  filter_upwards [hv, hescape, hroot, hhalf, hsmall, self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
    hone] with p hvp hep hrp hdp hsp hp hp1
  have hp' : 0 < p := hp
  have ht : 1 / 2 ≤ theta p := by linarith [(le_abs_self (1 - theta p)).trans hep]
  refine ⟨?_, dilute_error_of_sqrt hd hp' hp1 hg.le hg1 hC hD ht hvp hep hrp⟩
  apply lt_of_le_of_ne hvp
  intro he
  rw [← he, mul_zero, Real.sqrt_zero, zero_sub, abs_neg,
    abs_of_nonneg (Real.sqrt_nonneg k)] at hrp
  exact (not_lt_of_ge hrp) hsp

/-- Quantitative end of the argument with the shared ordered limit. The
finite comparison is supplied for the physical terminal observable, and the
bulk and dual errors are controlled in the same ordered sense. -/
theorem eventually_dilute_of_ordered_estimates {d : ℕ} (hd : 3 ≤ d)
    (axis : Fin d) (B b : ℝ → ℕ) {theta v : ℝ → ℝ}
    (trial dualSq : ℝ → ℕ → ℝ → ℝ) {C₁ C₂ D gamma : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hD : 0 ≤ D) (hg : 0 < gamma) (hg1 : gamma ≤ 1)
    (hv : ∀ᶠ p : ℝ in 𝓝[>] 0, 0 ≤ v p)
    (hescape : ∀ᶠ p : ℝ in 𝓝[>] 0, |1 - theta p| ≤ D * p)
    (hlimit : ∀ᶠ p : ℝ in 𝓝[>] 0, Homogenization.HasOrderedEnergyLimit p (B p) (b p)
      axis ((d : ℝ) * theta p * v p))
    (hfit : ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ n rate,
      |√(terminalAffineEnergy axis (Moments.cube d (B p * b p ^ n)) p
          (Set.projIcc 0 1 zero_le_one rate)) - √(trial p n rate)| ≤ 2 * √(dualSq p n rate))
    (htrial0 : ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ n rate, 0 ≤ trial p n rate)
    (htrial : ∀ᶠ p : ℝ in 𝓝[>] 0,
      OrderedUpper (𝓝[>] (0 : ℝ))
        (fun n rate => |trial p n rate - (d : ℝ) * diluteVariance d|) (C₁ * p ^ (2 * gamma)))
    (hdual : ∀ᶠ p : ℝ in 𝓝[>] 0,
      OrderedUpper (𝓝[>] (0 : ℝ)) (dualSq p) (C₂ * p ^ (2 * gamma))) :
    ∃ K ≥ 0, ∀ᶠ p : ℝ in 𝓝[>] 0, 0 < v p ∧ |v p - diluteVariance d| ≤ K * p ^ gamma := by
  let k := (d : ℝ) * diluteVariance d
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hk : 0 < k := by
    unfold k diluteVariance
    exact mul_pos hd0 (div_pos (by linarith) (mul_pos hd0 (by linarith)))
  let C := C₁ / √k + 2 * √C₂
  have hC : 0 ≤ C := by dsimp [C]; positivity
  apply eventually_dilute_same_coefficient hd hC hD hg hg1 hv hescape
  have hp1 : ∀ᶠ p : ℝ in 𝓝[>] 0, p ≤ 1 :=
    mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds zero_lt_one)
  filter_upwards [hlimit, hfit, htrial0, htrial, hdual, hp1,
    self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with p hl hf ht₀ ht hdu hp₁ hp
  have hp' : 0 < p := hp
  have hdb : 0 ≤ C₂ * p ^ (2 * gamma) := mul_nonneg hC₂ (Real.rpow_nonneg hp'.le _)
  have hroot := ordered_root_bound_of_trial_dual (𝓝[>] (0 : ℝ)) _ _ _ hk hdb ht₀ hf ht hdu
  have hb := sqrt_coefficient_of_ordered_bound hp' hl hroot
  refine hb.trans ?_
  have hsqrt : √(C₂ * p ^ (2 * gamma)) = √C₂ * p ^ gamma := by
    rw [Real.sqrt_mul hC₂, mul_comm (2 : ℝ) gamma, Real.rpow_mul hp'.le, Real.rpow_two,
      Real.sqrt_sq (Real.rpow_nonneg hp'.le _)]
  rw [hsqrt]
  have he := Real.rpow_le_rpow_of_exponent_ge hp' hp₁ (show gamma ≤ 2 * gamma by linarith)
  calc
    _ ≤ C₁ * p ^ gamma / √k + 2 * (√C₂ * p ^ gamma) :=
      add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he hC₁)
        (Real.sqrt_nonneg _)) le_rfl
    _ = C * p ^ gamma := by dsimp [C]; ring

end LorentzMirror.Affine
