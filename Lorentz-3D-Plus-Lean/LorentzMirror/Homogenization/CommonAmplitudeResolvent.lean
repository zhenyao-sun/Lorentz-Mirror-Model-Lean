import Mathlib.Analysis.Distribution.FourierMultiplier
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open scoped SchwartzMap Laplacian
open FourierTransform

namespace LorentzMirror.Homogenization

open Complex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The positive-mass Fourier symbol has a tempered reciprocal,
including when the diffusion coefficient is zero. -/
theorem massiveFourierSymbol_reciprocal_growth (m a : ℝ) (hm : 0 < m) (ha : 0 ≤ a) :
    (fun x : E => (((m + a*‖x‖^2 : ℝ) : ℂ))⁻¹).HasTemperateGrowth := by
  let c := Real.sqrt (a/m)
  let L : E →L[ℝ] E := c • ContinuousLinearMap.id ℝ E
  have hL : (L : E → E).HasTemperateGrowth := by fun_prop
  have h := (Function.hasTemperateGrowth_one_add_norm_sq_rpow E (-1)).comp hL
  have hR := Complex.ofRealCLM.hasTemperateGrowth.comp ((Function.HasTemperateGrowth.const (m⁻¹)).mul h)
  convert hR using 1
  funext x
  symm
  change Complex.ofReal (m⁻¹*((1+‖L x‖^2) ^ (-1 : ℝ))) = _
  rw [Real.rpow_neg_one,← Complex.ofReal_inv]
  congr 1
  have hnorm : ‖L x‖^2 = (a/m)*‖x‖^2 := by
    change ‖c • x‖^2 = _
    rw [norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt (div_nonneg ha hm.le)]
  rw [hnorm,← mul_inv]
  congr 1
  field_simp [hm.ne']
  <;> ring

/-- The exact inverse comparison on tempered distributions for the
positive-mass continuum equation used by the common multiplier test.
The zero-diffusion case uses the same inverse. -/
theorem massiveLaplacian_injective (m D : ℝ) (hm : 0 < m) (hD : 0 ≤ D) :
    Function.Injective (fun u : 𝓢'(E, ℂ) => (m : ℂ) • u - (D : ℂ) • Δ u) := by
  let a := D*(2*Real.pi)^2
  let g (x : E) : ℂ := (m + a*‖x‖^2 : ℝ)
  let inv (x : E) : ℂ := (g x)⁻¹
  have hg : g.HasTemperateGrowth := by dsimp [g]; fun_prop
  have hi : inv.HasTemperateGrowth := massiveFourierSymbol_reciprocal_growth m a hm (by dsimp [a]; positivity)
  have hginv : g * inv = fun _ => 1 := by
    funext x
    have hp : 0 < m + a*‖x‖^2 := by dsimp [a]; positivity
    simpa [g,inv] using mul_inv_cancel₀ (show g x ≠ 0 by
      change ((m+a*‖x‖^2 : ℝ) : ℂ) ≠ 0
      exact_mod_cast hp.ne')
  have he (u : 𝓢'(E, ℂ)) :
      TemperedDistribution.fourierMultiplierCLM ℂ g u =
        (m : ℂ) • u - (D : ℂ) • Δ u := by
    rw [TemperedDistribution.laplacian_eq_fourierMultiplierCLM]
    let R (x : E) : ℂ := (‖x‖^2 : ℝ)
    have hR : R.HasTemperateGrowth := by dsimp [R]; fun_prop
    have haR : ((a : ℂ) • R).HasTemperateGrowth := by fun_prop
    have hgsum : g = (fun _ => (m : ℂ)) + ((a : ℂ) • R) := by
      funext x
      simp [g,R]
    have hadd : TemperedDistribution.fourierMultiplierCLM ℂ g u =
        TemperedDistribution.fourierMultiplierCLM ℂ (fun _ => (m : ℂ)) u +
          TemperedDistribution.fourierMultiplierCLM ℂ ((a : ℂ) • R) u := by
      rw [hgsum]
      have hc : (fun _ : E => (m : ℂ)).HasTemperateGrowth := Function.HasTemperateGrowth.const _
      simp only [TemperedDistribution.fourierMultiplierCLM_apply,
        TemperedDistribution.smulLeftCLM_add hc haR,ContinuousLinearMap.add_apply,FourierTransform.fourierInv_add]
    rw [hadd,TemperedDistribution.fourierMultiplierCLM_const,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply,TemperedDistribution.fourierMultiplierCLM_smul hR,
      ContinuousLinearMap.smul_apply]
    simp only [R,sub_eq_add_neg,smul_neg,neg_smul,neg_neg]
    let u' := TemperedDistribution.fourierMultiplierCLM ℂ R u
    have hs : (a : ℂ) • u' = (D : ℂ) • (((2 * Real.pi)^2 : ℝ) • u') := by
      calc
        _ = (D : ℂ) • (Complex.ofReal ((2 * Real.pi)^2) • u') := by
          rw [smul_smul,← Complex.ofReal_mul]
        _ = _ := congrArg (fun x : 𝓢'(E, ℂ) => (D : ℂ) • x)
          (RCLike.real_smul_eq_coe_smul (K := ℂ) ((2 * Real.pi)^2) u').symm
    exact congrArg (fun x : 𝓢'(E, ℂ) => (m : ℂ) • u + x) hs
  intro u v huv
  have huv' : TemperedDistribution.fourierMultiplierCLM ℂ g u =
      TemperedDistribution.fourierMultiplierCLM ℂ g v := (he u).trans (huv.trans (he v).symm)
  have h := congrArg (TemperedDistribution.fourierMultiplierCLM ℂ inv) huv'
  simpa only [TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply hg hi,
    hginv,TemperedDistribution.fourierMultiplierCLM_const,one_smul,ContinuousLinearMap.id_apply] using h

/-- The continuum plane wave with angular frequency (2\pi\xi), as
the Fourier inverse of a point mass. -/
noncomputable def physicalPlaneWave (ξ : E) : 𝓢'(E, ℂ) :=
  𝓕⁻ (TemperedDistribution.delta ξ)

theorem physicalPlaneWave_apply (ξ : E) (φ : 𝓢(E, ℂ)) :
    physicalPlaneWave ξ φ =
      ∫ x, Complex.exp (2 * Real.pi * Complex.I * inner ℝ x ξ) * φ x := by
  rw [physicalPlaneWave,TemperedDistribution.fourierInv_apply,TemperedDistribution.delta_apply,
    SchwartzMap.fourierInv_coe,Real.fourierInv_eq']
  apply MeasureTheory.integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by simp [smul_eq_mul, mul_comm, mul_left_comm]

private theorem physicalPlaneWave_multiplier (ξ : E) (g : E → ℂ) (hg : g.HasTemperateGrowth) :
    TemperedDistribution.fourierMultiplierCLM ℂ g (physicalPlaneWave ξ) =
      g ξ • physicalPlaneWave ξ := by
  rw [physicalPlaneWave,TemperedDistribution.fourierMultiplierCLM_apply,FourierTransform.fourier_fourierInv_eq]
  have h : TemperedDistribution.smulLeftCLM ℂ g (TemperedDistribution.delta ξ) =
      g ξ • TemperedDistribution.delta ξ := by
    ext φ
    simp [TemperedDistribution.smulLeftCLM_apply_apply,SchwartzMap.smulLeftCLM_apply,hg,smul_eq_mul]
  rw [h,FourierTransform.fourierInv_smul]

/-- The unique distributional plane-wave amplitude for the
positive-mass limiting equation, with its common multiplier z. -/
theorem massiveLaplacian_planeWave_solution (m D : ℝ) (hm : 0 < m) (hD : 0 ≤ D)
    (ξ : E) (z : ℂ) (u : 𝓢'(E, ℂ))
    (he : (m : ℂ) • u - (D : ℂ) • Δ u = ((m : ℂ)*z) • physicalPlaneWave ξ) :
    u = (z * ((m : ℂ) / (m + D*(2*Real.pi)^2*‖ξ‖^2 : ℝ))) • physicalPlaneWave ξ := by
  apply massiveLaplacian_injective m D hm hD
  dsimp only
  rw [he]
  let M := m + D*(2*Real.pi)^2*‖ξ‖^2
  let c := z * ((m : ℂ) / (M : ℂ))
  have hM : 0 < M := by dsimp [M]; positivity
  let g (x : E) : ℂ := Complex.ofReal (‖x‖^2)
  have hg : g.HasTemperateGrowth := by dsimp [g]; fun_prop
  have hp : Δ (physicalPlaneWave ξ) =
      -((2*Real.pi)^2 * ‖ξ‖^2 : ℝ) • physicalPlaneWave ξ := by
    rw [TemperedDistribution.laplacian_eq_fourierMultiplierCLM]
    change -((2*Real.pi)^2 : ℝ) •
      TemperedDistribution.fourierMultiplierCLM ℂ g (physicalPlaneWave ξ) = _
    rw [physicalPlaneWave_multiplier ξ g hg]
    have hsc : g ξ • physicalPlaneWave ξ = (‖ξ‖^2 : ℝ) • physicalPlaneWave ξ :=
      (RCLike.real_smul_eq_coe_smul (K := ℂ) (‖ξ‖^2) (physicalPlaneWave ξ)).symm
    rw [hsc,smul_smul,neg_mul]
  change ((m : ℂ)*z) • physicalPlaneWave ξ =
    (m : ℂ) • (c • physicalPlaneWave ξ) - (D : ℂ) • Δ (c • physicalPlaneWave ξ)
  have hsmul : Δ (c • physicalPlaneWave ξ) = c • Δ (physicalPlaneWave ξ) := by
    simpa only [TemperedDistribution.laplacianCLM_apply] using
      (LineDeriv.laplacianCLM ℂ E 𝓢'(E, ℂ)).map_smul c (physicalPlaneWave ξ)
  rw [hsmul,hp,
    RCLike.real_smul_eq_coe_smul (K := ℂ) (-((2*Real.pi)^2*‖ξ‖^2)) (physicalPlaneWave ξ)]
  simp only [smul_smul,← sub_smul]
  have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  apply congrArg (fun x : ℂ => x • physicalPlaneWave ξ)
  calc
    (m : ℂ)*z = c*(M : ℂ) := by
      dsimp only [c]
      field_simp [hMc]
      <;> ring
    _ = _ := by
      change c*(Complex.ofReal (m + D*(2*Real.pi)^2*‖ξ‖^2)) = _
      push_cast
      ring_nf
      rfl

end LorentzMirror.Homogenization
