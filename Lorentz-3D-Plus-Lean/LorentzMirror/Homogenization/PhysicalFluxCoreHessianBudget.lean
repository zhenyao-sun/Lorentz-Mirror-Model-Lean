import LorentzMirror.Homogenization.PhysicalFluxCylinderDisplacement
import LorentzMirror.Homogenization.PhysicalFluxMomentBudget
import LorentzMirror.Homogenization.PhysicalFluxRemainderAssembly

open MeasureTheory
open scoped Classical BigOperators ENNReal unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]

/-- Cauchy--Schwarz on the original physical departing core slot.
This controls the Hessian quotient error at the supported core
tail by its actual incidence L² current and jump fourth moment. -/
theorem rootedCore_current_mul_displacementSq_lintegral_le (L M K h p : ℝ) (rank : State d → ℕ)
    (rate : I) (a : State d) (i : Fin d) (J : RootedSignedSample b d → ℝ)
    (hJ : AEMeasurable J (rootedSignedLaw b d p rate)) :
    let μ := rootedSignedLaw b d p rate
    let D := rootedCoreDepartureDisplacement (B := B) L M K h rank a i
    (∫⁻ z, ENNReal.ofReal |J z| * (ENNReal.ofReal |D z|)^2 ∂μ) ≤
      (∫⁻ z, (ENNReal.ofReal |J z|)^2 ∂μ) ^ (1/2 : ℝ) *
      (∫⁻ z, ENNReal.ofReal (rootedInfiniteFluxSlotMoment (B := B) L M K h rank (.inl a) i 4 z)
        ∂μ) ^ (1/2 : ℝ) := by
  intro μ D
  have hD : Measurable D := measurable_rootedCoreDepartureDisplacement L M K h rank a i
  have hB := flux_current_times_displacement_sq_le μ
    (fun z => ENNReal.ofReal |J z|) (fun z => ENNReal.ofReal |D z|)
    (by simpa only [Real.norm_eq_abs] using hJ.norm.ennreal_ofReal)
    (by simpa only [Real.norm_eq_abs] using hD.norm.ennreal_ofReal.aemeasurable)
  have he (z : RootedSignedSample b d) : (ENNReal.ofReal |D z|)^4 =
      ENNReal.ofReal (rootedInfiniteFluxSlotMoment (B := B) L M K h rank (.inl a) i 4 z) := by
    unfold D rootedCoreDepartureDisplacement rootedInfiniteFluxSlotMoment
    split
    · rw [← ENNReal.ofReal_pow (abs_nonneg _)]
      rfl
    · simp
  simpa only [he] using hB

/-- The same Cauchy--Schwarz bound on an actual receiving core slot
uses the arrival fourth moment and the current read at that core. -/
theorem rootedCore_arrivalCurrent_mul_displacementSq_lintegral_le
    (L M K h p : ℝ) (rank : State d → ℕ) (rate : I) (a : State d) (i : Fin d)
    (J : RootedSignedSample b d → ℝ) (hJ : AEMeasurable J (rootedSignedLaw b d p rate)) :
    let μ := rootedSignedLaw b d p rate
    let D z := ENNReal.ofReal (rootedArrivalFluxSlotMoment (B := B) L M K h rank (.inl a) i 1 z)
    (∫⁻ z, ENNReal.ofReal |J z| * (D z)^2 ∂μ) ≤
      (∫⁻ z, (ENNReal.ofReal |J z|)^2 ∂μ) ^ (1/2 : ℝ) *
      (∫⁻ z, ENNReal.ofReal (rootedArrivalFluxSlotMoment (B := B) L M K h rank (.inl a) i 4 z)
        ∂μ) ^ (1/2 : ℝ) := by
  intro μ D
  have hD : Measurable D := (measurable_rootedArrivalFluxSlotMoment (B := B) L M K h rank (.inl a) i 1).ennreal_ofReal
  have hB := flux_current_times_displacement_sq_le μ (fun z => ENNReal.ofReal |J z|) D
    (by simpa only [Real.norm_eq_abs] using hJ.norm.ennreal_ofReal) hD.aemeasurable
  have he (z : RootedSignedSample b d) : (D z)^4 =
      ENNReal.ofReal (rootedArrivalFluxSlotMoment (B := B) L M K h rank (.inl a) i 4 z) := by
    unfold D rootedArrivalFluxSlotMoment
    split
    · rw [pow_one,← ENNReal.ofReal_pow (abs_nonneg _)]
    · simp
  simpa only [he] using hB

/-- The actual derivative quotient in the current times head value
term is approximated by the Hessian at the physical tail. -/
theorem RootedFluxPairing.smoothFluxHessian_quotient_error
    {L M K h : ℝ} {rank : State d → ℕ} {z : RootedSignedSample b d}
    (P : RootedFluxPairing (B := B) L M K h rank z)
    (ψ : Space d → ℝ) (hψ : ContDiff ℝ 2 ψ) (C : ℝ)
    (hC : ∀ v, ‖iteratedFDeriv ℝ 2 ψ v‖ ≤ C)
    (ε : ℝ) (hε : 0 < ε) (e : RootedFluxArrow (B := B) L M K h rank z)
    (J : ℝ) (u : ℂ) (hu : ‖u‖ ≤ 1) :
    let x := RootedFluxPairing.vertexPosition (P.network.tail e)
    let y := RootedFluxPairing.vertexPosition (P.network.head e)
    ‖(J : ℂ) * u * ((((ψ (ε • y) - ψ (ε • x))/ε -
      ∑ i, P.displacement i e * fderiv ℝ ψ (ε • x) (PiLp.single 2 i 1)) : ℝ) : ℂ)‖ ≤
      C * ε * (|J| * ‖y-x‖^2) := by
  intro x y
  have he : ε • x + ε • (y-x) = ε • y := by rw [smul_sub,add_sub_cancel]
  have hf : fderiv ℝ ψ (ε • x) (ε • (y-x)) =
      ε * ∑ i, P.displacement i e * fderiv ℝ ψ (ε • x) (PiLp.single 2 i 1) := by
    rw [map_smul,fluxContinuousLinearMap_apply_coordinates]
    rfl
  have hT := smoothFlux_headDerivative_remainder ψ hψ (ε • x) (ε • (y-x)) C hC
  rw [he,hf,norm_smul,Real.norm_of_nonneg hε.le,mul_pow] at hT
  have hD : |(ψ (ε • y) - ψ (ε • x))/ε -
        ∑ i, P.displacement i e * fderiv ℝ ψ (ε • x) (PiLp.single 2 i 1)| ≤ C * ε * ‖y-x‖^2 := by
    rw [show (ψ (ε • y) - ψ (ε • x))/ε -
          ∑ i, P.displacement i e * fderiv ℝ ψ (ε • x) (PiLp.single 2 i 1) =
        (ψ (ε • y) - ψ (ε • x) -
          ε * ∑ i, P.displacement i e * fderiv ℝ ψ (ε • x) (PiLp.single 2 i 1))/ε by
          field_simp [hε.ne']]
    rw [abs_div,abs_of_pos hε]
    apply (div_le_iff₀ hε).mpr
    exact hT.trans_eq (by ring)
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  calc
    _ ≤ |J| * 1 * (C * ε * ‖y-x‖^2) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hu (abs_nonneg _)) hD (abs_nonneg _)
      positivity
    _ = _ := by ring

end LorentzMirror.Homogenization
