import LorentzMirror.Homogenization.PhysicalFluxTestedError
import LorentzMirror.Homogenization.PhysicalFluxLeadingLimit
import LorentzMirror.Homogenization.PhysicalFluxCoreHeadAssembly
import LorentzMirror.Homogenization.PhysicalFluxTerminalHeadLimit

open MeasureTheory Filter
open scoped Classical BigOperators ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b B d : ℕ} [NeZero b] [NeZero B]

/-- Pass the exact original-law expansion to the terminal-mass
limit. The normalization is one half of the common leading weak
pairing. Errors are measured before applying the multiplier. -/
theorem tendsto_rootedTestedTerminalMass_of_physicalLimits
    (L M K h p : ℝ) (rank : State d → ℕ) (rates : ℕ → I) (ε : ℕ → ℝ) (k : Space d)
    (W : ℕ → Finset (Site d)) (φ : Space d → ℝ) (ψ : Fin d → Space d → ℝ)
    (J : ℕ → Fin d → State d → RootedSignedSample b d → ℝ)
    (Z : ℕ → RootedSignedSample b d → ℂ) (hZb : ∀ l z, ‖Z l z‖ ≤ 1) (limit : ℂ) :
    let μ l := rootedSignedLaw b d p (rates l)
    let f l := midpointFourierPayoff k (ε l)
    let T l := rootedTestedTerminalMass (B := B) L M K h rank (W l) (ε l) (f l) φ
    let G l := rootedFluxLeadingSum (B := B) L M K h rank (W l) (ε l) (f l) ψ (J l)
    let H l := rootedHessianHeadSum (B := B) L M K h rank (W l) (ε l) (f l) ψ (J l)
    (∀ᶠ l in atTop, Integrable (fun z => Z l z * T l z) (μ l) ∧
      Integrable (fun z => Z l z * G l z) (μ l) ∧ Integrable (fun z => Z l z * H l z) (μ l)) →
    Tendsto (fun l => ∫⁻ z, ENNReal.ofReal ‖2*T l z-G l z-H l z‖ ∂μ l) atTop (𝓝 0) →
    Tendsto (fun l => star (∫ z, Z l z * G l z ∂μ l)) atTop (𝓝 limit) →
    Tendsto (fun l => ∫ z, Z l z * H l z ∂μ l) atTop (𝓝 0) →
    Tendsto (fun l => star (∫ z, Z l z * T l z ∂μ l)) atTop (𝓝 ((2 : ℂ)⁻¹ * limit)) := by
  intro μ f T G H hi he hg hh
  let E l z := 2*T l z-G l z-H l z
  have he' : Tendsto (fun l => (∫⁻ z, ENNReal.ofReal ‖E l z‖ ∂μ l).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def,ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp he
  have hI : Tendsto (fun l => ∫ z, Z l z * E l z ∂μ l) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ he'
    filter_upwards [hi,he.eventually (gt_mem_nhds (show (0:ℝ≥0∞) < ∞ by simp))] with l hl hfinite
    have hZTE : Integrable (fun z => Z l z * E l z) (μ l) := by
      have h' := (((hl.1.const_mul (2:ℂ)).sub hl.2.1).sub hl.2.2)
      convert h' with z
      dsimp only [E,Pi.sub_apply]
      ring
    have hcost (z : RootedSignedSample b d) : ‖Z l z * E l z‖ ≤ ‖E l z‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hZb l z)
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => norm_nonneg _)
      hZTE.norm.aestronglyMeasurable]
    have hcost' := lintegral_mono (μ := μ l) (fun z => ENNReal.ofReal_le_ofReal (hcost z))
    exact ENNReal.toReal_mono (hfinite.ne) hcost'
  have hs : Tendsto (fun l => star (∫ z, Z l z * E l z ∂μ l)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,star_zero] using (continuous_star.tendsto (0:ℂ)).comp hI
  have hh' : Tendsto (fun l => star (∫ z, Z l z * H l z ∂μ l)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,star_zero] using (continuous_star.tendsto (0:ℂ)).comp hh
  have h := ((hs.add hg).add hh').const_mul ((2:ℂ)⁻¹)
  simp only [zero_add,add_zero] at h
  refine h.congr' (hi.mono fun l hl => ?_)
  have heq : (∫ z, Z l z * E l z ∂μ l) =
      2 * (∫ z, Z l z * T l z ∂μ l) -
      (∫ z, Z l z * G l z ∂μ l) - (∫ z, Z l z * H l z ∂μ l) := by
    have hpt (z : RootedSignedSample b d) : Z l z * E l z =
        (2 * (Z l z * T l z) - Z l z * G l z) - Z l z * H l z := by unfold E; ring
    simp_rw [hpt]
    let t z := Z l z * T l z
    let g z := Z l z * G l z
    let h z := Z l z * H l z
    let u z := (2:ℂ)*t z
    have hu : Integrable u (μ l) := hl.1.const_mul _
    change (∫ z, (u-g-h) z ∂μ l) = _
    have hg' : Integrable g (μ l) := hl.2.1
    have hh' : Integrable h (μ l) := hl.2.2
    erw [integral_sub (hu.sub hg') hh',integral_sub hu hg']
    unfold u
    rw [integral_const_mul]
  rw [heq,star_sub,star_sub,star_mul,show star (2:ℂ) = 2 by norm_num]
  ring

end LorentzMirror.Homogenization
