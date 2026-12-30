import LorentzMirror.Homogenization.PhysicalFluxSlotStability
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

open MeasureTheory Filter
open scoped Classical ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b d : ℕ} [NeZero b]

/-- Continuity in the zero-law coefficient of the physical weak
pairing against the same spatially resolved limiting slot. -/
theorem norm_fluxWeakCoefficient_sub_le
    (τ : Measure (Space d)) [IsFiniteMeasure τ]
    (ν : Measure (RootedZeroSignedSample b d)) [IsFiniteMeasure ν]
    (w : Lp ℂ 2 (τ.prod ν)) (ψ : Space d → ℂ) (hψ : Measurable ψ)
    (M : ℝ) (hM : 0 ≤ M) (hψb : ∀ x, ‖ψ x‖ ≤ M)
    (F G : RootedZeroSignedSample b d → ℂ) (hF : Measurable F) (hG : Measurable G)
    (hFi : MemLp F 2 ν) (hGi : MemLp G 2 ν) :
    ‖(∫ z, star (w z) * (ψ z.1 * star (F z.2)) ∂τ.prod ν) -
      (∫ z, star (w z) * (ψ z.1 * star (G z.2)) ∂τ.prod ν)‖ ≤
      Real.sqrt (∫ z, ‖w z‖^2 ∂τ.prod ν) * M * Real.sqrt (τ.real Set.univ) *
        Real.sqrt (∫ z, ‖F z-G z‖^2 ∂ν) := by
  let μ := τ.prod ν
  let A (H : RootedZeroSignedSample b d → ℂ) (z : Space d × RootedZeroSignedSample b d) :=
    ψ z.1 * star (H z.2)
  have hB (H : RootedZeroSignedSample b d → ℂ) (hH : Measurable H) :
      Measurable (A H) :=
    (hψ.comp measurable_fst).mul (continuous_star.measurable.comp (hH.comp measurable_snd))
  have hA (H : RootedZeroSignedSample b d → ℂ) (hH : Measurable H) (hHi : MemLp H 2 ν) :
      MemLp (A H) 2 μ := by
    have hh := (hHi.comp_snd τ).const_mul (M : ℂ)
    refine hh.mono (hB H hH).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    change ‖ψ z.1 * star (H z.2)‖ ≤ ‖(M : ℂ) * H z.2‖
    rw [norm_mul,norm_mul,norm_star,Complex.norm_real,Real.norm_of_nonneg hM]
    exact mul_le_mul_of_nonneg_right (hψb z.1) (norm_nonneg _)
  let W (z : Space d × RootedZeroSignedSample b d) := star (w z)
  have hW : MemLp W 2 μ := (Lp.memLp w).star
  have hnormW (z : Space d × RootedZeroSignedSample b d) : ‖W z‖ = ‖w z‖ := norm_star _
  have hFi' : Integrable (fun z => W z * A F z) μ := hW.integrable_mul (hA F hF hFi)
  have hGi' : Integrable (fun z => W z * A G z) μ := hW.integrable_mul (hA G hG hGi)
  change ‖(∫ z, W z * A F z ∂μ) - ∫ z, W z * A G z ∂μ‖ ≤ _
  rw [← integral_sub hFi' hGi']
  have he (z : Space d × RootedZeroSignedSample b d) :
      W z * A F z - W z * A G z = W z * A (F-G) z := by
    simp only [A,Pi.sub_apply,star_sub,mul_sub]
  simp_rw [he]
  let H := F-G
  have hH : Measurable H := hF.sub hG
  have hHi : MemLp H 2 ν := hFi.sub hGi
  have hD := hA H hH hHi
  have hA₂ : (∫ z, ‖A H z‖^2 ∂μ) ≤ M^2 * (τ.real Set.univ * ∫ z, ‖H z‖^2 ∂ν) := by
    have hi := (memLp_two_iff_integrable_sq_norm hHi.aestronglyMeasurable).mp hHi
    have hi' := (memLp_two_iff_integrable_sq_norm (hHi.comp_snd τ).aestronglyMeasurable).mp
      (hHi.comp_snd τ)
    have hh (z : Space d × RootedZeroSignedSample b d) :
        ‖A H z‖^2 ≤ M^2 * ‖H z.2‖^2 := by
      simp only [A,norm_mul,norm_star,mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hψb _) _) (sq_nonneg _)
    refine (integral_mono ((memLp_two_iff_integrable_sq_norm hD.aestronglyMeasurable).mp hD)
      (hi'.const_mul _) hh).trans_eq ?_
    rw [integral_const_mul]
    exact congrArg (fun t : ℝ => M^2 * t)
      (integral_fun_snd (μ := τ) (ν := ν) (fun z => ‖H z‖^2))
  have hh := integral_mul_norm_le_Lp_mul_Lq
    (f := W) (g := A H) Real.HolderConjugate.two_two
    (by norm_num; exact hW) (by norm_num; exact hD)
  simp only [Real.rpow_two,one_div] at hh
  have ht : Real.sqrt (∫ z, ‖A H z‖^2 ∂μ) ≤
      M * Real.sqrt (τ.real Set.univ) * Real.sqrt (∫ z, ‖H z‖^2 ∂ν) := by
    refine (Real.sqrt_le_sqrt hA₂).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hM,Real.sqrt_mul (by positivity),mul_assoc]
  calc
    _ ≤ ∫ z, ‖W z * A H z‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ Real.sqrt (∫ z, ‖W z‖^2 ∂μ) * Real.sqrt (∫ z, ‖A H z‖^2 ∂μ) := by
      simpa only [norm_mul,Real.sqrt_eq_rpow,one_div] using hh
    _ ≤ _ := by
      rw [show (fun z => ‖W z‖^2) = (fun z => ‖w z‖^2) by funext z; rw [hnormW]]
      exact (mul_le_mul_of_nonneg_left ht (Real.sqrt_nonneg _)).trans_eq (by dsimp only [H,Pi.sub_apply,μ]; ring)

variable {B : ℕ} [NeZero B]

/-- Remove L² coefficient approximations in the exact tested
spatial pairing. The same weak slot and common multiplier are used
at every approximation level. -/
theorem fluxObservedSpatialPairing_tendsto_of_L2_approximations
    (L M K h : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (p : ℝ) (rates : ℕ → I) (ε : ℕ → ℝ)
    (hε : ∀ n, 0 < ε n) (hrate : ∀ n, (rates n : ℝ) = (ε n)^2)
    (k : Space d) (a : PhysicalDart d) (Z : ℕ → RootedSignedSample b d → ℂ)
    (hZ : ∀ n, Measurable (Z n)) (hZb : ∀ n z, ‖Z n z‖ ≤ 1)
    (F : ℕ → RootedSignedSample b d → ℂ) (hF : ∀ n, Measurable (F n))
    (hFi : ∀ n, MemLp (F n) 2 (positiveObservedLaw b d p (rates n) rank))
    (F₀ : RootedZeroSignedSample b d → ℂ) (hF₀ : Measurable F₀)
    (hFi₀ : MemLp F₀ 2 (zeroObservedLaw b d p rank))
    (τ : Measure (Space d)) [IsFiniteMeasure τ]
    (ψ : Space d → ℂ) (hψ : Measurable ψ) (Mψ : ℝ) (hM : 0 ≤ Mψ)
    (hψb : ∀ x, ‖ψ x‖ ≤ Mψ) (w : Lp ℂ 2 (τ.prod (zeroObservedLaw b d p rank)))
    (hApprox : ∀ η : ℝ, 0 < η →
      ∃ (G : ℕ → RootedSignedSample b d → ℂ) (G₀ : RootedZeroSignedSample b d → ℂ),
        (∀ n, Measurable (G n)) ∧
        (∀ n, MemLp (G n) 2 (positiveObservedLaw b d p (rates n) rank)) ∧
        Measurable G₀ ∧ MemLp G₀ 2 (zeroObservedLaw b d p rank) ∧
        (∀ᶠ n in atTop, Real.sqrt (∫ z, ‖F n z-G n z‖^2
          ∂positiveObservedLaw b d p (rates n) rank) ≤ η) ∧
        Real.sqrt (∫ z, ‖F₀ z-G₀ z‖^2 ∂zeroObservedLaw b d p rank) ≤ η ∧
        Tendsto (fun n => fluxObservedSpatialPairing (B := B) L M K h rank p (rates n)
          (ε n) k a (Z n) (G n) τ ψ) atTop
          (𝓝 (∫ z, star (w z) * (ψ z.1 * star (G₀ z.2)) ∂τ.prod (zeroObservedLaw b d p rank)))) :
    Tendsto (fun n => fluxObservedSpatialPairing (B := B) L M K h rank p (rates n)
      (ε n) k a (Z n) (F n) τ ψ) atTop
      (𝓝 (∫ z, star (w z) * (ψ z.1 * star (F₀ z.2)) ∂τ.prod (zeroObservedLaw b d p rank))) := by
  let ν := zeroObservedLaw b d p rank
  let _ : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let _ : IsProbabilityMeasure ν := by unfold ν zeroObservedLaw rootedZeroSignedLaw; infer_instance
  let A := τ.real Set.univ * (Mψ * Real.sqrt ((B : ℝ)^d * (4 * (d : ℝ)) + 1))
  let C := Real.sqrt (∫ z, ‖w z‖^2 ∂τ.prod ν) * Mψ * Real.sqrt (τ.real Set.univ)
  have hA : 0 ≤ A := by unfold A; positivity
  have hC : 0 ≤ C := by unfold C; positivity
  let X (G : ℕ → RootedSignedSample b d → ℂ) (n : ℕ) :=
    fluxObservedSpatialPairing (B := B) L M K h rank p (rates n) (ε n) k a (Z n) (G n) τ ψ
  let Y (H : RootedZeroSignedSample b d → ℂ) :=
    ∫ z, star (w z) * (ψ z.1 * star (H z.2)) ∂τ.prod ν
  change Tendsto (X F) atTop (𝓝 (Y F₀))
  rw [Metric.tendsto_nhds]
  intro δ hδ
  let η := δ/(2*(A+C+1))
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨G,G₀,hG,hGi,hG₀,hGi₀,hFG,hFG₀,hlim⟩ := hApprox η hη
  filter_upwards [hFG,(Metric.tendsto_nhds.mp hlim) (δ/2) (by positivity)] with n hn hl
  have hp : dist (X F n) (X G n) ≤ A*η := by
    rw [dist_eq_norm]
    exact (norm_fluxObservedSpatialPairing_sub_le (B := B) L M K h rank hr hb p (rates n) (ε n)
      (hε n) (hrate n) k a (Z n) (hZ n) (hZb n) (F n) (G n) (hF n) (hG n)
      (hFi n) (hGi n) τ ψ hψ Mψ hM hψb).trans (mul_le_mul_of_nonneg_left hn hA)
  have hz : dist (Y G₀) (Y F₀) ≤ C*η := by
    rw [dist_comm,dist_eq_norm]
    exact (norm_fluxWeakCoefficient_sub_le τ ν w ψ hψ Mψ hM hψb F₀ G₀ hF₀ hG₀ hFi₀ hGi₀).trans
      (mul_le_mul_of_nonneg_left hFG₀ hC)
  have hη' : (A+C)*η ≤ δ/2 := by
    unfold η
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (show 0 < 2*(A+C+1) by positivity)).mpr
    nlinarith only [hδ]
  calc
    dist (X F n) (Y F₀) ≤ dist (X F n) (X G n) + dist (X G n) (Y F₀) := dist_triangle _ _ _
    _ ≤ dist (X F n) (X G n) + (dist (X G n) (Y G₀) + dist (Y G₀) (Y F₀)) :=
      add_le_add_right (dist_triangle _ _ _) _
    _ < δ := by linarith only [hp,hz,hl,hη']


end LorentzMirror.Homogenization
