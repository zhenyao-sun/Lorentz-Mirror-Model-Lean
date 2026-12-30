import LorentzMirror.Homogenization.TerminalAnchorIntegrability
import LorentzMirror.Homogenization.SpatialAnchorValue

open MeasureTheory Filter
open scoped Classical Topology BigOperators

namespace LorentzMirror.Homogenization

open Moments Retention
noncomputable section
variable {d b B : ℕ} [NeZero b] [NeZero B]

set_option maxHeartbeats 1000000 in
/-- Read the unsmoothed continuum mass against exactly the physical
anchor expectation used for the weak limit, with the same multiplier
on both the deterministic payoff and the random field. -/
theorem terminalMassContinuum_raw_eq_spatialAnchorExpectation
    (L M K slope : ℝ) (rank : State d → ℕ)
    (μ : Measure (RootedSignedSample b d)) [IsProbabilityMeasure μ]
    (p : ℝ) (v q : Port d) (l u : Space d) (hlu : ∀ i, l i ≤ u i)
    (σ : ℝ) (g : State d → ℂ) (hg : ∀ a, ‖g a‖ ≤ 1)
    (φ f : Space d → ℂ) (hφ : Measurable φ) (hf : Measurable f)
    (hφ₁ : ∀ x, ‖φ x‖ ≤ 1) (hf₁ : ∀ x, ‖f x‖ ≤ 1)
    (Z : RootedSignedSample b d → ℂ) (hZ : Measurable Z) (hZ₁ : ∀ s, ‖Z s‖ ≤ 1) :
    let U (s : RootedSignedSample b d) (x : Site d) :=
      spatialAnchorValue (B := B) L M K slope rank g q x s
    let E := spatialAnchorExpectation (B := B) L M K slope rank μ g q σ Z
    (∫ s, Z s * terminalMassContinuumFieldPairing p v l u φ f
      (fun s => terminalAnchorField (U s) σ) s ∂μ) =
      ((d : ℝ) * terminalEscapeDensity p v) •
        ((∫ s, Z s ∂μ) * (∫ x in terminalMassBox l u, φ x*f x) -
          ∫ x in terminalMassBox l u, φ x*E x) := by
  intro U E
  let ν := volume.restrict (terminalMassBox l u)
  haveI : IsFiniteMeasure ν := ⟨by
    rw [Measure.restrict_apply_univ]
    rw [terminalMassBox_volume l u hlu]
    exact ENNReal.ofReal_lt_top⟩
  let W (z : RootedSignedSample b d × Space d) := terminalAnchorField (U z.1) σ z.2
  have hW : Measurable W := by
    let I : RootedSignedSample b d × Space d → RootedSignedSample b d × Site d :=
      fun z => (z.1,terminalAnchorIndex σ z.2)
    have hi : Measurable I := measurable_fst.prodMk
      ((measurable_terminalAnchorIndex σ).comp measurable_snd)
    have hU : Measurable (fun y : RootedSignedSample b d × Site d => U y.1 y.2) :=
      measurable_from_prod_countable_left fun x =>
        measurable_spatialAnchorValue L M K slope rank g q x
    change Measurable ((fun y : RootedSignedSample b d × Site d => U y.1 y.2) ∘ I)
    exact hU.comp hi
  have hW₁ (z : RootedSignedSample b d × Space d) : ‖W z‖ ≤ 1 :=
    norm_spatialAnchorValue_le _ _ _ _ _ g q _ hg _
  let J (z : RootedSignedSample b d × Space d) := Z z.1 * (φ z.2 * (f z.2-W z))
  have hJ : Integrable J (μ.prod ν) := by
    have hm : Measurable J := (hZ.comp measurable_fst).mul
      ((hφ.comp measurable_snd).mul ((hf.comp measurable_snd).sub hW))
    refine Integrable.of_bound hm.aestronglyMeasurable 2 (ae_of_all _ fun z => ?_)
    dsimp only [J]
    rw [norm_mul,norm_mul]
    refine (mul_le_of_le_one_left (by positivity) (hZ₁ _)).trans ?_
    refine (mul_le_of_le_one_left (norm_nonneg _) (hφ₁ _)).trans ((norm_sub_le _ _).trans ?_)
    linarith [hf₁ z.2,hW₁ z]
  let C := ((d : ℝ) * terminalEscapeDensity p v : ℝ)
  have hl : (∫ s, Z s * terminalMassContinuumFieldPairing p v l u φ f
      (fun s => terminalAnchorField (U s) σ) s ∂μ) = C • ∫ z, J z ∂μ.prod ν := by
    rw [integral_prod J hJ,← integral_smul]
    apply integral_congr_ae
    refine ae_of_all _ fun z => ?_
    change Z z * (C • ∫ x, φ x*(f x-W (z,x)) ∂ν) = C • (∫ x, J (z,x) ∂ν)
    rw [mul_smul_comm,← integral_const_mul]
  rw [hl,integral_prod_symm J hJ]
  apply congrArg (C • ·)
  have hJs (x : Space d) :
      (∫ s, J (s,x) ∂μ) = (∫ s, Z s ∂μ)*(φ x*f x) - φ x * E x := by
    have hZi : Integrable Z μ := Integrable.of_bound hZ.aestronglyMeasurable 1 (ae_of_all _ hZ₁)
    have hw : Integrable (fun s => Z s * W (s,x)) μ := by
      refine Integrable.of_bound
        (hZ.mul ((measurable_spatialAnchorValue L M K slope rank g q (terminalAnchorIndex σ x)))).aestronglyMeasurable
        1 (ae_of_all _ fun s => ?_)
      rw [norm_mul]
      exact mul_le_one₀ (hZ₁ _) (norm_nonneg _) (hW₁ _)
    have hi : Integrable (fun s => Z s * (φ x * f x)) μ := hZi.mul_const _
    have hj : Integrable (fun s => φ x * (Z s * W (s,x))) μ := hw.const_mul _
    have hsplit (s : RootedSignedSample b d) : J (s,x) =
        Z s * (φ x*f x) - φ x * (Z s*W (s,x)) := by unfold J; ring
    simp_rw [hsplit]
    rw [integral_sub hi hj,integral_mul_const,integral_const_mul]
    rfl
  simp_rw [hJs]
  have hi : Integrable (fun x => (∫ s, Z s ∂μ)*(φ x*f x)) ν := by
    refine (Integrable.of_bound (μ := ν) (hφ.mul hf).aestronglyMeasurable 1
      (ae_of_all _ fun x => ?_)).const_mul _
    change ‖φ x*f x‖ ≤ 1
    rw [norm_mul]
    exact mul_le_one₀ (hφ₁ _) (norm_nonneg _) (hf₁ _)
  have hj : Integrable (fun x => φ x * E x) ν := by
    refine Integrable.of_bound
      (hφ.mul (measurable_spatialAnchorExpectation L M K slope rank μ g q σ Z)).aestronglyMeasurable
      1 (ae_of_all _ fun x => ?_)
    rw [norm_mul]
    exact mul_le_one₀ (hφ₁ _) (norm_nonneg _)
      (norm_spatialAnchorExpectation_le L M K slope rank μ g q σ Z hZ₁ hg x)
  rw [integral_sub hi hj,integral_const_mul]

/-- The sesquilinear weak anchor pairing in (29) is the bilinear
terminal-mass pairing for the same real spatial test. -/
theorem terminalMass_realTest_tendsto_of_weak_pairing {ι : Type*}
    (u : Filter ι) (ν : Measure (Space d)) (g : ι → Space d → ℂ)
    (H : Space d → ℂ) (φ : Space d → ℝ)
    (h : Tendsto (fun j => ∫ x, star (g j x) * (φ x : ℂ) ∂ν) u
      (𝓝 (∫ x, star (H x) * (φ x : ℂ) ∂ν))) :
    Tendsto (fun j => ∫ x, (φ x : ℂ) * g j x ∂ν) u
      (𝓝 (∫ x, (φ x : ℂ) * H x ∂ν)) := by
  have he (f : Space d → ℂ) :
      (starRingEnd ℂ) (∫ x, star (f x) * (φ x : ℂ) ∂ν) = ∫ x, (φ x : ℂ) * f x ∂ν := by
    rw [← integral_conj]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by simp [mul_comm]
  have Hlim := (Complex.continuous_conj.tendsto _).comp h
  change Tendsto (fun j => (starRingEnd ℂ) (∫ x, star (g j x) * (φ x : ℂ) ∂ν)) u
    (𝓝 ((starRingEnd ℂ) (∫ x, star (H x) * (φ x : ℂ) ∂ν))) at Hlim
  simpa only [he] using Hlim

end
end LorentzMirror.Homogenization
