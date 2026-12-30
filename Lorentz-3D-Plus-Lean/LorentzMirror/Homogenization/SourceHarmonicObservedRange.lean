import LorentzMirror.Homogenization.SourceHarmonicFluxSpace

open Filter MeasureTheory
open LorentzMirror.Retention LorentzMirror.Moments
open scoped Classical ENNReal

namespace LorentzMirror.Homogenization

variable {d B b : ℕ} [NeZero B] [NeZero b]

/-- Remove additive gauges by recording the actual slope and physical
flux of each stationary harmonic potential. -/
noncomputable def sourceHarmonicObservedRange (L M K h p : ℝ) (rank : State d → ℕ)
    (A : WalkCellPort d B → Fin d → RootedZeroSignedSample b d → ℝ)
    (hA : ∀ a i, MemLp (A a i) 2 (zeroObservedLaw b d p rank)) :
    Submodule ℝ (PhysicalSlope d × PhysicalSlope d) :=
  ((sourceHarmonicSlope L M K h p rank).prod (sourceHarmonicFlux L M K h p rank A hA)).range

/-- On the realized range the slope projection is injective. -/
theorem sourceHarmonicObservedRange_slope_injective (L M K h p : ℝ) (rank : State d → ℕ)
    (A : WalkCellPort d B → Fin d → RootedZeroSignedSample b d → ℝ)
    (hA : ∀ a i, MemLp (A a i) 2 (zeroObservedLaw b d p rank))
    (hzero : ∀ P, sourceHarmonicSlope L M K h p rank P = 0 →
      sourceHarmonicFlux L M K h p rank A hA P = 0) :
    Function.Injective (fun F : sourceHarmonicObservedRange L M K h p rank A hA => F.val.1) := by
  intro F G hfg
  change F.val.1 = G.val.1 at hfg
  apply Subtype.ext
  apply Prod.ext hfg
  obtain ⟨U,hU⟩ := F.property
  obtain ⟨V,hV⟩ := G.property
  let slope := sourceHarmonicSlope (B := B) (b := b) L M K h p rank
  let flux := sourceHarmonicFlux L M K h p rank A hA
  have hu : slope U = F.val.1 := congrArg Prod.fst hU
  have hv : slope V = G.val.1 := congrArg Prod.fst hV
  have hz : slope (U-V) = 0 := by rw [map_sub,hu,hv,hfg,sub_self]
  have he := hzero (U-V) hz
  change flux (U-V) = 0 at he
  rw [map_sub] at he
  exact (congrArg Prod.snd hU).symm.trans ((sub_eq_zero.mp he).trans (congrArg Prod.snd hV))

/-- The constitutive linear map on slopes may be chosen once, before
specifying a wave vector or tested spatial extraction. -/
theorem exists_sourceHarmonicConstitutiveMap (L M K h p : ℝ) (rank : State d → ℕ)
    (A : WalkCellPort d B → Fin d → RootedZeroSignedSample b d → ℝ)
    (hA : ∀ a i, MemLp (A a i) 2 (zeroObservedLaw b d p rank))
    (hzero : ∀ P, sourceHarmonicSlope L M K h p rank P = 0 →
      sourceHarmonicFlux L M K h p rank A hA P = 0) :
    ∃ Q : PhysicalSlope d →ₗ[ℝ] PhysicalSlope d,
      ∀ P, Q (sourceHarmonicSlope L M K h p rank P) = sourceHarmonicFlux L M K h p rank A hA P := by
  let H := sourceHarmonicObservedRange L M K h p rank A hA
  let S := (LinearMap.fst ℝ (PhysicalSlope d) (PhysicalSlope d)).comp H.subtype
  let F := (LinearMap.snd ℝ (PhysicalSlope d) (PhysicalSlope d)).comp H.subtype
  have hS : Function.Injective S := sourceHarmonicObservedRange_slope_injective L M K h p rank A hA hzero
  obtain ⟨j,hj⟩ := S.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hS)
  refine ⟨F.comp j,fun P => ?_⟩
  let R : H := ⟨_,⟨P,rfl⟩⟩
  have hR : j (S R) = R := LinearMap.congr_fun hj R
  change F (j (S R)) = F R
  rw [hR]

/-- The source law's original uncut jump second moment controls the
actual affine coefficient paired with each harmonic departure. -/
theorem sourceZeroAffineCoefficient_memLp (L M K h p : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (a : State d) (i : Fin d)
    (H₀ : Lp ℝ 2 (zeroObservedLaw b d p rank))
    (hD : (∫⁻ z, ENNReal.ofReal (|zeroGeometryDisplacement (B := B) L M K h a i z|^2)
      ∂(gridDigitLaw b d).prod (markedEnvironmentLaw d p)) < ∞) :
    MemLp (zeroObservedAffineCoreCoefficient (B := B) L M K h a i H₀) 2 (zeroObservedLaw b d p rank) := by
  let ν := zeroObservedLaw b d p rank
  let D (z : RootedZeroSignedSample b d) := zeroCoreDepartureDisplacement (B := B) L M K h a i z.1
    (zeroObservedOutgoing (B := B) L M K h a z)
  have hm : Measurable D := (measurable_zeroCoreDepartureDisplacement (B := B) L M K h a i).comp
    (measurable_fst.prodMk (measurable_zeroObservedOutgoing (B := B) (b := b) L M K h a))
  have hi : (∫⁻ z, ENNReal.ofReal ((D z)^2) ∂ν) ≤
      ∫⁻ z, ENNReal.ofReal (|zeroGeometryDisplacement (B := B) L M K h a i z.1|^2) ∂ν := by
    apply lintegral_mono
    intro z
    by_cases ho : zeroOutgoing (B := B) L M K h a z
    · have hEq : D z = zeroGeometryDisplacement (B := B) L M K h a i z.1 := by
        simp only [D,zeroCoreDepartureDisplacement,zeroObservedOutgoing,decide_eq_true ho,ite_true,
          zeroGeometryDisplacement,ho.1,observedZeroEndpoint]
      simp [hEq,sq_abs]
    · simp [D,zeroCoreDepartureDisplacement,zeroObservedOutgoing,ho]
  have hg : Measurable (fun z : RootedZeroCutSample b d =>
      ENNReal.ofReal (|zeroGeometryDisplacement (B := B) L M K h a i z|^2)) := by
    simpa only [Real.norm_eq_abs] using
      ((measurable_zeroGeometryDisplacement (B := B) L M K h a i).norm.pow_const 2).ennreal_ofReal
  have he := (zeroObservedLaw_geometry_preserves (b := b) p rank hr).lintegral_comp hg
  rw [he] at hi
  have hm₂ : MemLp D 2 ν := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
    ⟨(hm.pow_const 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z => sq_nonneg (D z))).mpr (hi.trans_lt hD)⟩
  exact hm₂.add (Lp.memLp H₀)

end LorentzMirror.Homogenization
