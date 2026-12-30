import LorentzMirror.Homogenization.RareRoot.GroundedWindowShift
import LorentzMirror.Homogenization.CanonicalFiniteGeometry
import LorentzMirror.Homogenization.RareRoot.RootedChargeNormalizer
import LorentzMirror.Homogenization.RareRoot.AnnealedHarmonicCharge

open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b : ℕ} [NeZero b]

private theorem rootedSignedCut_restrict_preserves
    (sites : Finset (Site d)) (p : ℝ) (rate : I) :
    MeasurePreserving (fun z : RootedSignedSample b d => (internalBonds sites).restrict (sampleCut z.1))
      (rootedSignedLaw b d p rate) (cutLaw sites rate) := by
  let μ := latticeCutLaw d rate
  let _ : IsProbabilityMeasure (environmentLaw d p) := by unfold environmentLaw; infer_instance
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  have hbase : MeasurePreserving (fun z : DoubleSourceSample d => z.1.2)
      (doubleSourceSampleLaw d p rate) μ :=
    (measurePreserving_snd (μ := environmentLaw d p)).comp measurePreserving_fst
  have hres : MeasurePreserving (internalBonds sites).restrict μ (cutLaw sites rate) :=
    ⟨(internalBonds sites).measurable_restrict,Measure.infinitePi_map_restrict _⟩
  exact hres.comp (hbase.comp (rootedDoubleSourceProjection_preserves p rate))

/-- The original signed marked law admits the deterministic grounded
charge bound with the exact expected physical terminal count. The
cut marginal is the actual finite restriction of the ambient flags,
and the retained core and sign choices are allowed to depend on the
whole original signed sample. -/
theorem rootedSignedLaw_finite_grounded_charge
    (sites : Finset (Site d)) (p : ℝ) (rate : I) (B R H : ℕ)
    (roots : Finset (PositiveRootSlot d))
    (C : RootedSignedSample b d → Finset (Site d))
    (s : ∀ z : RootedSignedSample b d,
      (sampleVolume sites ((internalBonds sites).restrict (sampleCut z.1))).PathSigns
        (sampleMatching z.1))
    (extra : RootedSignedSample b d → PositiveRootSlot d → Prop) (f : State d → ℂ)
    (hf : ∀ a, ‖f a‖ ≤ 1) :
    let charge (z : RootedSignedSample b d) :=
      let V := sampleVolume sites ((internalBonds sites).restrict (sampleCut z.1))
      let ω := sampleMatching z.1
      let G := V.directed ω (C z) (V.orientationFromSigns ω (C z) (s z))
      let u := groundedPhysicalHarmonicWalk V ω (C z) (s z) f
      finiteDoubleSourceEndpointCharge V ω (C z) (s z) B R H roots (extra z)
        (fun e => Complex.normSq (u (G.head e) - u (G.tail e)))
    (∫⁻ z, ENNReal.ofReal (charge z) ∂rootedSignedLaw b d p rate) ≤
      ENNReal.ofReal ((3 * H : ℝ) * ((LorentzMirror.Affine.exteriorPortCount sites : ℝ) +
        (rate : ℝ) * ((sites.card * (2*d) - LorentzMirror.Affine.exteriorPortCount sites : ℕ) : ℝ))) := by
  intro charge
  let F (c : CutSample sites) := (3 * H : ℝ) * (Fintype.card (sampleVolume sites c).Terminal : ℝ)
  let W (z : RootedSignedSample b d) := (internalBonds sites).restrict (sampleCut z.1)
  have hpos (c : CutSample sites) : 0 ≤ F c := by unfold F; positivity
  have hF : Measurable (fun c => ENNReal.ofReal (F c)) :=
    ENNReal.measurable_ofReal.comp (measurable_of_countable F)
  have hi : Integrable F (cutLaw sites rate) := (SimpleFunc.ofFinite F).integrable_of_isFiniteMeasure
  calc
    _ ≤ ∫⁻ z, ENNReal.ofReal (F (W z)) ∂rootedSignedLaw b d p rate := by
      apply lintegral_mono
      intro z
      exact ENNReal.ofReal_le_ofReal
        (finiteDoubleSource_grounded_harmonic_charge (sampleVolume sites (W z))
          (sampleMatching z.1) (C z) (s z) B R H roots (extra z) f hf)
    _ = ∫⁻ c, ENNReal.ofReal (F c) ∂cutLaw sites rate :=
      (rootedSignedCut_restrict_preserves sites p rate).lintegral_comp hF
    _ = ENNReal.ofReal (∫ c, F c ∂cutLaw sites rate) :=
      (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hpos)).symm
    _ = _ := by
      unfold F
      rw [integral_const_mul,LorentzMirror.Affine.expected_terminal_count]

/-- The external terminal count is determined by the physical
volume and the cut flags on its internal bonds. -/
theorem fullCutVolume_terminalCount (sites : Finset (Site d)) (cut : PhysicalBond d → Bool) :
    Nat.card (CutVolume.mk sites cut).Terminal =
      Nat.card (sampleVolume sites ((internalBonds sites).restrict cut)).Terminal := by
  let V : CutVolume d := ⟨sites,cut⟩
  let U : CutVolume d := ⟨sites,extendCutFootprint (internalBonds sites) ((internalBonds sites).restrict cut)⟩
  have hK := keptBonds_extendCutFootprint sites (internalBonds sites) subset_rfl cut
  change keptBonds U.sites U.cuts = keptBonds V.sites V.cuts at hK
  have h (a : V.PortAt) : V.IsTerminated a ↔ U.IsTerminated a := by
    rw [V.terminated_iff_not_kept,U.terminated_iff_not_kept]
    change physicalBond (CutVolume.PortAt.state V a) ∉ keptBonds V.sites V.cuts ↔
      physicalBond (CutVolume.PortAt.state V a) ∉ keptBonds U.sites U.cuts
    rw [hK]
  exact Nat.card_congr (Equiv.subtypeEquivRight h)

end LorentzMirror.Homogenization
