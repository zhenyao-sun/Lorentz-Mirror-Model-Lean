import LorentzMirror.Homogenization.CurrentErrorTransport
import LorentzMirror.Moments.ReportCovarianceTransport

open MeasureTheory LorentzMirror.Retention
open scoped Classical BigOperators Matrix unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments DirectedNetwork

/-- Squared error of the clipped physical current polynomial, evaluated
on one original oriented arrow. -/
noncomputable def physicalArrowCurrentError {d : ℕ} (V : CutVolume d) (ω : Environment d)
    (K : Finset (Site d)) (O : V.Orientation ω K)
    (i : Fin d) (N : ℕ) (coeff : ℕ → ℝ) (M : ℝ) (e : V.Arrow ω K O) : ℝ :=
  let G := V.directed ω K O
  let f := G.incidence (V.displacement ω K O i)
  (G.gradient (zeroExtend (G.heatTailPotential f 0)) e -
    clipIncidenceCurrent M (groundedPolynomialCurrent G N coeff f e))^2

end LorentzMirror.Homogenization

namespace LorentzMirror.Affine.CutVolume.SameUnsignedExposure

open LorentzMirror.Moments LorentzMirror.Homogenization DirectedNetwork

variable {d : ℕ} {V : Moments.CutVolume d} {ω η : Environment d} {K : Finset (Site d)}
  (H : SameUnsignedExposure V ω η K) (O : V.Orientation η K)

/-- Signed report equivalences carry each actual arrow's squared error. -/
theorem pullArrow_currentError (i : Fin d) (N : ℕ) (coeff : ℕ → ℝ) (M : ℝ)
    (e : V.Arrow ω K (H.pullOrientation O)) :
    physicalArrowCurrentError V η K O i N coeff M (H.pullArrowEquiv O e) =
      physicalArrowCurrentError V ω K (H.pullOrientation O) i N coeff M e := by
  let R := H.pullOrientation O
  let G := V.directed ω K R
  let G' := V.directed η K O
  let E := H.pullArrowEquiv O
  have ha : V.displacement η K O i = V.displacement ω K R i ∘ E.symm := by
    funext a
    simpa [R,E] using H.pull_displacement_eq O i (E.symm a)
  unfold physicalArrowCurrentError
  simp only
  rw [ha,H.pull_incidence_eq O]
  exact clippedCurrentError_reindex G G' H.interiorEquiv id E (H.pullArrow_tail O)
    (H.pullArrow_head O) (H.groundedMatrix_transport R O) (H.groundedHeat_transport R O)
    (G.incidence (V.displacement ω K R i)) N coeff M e

end LorentzMirror.Affine.CutVolume.SameUnsignedExposure

namespace LorentzMirror.Moments.CutVolume

open LorentzMirror.Homogenization LorentzMirror.Affine.Raw

variable {d : ℕ} (V : CutVolume d) (select : BoxFlags V → BoxBits V → Finset (Site d))

noncomputable def fairProfileCurrentError (i : Fin d) (N : ℕ) (coeff : ℕ → ℝ) (M : ℝ)
    (u : FairProfile V.sites V.cuts) : ℝ :=
  let ω := profileEnvironment V.sites u.1
  let K := select (fun x => (u.1 x).1) (observedActiveBits V u)
  let O := V.orientationFromSigns ω K (V.pathSignsOfHalfSigns ω u.2)
  ∑ e, physicalArrowCurrentError V ω K O i N coeff M e

theorem fairProfileCurrentError_eq_of_report (i : Fin d) (N : ℕ) (coeff : ℕ → ℝ) (M : ℝ)
    {a b : FairProfile V.sites V.cuts} (ha : validMarkedProfile V a) (hb : validMarkedProfile V b)
    (h : finiteObservedGrid V select a = finiteObservedGrid V select b) :
    V.fairProfileCurrentError select i N coeff M a = V.fairProfileCurrentError select i N coeff M b := by
  obtain ⟨hB,hf,hcore,hknown⟩ := finiteObservedGrid_data_eq V select ha hb h
  let ω := profileEnvironment V.sites a.1
  let η := profileEnvironment V.sites b.1
  let K := select (fun x => (a.1 x).1) (observedActiveBits V a)
  have hh : unsignedReport V K a = unsignedReport V K b := by
    refine Prod.ext hf (Prod.ext ?_ (congrArg BoxOrientation.active hB))
    change V.exposureKnown ω K = V.exposureKnown η K
    exact hknown.trans (congrArg (V.exposureKnown η) hcore.symm)
  let H := unsignedReport_common V K a b hh
  let s := V.pathSignsOfHalfSigns ω a.2
  let u := V.pathSignsOfHalfSigns η b.2
  let R := V.orientationFromSigns ω K s
  let O := V.orientationFromSigns η K u
  have he : H.pullOrientation O = R := H.pullOrientation_eq_of_report s u hB
  let A (O' : V.Orientation ω K) := ∑ e, physicalArrowCurrentError V ω K O' i N coeff M e
  let B (Q : Finset (Site d)) :=
    ∑ e, physicalArrowCurrentError V η Q (V.orientationFromSigns η Q u) i N coeff M e
  change A R = B (select (fun x => (b.1 x).1) (observedActiveBits V b))
  rw [← hcore, ← he]
  change (∑ e, physicalArrowCurrentError V ω K (H.pullOrientation O) i N coeff M e) =
    ∑ e, physicalArrowCurrentError V η K O i N coeff M e
  exact Finset.sum_equiv (H.pullArrowEquiv O) (by simp)
    (fun e _ => (H.pullArrow_currentError O i N coeff M e).symm)

end LorentzMirror.Moments.CutVolume

namespace LorentzMirror.Moments.PositiveMomentReport

open LorentzMirror.Homogenization CutVolume

variable {d : ℕ} (sites : Finset (Site d)) (p : ℝ) (rate : I)
    (select : ∀ c : CutSample sites, BoxFlags (sampleVolume sites c) →
      BoxBits (sampleVolume sites c) → Finset (Site d))

/-- The total normalized squared resolvent error integrates exactly
over the original finite signed and cut law. -/
theorem normalized_currentError_eq_fairProfile (i : Fin d) (N : ℕ) (coeff : ℕ → ℝ) (M : ℝ) :
    (∑ z : PositiveMomentReport sites p select, z.normalizedMass rate *
      ∑ e, physicalArrowCurrentError z.volume z.environment z.core z.orientation i N coeff M e) =
      (∫ c : CutSample sites, ∫ u, (sampleVolume sites c).fairProfileCurrentError (select c) i N coeff M u
        ∂momentReportLaw sites p c ∂cutLaw sites rate) / sites.card := by
  let g (c : CutSample sites) := (sampleVolume sites c).fairProfileCurrentError (select c) i N coeff M
  change (∑ z : PositiveMomentReport sites p select, (z.mass rate / sites.card) * g z.cut z.sample) = _
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
  rw [annealed_observable_eq_fairProfile sites p rate select g]
  exact fun c _ _ ha hb he => (sampleVolume sites c).fairProfileCurrentError_eq_of_report
    (select c) i N coeff M ha hb he

/-- The signed report error sum on the same global independent mark,
cut and common-sign fields, after the actual finite restriction. -/
theorem normalized_currentError_eq_commonSample (rank : State d → ℕ) (hr : Function.Injective rank)
    (i : Fin d) (N : ℕ) (coeff : ℕ → ℝ) (M : ℝ) :
    (∑ z : PositiveMomentReport sites p select, z.normalizedMass rate *
      ∑ e, physicalArrowCurrentError z.volume z.environment z.core z.orientation i N coeff M e) =
      (∫ cut, ∫ z : (Site d → Bool × Matching d) × (State d → Bool),
        let c := (internalBonds sites).restrict cut
        let V := sampleVolume sites c
        V.fairProfileCurrentError (select c) i N coeff M (sharedFairProfile V rank hr z)
          ∂((markedEnvironmentLaw d p).prod (commonSignLaw d)) ∂latticeCutLaw d rate) / sites.card := by
  rw [normalized_currentError_eq_fairProfile sites p rate select i N coeff M]
  let H (c : CutSample sites) := ∫ u, (sampleVolume sites c).fairProfileCurrentError (select c) i N coeff M u
    ∂momentReportLaw sites p c
  have he (c : CutSample sites) :
      H c = ∫ z : (Site d → Bool × Matching d) × (State d → Bool),
        (sampleVolume sites c).fairProfileCurrentError (select c) i N coeff M
          (sharedFairProfile (sampleVolume sites c) rank hr z)
        ∂((markedEnvironmentLaw d p).prod (commonSignLaw d)) := by
    unfold H
    rw [← integral_map (measurable_sharedFairProfile (sampleVolume sites c) rank hr).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable,
      sharedFairProfile_map]
    rfl
  have hcut : (latticeCutLaw d rate).map (internalBonds sites).restrict = cutLaw sites rate :=
    Measure.infinitePi_map_restrict _
  congr 1
  change (∫ c, H c ∂cutLaw sites rate) = _
  rw [← hcut,integral_map ((internalBonds sites).measurable_restrict).aemeasurable
    (measurable_of_countable H).aestronglyMeasurable]
  exact integral_congr_ae (Filter.Eventually.of_forall fun cut => he ((internalBonds sites).restrict cut))

open scoped ENNReal

/-- The same nonnegative report expectation written as a Lebesgue
integral over the original global fields and the common signs. -/
theorem normalized_currentError_ofReal_eq_commonLIntegral
    (hvol : 0 < sites.card) (rank : State d → ℕ) (hr : Function.Injective rank)
    (i : Fin d) (N : ℕ) (coeff : ℕ → ℝ) (M : ℝ) :
    ENNReal.ofReal (∑ z : PositiveMomentReport sites p select, z.normalizedMass rate *
      ∑ e, physicalArrowCurrentError z.volume z.environment z.core z.orientation i N coeff M e) =
      (↑sites.card : ℝ≥0∞)⁻¹ *
        (∫⁻ cut, ∫⁻ z : (Site d → Bool × Matching d) × (State d → Bool),
          ENNReal.ofReal (let c := (internalBonds sites).restrict cut
            let V := sampleVolume sites c
            V.fairProfileCurrentError (select c) i N coeff M (sharedFairProfile V rank hr z))
          ∂((markedEnvironmentLaw d p).prod (commonSignLaw d)) ∂latticeCutLaw d rate) := by
  rw [normalized_currentError_eq_commonSample sites p rate select rank hr i N coeff M]
  letI : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let T := (markedEnvironmentLaw d p).prod (commonSignLaw d)
  letI : IsProbabilityMeasure T := by unfold T markedEnvironmentLaw; infer_instance
  let F (c : CutSample sites) (z : (Site d → Bool × Matching d) × (State d → Bool)) :=
    let V := sampleVolume sites c
    V.fairProfileCurrentError (select c) i N coeff M (sharedFairProfile V rank hr z)
  have hf (c : CutSample sites) (z : (Site d → Bool × Matching d) × (State d → Bool)) :
      0 ≤ F c z := by
    unfold F fairProfileCurrentError
    simp only
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hi (c : CutSample sites) : Integrable (F c) T := by
    let V := sampleVolume sites c
    let A := sharedFairProfile V rank hr
    let g := V.fairProfileCurrentError (select c) i N coeff M
    letI : IsFiniteMeasure (T.map A) := T.isFiniteMeasure_map A
    have h : Integrable g (T.map A) := (SimpleFunc.ofFinite g).integrable_of_isFiniteMeasure
    exact (integrable_map_measure (measurable_of_countable g).aestronglyMeasurable
      (measurable_sharedFairProfile V rank hr).aemeasurable).mp h
  let H (c : CutSample sites) := ∫ z, F c z ∂T
  have hH : Integrable (fun cut => H ((internalBonds sites).restrict cut)) (latticeCutLaw d rate) := by
    have hm : (latticeCutLaw d rate).map (internalBonds sites).restrict = cutLaw sites rate :=
      Measure.infinitePi_map_restrict _
    have h : Integrable H ((latticeCutLaw d rate).map (internalBonds sites).restrict) := by
      rw [hm]
      exact (SimpleFunc.ofFinite H).integrable_of_isFiniteMeasure
    exact (integrable_map_measure (measurable_of_countable H).aestronglyMeasurable
      (internalBonds sites).measurable_restrict.aemeasurable).mp h
  change ENNReal.ofReal ((∫ cut, H ((internalBonds sites).restrict cut) ∂latticeCutLaw d rate) / _) = _
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hvol),div_eq_mul_inv,mul_comm,
    ofReal_integral_eq_lintegral_ofReal hH (Filter.Eventually.of_forall fun cut => integral_nonneg (hf _))]
  simp only [ENNReal.ofReal_natCast]
  congr 1
  apply lintegral_congr
  intro cut
  exact ofReal_integral_eq_lintegral_ofReal (hi ((internalBonds sites).restrict cut))
    (Filter.Eventually.of_forall (hf _))

end LorentzMirror.Moments.PositiveMomentReport
