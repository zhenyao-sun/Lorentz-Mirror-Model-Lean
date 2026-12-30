import LorentzMirror.Moments.ReportGroundedTransfer
import LorentzMirror.Moments.ReportHeatCurrent
import LorentzMirror.Moments.PhysicalJumpDisplacement

namespace LorentzMirror.Affine.CutVolume.SameUnsignedExposure
open Moments DirectedNetwork
open scoped Classical BigOperators

variable {d : ℕ} {V : Moments.CutVolume d} {ω η : Environment d} {core : Finset (Site d)}
    (H : SameUnsignedExposure V ω η core) (R : V.Orientation ω core) (O : V.Orientation η core)

private theorem sum_abs_displacement_orientation (R' : V.Orientation ω core) (j : Fin d) (r : ℝ) :
    (∑ e : V.Arrow ω core R, |V.displacement ω core R j e|^r) =
      ∑ e : V.Arrow ω core R', |V.displacement ω core R' j e|^r := by
  classical
  apply Finset.sum_equiv (arrowEquiv V ω core R R') (by simp)
  intro e _
  change |V.displacement ω core R j e|^r =
    |V.displacement ω core R' j (changeArrow V ω core R R' e)|^r
  by_cases h : R'.forward e.val = true
  · simp only [changeArrow, dite_eq_left h, Moments.CutVolume.displacement, gradient,
      Moments.CutVolume.directed]
  · simp only [changeArrow, dite_eq_right h, Moments.CutVolume.displacement, gradient,
      Moments.CutVolume.directed, V.reverseJump_reverseJump]
    rw [← neg_sub, abs_neg]

include H in
/-- The exact jump-coordinate power is fixed by the common unsigned
physical graph, for all real powers and either arrow orientation. -/
theorem sum_abs_displacement_eq (j : Fin d) (r : ℝ) :
    (∑ e : V.Arrow ω core R, |V.displacement ω core R j e|^r) =
      ∑ e : V.Arrow η core O, |V.displacement η core O j e|^r := by
  rw [sum_abs_displacement_orientation R (H.pullOrientation O) j r]
  apply Finset.sum_equiv (H.pullArrowEquiv O) (by simp)
  intro e _
  have hc (x : V.Interior ω core ⊕ V.Terminal) :
      V.coordinate η core j (x.map H.interiorEquiv id) = V.coordinate ω core j x := by
    cases x <;> rfl
  simp only [Moments.CutVolume.displacement, gradient, H.pullArrow_tail, H.pullArrow_head, hc]

end LorentzMirror.Affine.CutVolume.SameUnsignedExposure

namespace LorentzMirror.Moments.CutVolume
open Retention Homogenization Affine.Raw
open scoped Classical BigOperators

noncomputable section
variable {d : ℕ} (V : CutVolume d)
  (selectCore : BoxFlags V → BoxBits V → Finset (Site d))

def fairProfileDisplacementPower (j : Fin d) (r : ℝ) (u : FairProfile V.sites V.cuts) : ℝ :=
  let ω := profileEnvironment V.sites u.1
  let core := selectCore (fun x => (u.1 x).1) (observedActiveBits V u)
  let O := V.orientationFromSigns ω core (V.pathSignsOfHalfSigns ω u.2)
  ∑ e : V.Arrow ω core O, |V.displacement ω core O j e|^r

theorem fairProfileDisplacementPower_eq_of_report (j : Fin d) (r : ℝ)
    {a b : FairProfile V.sites V.cuts}
    (ha : validMarkedProfile V a) (hb : validMarkedProfile V b)
    (h : finiteObservedGrid V selectCore a = finiteObservedGrid V selectCore b) :
    V.fairProfileDisplacementPower selectCore j r a = V.fairProfileDisplacementPower selectCore j r b := by
  obtain ⟨hB,hf,hcore,hknown⟩ := finiteObservedGrid_data_eq V selectCore ha hb h
  let ω := profileEnvironment V.sites a.1
  let η := profileEnvironment V.sites b.1
  let c := selectCore (fun x => (a.1 x).1) (observedActiveBits V a)
  have hh : unsignedReport V c a = unsignedReport V c b := by
    refine Prod.ext hf (Prod.ext ?_ (congrArg BoxOrientation.active hB))
    change V.exposureKnown ω c = V.exposureKnown η c
    exact hknown.trans (congrArg (V.exposureKnown η) hcore.symm)
  let H := unsignedReport_common V c a b hh
  let R := V.orientationFromSigns ω c (V.pathSignsOfHalfSigns ω a.2)
  let F (k : Finset (Site d)) : ℝ :=
    let O := V.orientationFromSigns η k (V.pathSignsOfHalfSigns η b.2)
    ∑ e : V.Arrow η k O, |V.displacement η k O j e|^r
  have he := congrArg F hcore
  change (∑ e : V.Arrow ω c R, |V.displacement ω c R j e|^r) =
    F (selectCore (fun x => (b.1 x).1) (observedActiveBits V b))
  exact (H.sum_abs_displacement_eq R (V.orientationFromSigns η c (V.pathSignsOfHalfSigns η b.2)) j r).trans he

theorem fairProfileDisplacementPower_eq_of_same_matching (j : Fin d) (r : ℝ)
    (w : MarkedProfile V.sites d) (s t : HalfSigns (profileEnvironment V.sites w) V.sites V.cuts) :
    V.fairProfileDisplacementPower selectCore j r ⟨w,s⟩ =
      V.fairProfileDisplacementPower selectCore j r ⟨w,t⟩ := by
  let ω := profileEnvironment V.sites w
  let c := selectCore (fun x => (w x).1) (observedActiveBits V ⟨w,s⟩)
  have hbits : observedActiveBits V ⟨w,s⟩ = observedActiveBits V ⟨w,t⟩ := by
    funext x a
    rfl
  let F (S : HalfSigns ω V.sites V.cuts) (k : Finset (Site d)) : ℝ :=
    let O := V.orientationFromSigns ω k (V.pathSignsOfHalfSigns ω S)
    ∑ e : V.Arrow ω k O, |V.displacement ω k O j e|^r
  change F s c = F t (selectCore (fun x => (w x).1) (observedActiveBits V ⟨w,t⟩))
  rw [← hbits]
  exact Affine.CutVolume.SameUnsignedExposure.sum_abs_displacement_orientation _ _ j r

end
end LorentzMirror.Moments.CutVolume

namespace LorentzMirror.Moments.PositiveMomentReport
open MeasureTheory Retention Homogenization
open scoped Classical BigOperators unitInterval

variable {d : ℕ} (sites : Finset (Site d)) (p : ℝ) (rate : I)
  (selectCore : ∀ c : CutSample sites, BoxFlags (sampleVolume sites c) →
    BoxBits (sampleVolume sites c) → Finset (Site d))

theorem coord_eq_physical (z : PositiveMomentReport sites p selectCore) (j : Fin d) :
    z.coord j = z.volume.coordinate z.environment z.core j := by
  funext x
  cases x with
  | inl v => rfl
  | inr t =>
    change (1 / 2 : ℝ) * ((z.volume.endpointTwice (.inr t) j : ℤ) : ℝ) = _
    simp only [CutVolume.coordinate, ← div_eq_mul_inv]
    ring

/-- The displacement powers on signed report atoms are exactly their
original-law expectation with any of the fixed reference path signs. -/
theorem normalized_displacement_natPower_eq_marked (j : Fin d) (r : ℕ) :
    (∑ z : PositiveMomentReport sites p selectCore, z.normalizedMass rate *
      ∑ e, |z.displacement j e|^r) =
    (∫ u : MarkedSample sites × CutSample sites,
      let V := sampleVolume sites u.2
      let ω := profileEnvironment V.sites u.1
      let s := V.markedProfileReferenceSigns u.1
      let core := selectCore u.2 (fun i => (u.1 i).1) (observedActiveBits V ⟨u.1,s⟩)
      let O := V.orientationFromSigns ω core (V.pathSignsOfHalfSigns ω s)
      ∑ e : V.Arrow ω core O, |V.displacement ω core O j e|^r
      ∂markedFiniteLaw sites p rate) / sites.card := by
  let g (c : CutSample sites) (u : FairProfile (sampleVolume sites c).sites (sampleVolume sites c).cuts) :=
    (sampleVolume sites c).fairProfileDisplacementPower (selectCore c) j (r : ℝ) u
  have hg := annealed_observable_eq_fairProfile sites p rate selectCore g
    (fun c _ _ => (sampleVolume sites c).fairProfileDisplacementPower_eq_of_report (selectCore c) j r)
  have he (z : PositiveMomentReport sites p selectCore) : ∑ e, |z.displacement j e|^r = g z.cut z.sample := by
    simp only [displacement, coord_eq_physical, CutVolume.displacement, g,
      CutVolume.fairProfileDisplacementPower, Real.rpow_natCast]
  simp_rw [he, normalizedMass, div_mul_eq_mul_div, ← Finset.sum_div]
  rw [hg]
  congr 1
  let Q (u : MarkedSample sites × CutSample sites) :=
    g u.2 ⟨u.1,(sampleVolume sites u.2).markedProfileReferenceSigns u.1⟩
  have hQ : Integrable Q (markedFiniteLaw sites p rate) := by
    unfold markedFiniteLaw
    exact (SimpleFunc.ofFinite Q).integrable_of_isFiniteMeasure
  have htransfer : (∫ c, ∫ u, g c u ∂momentReportLaw sites p c ∂cutLaw sites rate) =
      ∫ u, Q u ∂markedFiniteLaw sites p rate := by
    unfold markedFiniteLaw at hQ ⊢
    rw [integral_prod_symm Q hQ]
    refine integral_congr_ae (Filter.Eventually.of_forall fun c => ?_)
    let V := sampleVolume sites c
    let μ := momentReportLaw sites p c
    let fst (u : FairProfile V.sites V.cuts) : MarkedSample sites := u.1
    let f (w : MarkedSample sites) := Q (w,c)
    have hmap : μ.map fst = markedBoxLaw sites p := fairProfileLaw_map_fst V.sites V.cuts p
    change (∫ u, g c u ∂μ) = ∫ w, f w ∂markedBoxLaw sites p
    calc
      _ = ∫ u, f (fst u) ∂μ := by
        apply integral_congr_ae
        filter_upwards with u
        exact V.fairProfileDisplacementPower_eq_of_same_matching (selectCore c) j r u.1 u.2
          (V.markedProfileReferenceSigns u.1)
      _ = ∫ u, f u ∂μ.map fst :=
        (integral_map (measurable_of_countable fst).aemeasurable
          (measurable_of_countable f).aestronglyMeasurable).symm
      _ = _ := congrArg (fun ν => ∫ u, f u ∂ν) hmap
  rw [htransfer]
  simp only [Q,g,CutVolume.fairProfileDisplacementPower,Real.rpow_natCast]
/-- The normalized report displacement moment is bounded by the actual
jump diameter moment of the original marked-and-cut sample. -/
theorem normalized_displacement_natPower_le (j : Fin d) (r : ℕ) :
    (∑ z : PositiveMomentReport sites p selectCore, z.normalizedMass rate *
      ∑ e, |z.displacement j e|^r) ≤
    (∫ u : MarkedSample sites × CutSample sites,
      let V := sampleVolume sites u.2
      let ω := profileEnvironment V.sites u.1
      let s := V.markedProfileReferenceSigns u.1
      let core := selectCore u.2 (fun i => (u.1 i).1) (observedActiveBits V ⟨u.1,s⟩)
      let O := V.orientationFromSigns ω core (V.pathSignsOfHalfSigns ω s)
      (2 : ℝ)^r * ∑ e : V.Arrow ω core O, ((V.jumpSiteDiameter ω core e.val + 1 : ℕ) : ℝ)^r
      ∂markedFiniteLaw sites p rate) / sites.card := by
  rw [normalized_displacement_natPower_eq_marked]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  haveI : IsFiniteMeasure (markedFiniteLaw sites p rate) := by unfold markedFiniteLaw; infer_instance
  apply integral_mono Integrable.of_finite Integrable.of_finite
  intro u
  let V := sampleVolume sites u.2
  let ω := profileEnvironment V.sites u.1
  let s := V.markedProfileReferenceSigns u.1
  let core := selectCore u.2 (fun i => (u.1 i).1) (observedActiveBits V ⟨u.1,s⟩)
  let O := V.orientationFromSigns ω core (V.pathSignsOfHalfSigns ω s)
  simpa only [Real.rpow_natCast] using V.sum_displacement_pow_le_jumpMoment ω core O j r

end LorentzMirror.Moments.PositiveMomentReport
