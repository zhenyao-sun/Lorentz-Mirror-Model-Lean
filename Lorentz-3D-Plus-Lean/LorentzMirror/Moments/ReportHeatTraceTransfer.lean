import LorentzMirror.Moments.ReportGroundedTransfer
import LorentzMirror.Moments.ReportHeatCurrent

namespace LorentzMirror.Affine.CutVolume.SameUnsignedExposure
open Moments DirectedNetwork
open scoped Classical BigOperators Matrix

variable {d : ℕ} {V : Moments.CutVolume d} {ω η : Environment d} {core : Finset (Site d)}
    (H : SameUnsignedExposure V ω η core) (R : V.Orientation ω core) (O : V.Orientation η core)

include H in
/-- The trace of the actual grounded heat kernel is an unsigned
physical observable. -/
theorem groundedHeat_trace_eq (t : ℝ) :
    ((V.directed ω core R).groundedHeat t).trace = ((V.directed η core O).groundedHeat t).trace := by
  rw [← H.groundedHeat_transport R O]
  change (∑ x, (V.directed ω core R).groundedHeat t x x) =
    ∑ y, (V.directed ω core R).groundedHeat t (H.interiorEquiv.symm y) (H.interiorEquiv.symm y)
  exact (H.interiorEquiv.symm.sum_comp (fun x => (V.directed ω core R).groundedHeat t x x)).symm

end LorentzMirror.Affine.CutVolume.SameUnsignedExposure

namespace LorentzMirror.Moments.CutVolume
open Retention Homogenization Affine.Raw
open scoped Classical BigOperators Matrix

noncomputable section
variable {d : ℕ} (V : CutVolume d)
  (selectCore : BoxFlags V → BoxBits V → Finset (Site d))

def fairProfileHeatTrace (t : ℝ) (u : FairProfile V.sites V.cuts) : ℝ :=
  let ω := profileEnvironment V.sites u.1
  let core := selectCore (fun x => (u.1 x).1) (observedActiveBits V u)
  let O := V.orientationFromSigns ω core (V.pathSignsOfHalfSigns ω u.2)
  ((V.directed ω core O).groundedHeat t).trace

theorem fairProfileHeatTrace_eq_of_report (t : ℝ) {a b : FairProfile V.sites V.cuts}
    (ha : validMarkedProfile V a) (hb : validMarkedProfile V b)
    (h : finiteObservedGrid V selectCore a = finiteObservedGrid V selectCore b) :
    V.fairProfileHeatTrace selectCore t a = V.fairProfileHeatTrace selectCore t b := by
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
    ((V.directed η k O).groundedHeat t).trace
  change ((V.directed ω c R).groundedHeat t).trace =
    F (selectCore (fun x => (b.1 x).1) (observedActiveBits V b))
  exact (H.groundedHeat_trace_eq R (V.orientationFromSigns η c (V.pathSignsOfHalfSigns η b.2)) t).trans
    (congrArg F hcore)

theorem fairProfileHeatTrace_eq_of_same_matching (t : ℝ) (w : MarkedProfile V.sites d)
    (a b : HalfSigns (profileEnvironment V.sites w) V.sites V.cuts) :
    V.fairProfileHeatTrace selectCore t ⟨w,a⟩ = V.fairProfileHeatTrace selectCore t ⟨w,b⟩ := by
  let ω := profileEnvironment V.sites w
  let c := selectCore (fun x => (w x).1) (observedActiveBits V ⟨w,a⟩)
  have hbits : observedActiveBits V ⟨w,a⟩ = observedActiveBits V ⟨w,b⟩ := by
    funext x v
    rfl
  let F (S : HalfSigns ω V.sites V.cuts) (k : Finset (Site d)) : ℝ :=
    let O := V.orientationFromSigns ω k (V.pathSignsOfHalfSigns ω S)
    ((V.directed ω k O).groundedHeat t).trace
  change F a c = F b (selectCore (fun x => (w x).1) (observedActiveBits V ⟨w,b⟩))
  rw [← hbits]
  let H : Affine.CutVolume.SameUnsignedExposure V ω ω c :=
    ⟨fun _ _ _ => rfl, fun _ => Iff.rfl⟩
  exact H.groundedHeat_trace_eq (V.orientationFromSigns ω c (V.pathSignsOfHalfSigns ω a))
    (V.orientationFromSigns ω c (V.pathSignsOfHalfSigns ω b)) t

end
end LorentzMirror.Moments.CutVolume

namespace LorentzMirror.Moments.PositiveMomentReport
open MeasureTheory Retention Homogenization
open scoped Classical BigOperators Matrix unitInterval

variable {d : ℕ} (sites : Finset (Site d)) (p : ℝ) (rate : I)
  (selectCore : ∀ c : CutSample sites, BoxFlags (sampleVolume sites c) →
    BoxBits (sampleVolume sites c) → Finset (Site d))

/-- The normalized annealed report trace is the original finite fair
sample trace divided by the exact box volume. -/
theorem normalized_trace_eq_fairProfile (t : ℝ) :
    (∑ z : PositiveMomentReport sites p selectCore, z.normalizedMass rate *
      (z.graph.groundedHeat t).trace) =
      (∫ c : CutSample sites, ∫ u, (sampleVolume sites c).fairProfileHeatTrace (selectCore c) t u
        ∂momentReportLaw sites p c ∂cutLaw sites rate) / sites.card := by
  let g (c : CutSample sites) := (sampleVolume sites c).fairProfileHeatTrace (selectCore c) t
  have he (z : PositiveMomentReport sites p selectCore) : (z.graph.groundedHeat t).trace = g z.cut z.sample := rfl
  simp_rw [he, normalizedMass, div_mul_eq_mul_div, ← Finset.sum_div]
  exact congrArg (fun a : ℝ => a / sites.card)
    (annealed_observable_eq_fairProfile sites p rate selectCore g
      (fun c _ _ => (sampleVolume sites c).fairProfileHeatTrace_eq_of_report (selectCore c) t))

/-- The projected heat-trace estimate on the original independent cut
and marked fields transfers to the exact normalized report budget. -/
theorem normalized_trace_eq_markedFiniteLaw (t : ℝ) :
    (∑ z : PositiveMomentReport sites p selectCore, z.normalizedMass rate *
      (z.graph.groundedHeat t).trace) =
      (∫ z : MarkedSample sites × CutSample sites,
        (sampleVolume sites z.2).fairProfileHeatTrace (selectCore z.2) t
          ⟨z.1, (sampleVolume sites z.2).markedProfileReferenceSigns z.1⟩
        ∂markedFiniteLaw sites p rate) / sites.card := by
  rw [normalized_trace_eq_fairProfile]
  congr 1
  let Q (z : MarkedSample sites × CutSample sites) :=
    (sampleVolume sites z.2).fairProfileHeatTrace (selectCore z.2) t
      ⟨z.1, (sampleVolume sites z.2).markedProfileReferenceSigns z.1⟩
  have hQ : Integrable Q (markedFiniteLaw sites p rate) := by
    unfold markedFiniteLaw
    exact (SimpleFunc.ofFinite Q).integrable_of_isFiniteMeasure
  change _ = ∫ u, Q u ∂markedFiniteLaw sites p rate
  unfold markedFiniteLaw at hQ ⊢
  rw [integral_prod_symm Q hQ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun c => ?_)
  let V := sampleVolume sites c
  let μ := momentReportLaw sites p c
  let fst (u : FairProfile V.sites V.cuts) : MarkedSample sites := u.1
  let f (w : MarkedSample sites) := Q (w,c)
  have hmap : μ.map fst = markedBoxLaw sites p := fairProfileLaw_map_fst V.sites V.cuts p
  change (∫ u, V.fairProfileHeatTrace (selectCore c) t u ∂μ) = ∫ w, f w ∂markedBoxLaw sites p
  calc
    _ = ∫ u, f (fst u) ∂μ := by
      apply integral_congr_ae
      filter_upwards with u
      exact V.fairProfileHeatTrace_eq_of_same_matching (selectCore c) t u.1 u.2
        (V.markedProfileReferenceSigns u.1)
    _ = ∫ u, f u ∂μ.map fst :=
      (integral_map (measurable_of_countable fst).aemeasurable
        (measurable_of_countable f).aestronglyMeasurable).symm
    _ = _ := congrArg (fun ν => ∫ u, f u ∂ν) hmap

end LorentzMirror.Moments.PositiveMomentReport
