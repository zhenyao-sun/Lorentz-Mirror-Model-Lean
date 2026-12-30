import LorentzMirror.Homogenization.RootedCoreCellTranslation
import LorentzMirror.Homogenization.ZeroOrbitCellTranslation
import LorentzMirror.Homogenization.FairSignTransport

open MeasureTheory
open scoped Classical ENNReal

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b d B : ℕ} [NeZero b] [NeZero B]

/-- Replace the independent sign tape by the realized physical
direction at each named incidence. The original geometry remains in
the report, with all dependencies along a trajectory. -/
noncomputable def observeZeroSigns (rank : State d → ℕ) (z : RootedZeroSignedSample b d) :
    RootedZeroSignedSample b d :=
  (z.1,zeroPathForward rank z.2 (fun y => (z.1.2 y).2))

theorem measurable_observeZeroSigns (rank : State d → ℕ) (hr : Function.Injective rank) :
    Measurable (observeZeroSigns (b := b) rank) := by
  refine measurable_fst.prodMk (measurable_pi_iff.mpr fun a => ?_)
  have hω : Measurable (fun z : RootedZeroSignedSample b d => fun y => (z.1.2 y).2) :=
    measurable_pi_iff.mpr fun y => measurable_snd.comp
      ((measurable_pi_apply y).comp (measurable_snd.comp measurable_fst))
  exact (measurable_zeroPathForward rank hr a).comp (hω.prodMk measurable_snd)

/-- Law of the realized physical directions and their original
geometry. The bits here are realized directions, not path seeds. -/
noncomputable def zeroObservedLaw (b d : ℕ) [NeZero b] (p : ℝ) (rank : State d → ℕ) :
    Measure (RootedZeroSignedSample b d) :=
  (rootedZeroSignedLaw b d p).map (observeZeroSigns rank)

theorem observeZeroSigns_preserves (p : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank) :
    MeasurePreserving (observeZeroSigns (b := b) rank) (rootedZeroSignedLaw b d p)
      (zeroObservedLaw b d p rank) :=
  ⟨measurable_observeZeroSigns rank hr,rfl⟩

theorem zeroObservedLaw_rank_eq (p : ℝ) (rank other : State d → ℕ)
    (hr : Function.Injective rank) (ho : Function.Injective other) :
    zeroObservedLaw b d p rank = zeroObservedLaw b d p other := by
  let ν := commonSignLaw d
  let _ : IsProbabilityMeasure ν := by unfold ν commonSignLaw; infer_instance
  let _ : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  let _ : IsProbabilityMeasure (rootedZeroSignedLaw b d p) := by unfold rootedZeroSignedLaw; infer_instance
  let _ : IsProbabilityMeasure (zeroObservedLaw b d p rank) :=
    ⟨by rw [zeroObservedLaw,Measure.map_apply (measurable_observeZeroSigns rank hr)
      MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  let _ : IsProbabilityMeasure (zeroObservedLaw b d p other) :=
    ⟨by rw [zeroObservedLaw,Measure.map_apply (measurable_observeZeroSigns other ho)
      MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  apply Measure.ext_prod
  intro U V hU hV
  rw [zeroObservedLaw,zeroObservedLaw,Measure.map_apply (measurable_observeZeroSigns rank hr) (hU.prod hV),
    Measure.map_apply (measurable_observeZeroSigns other ho) (hU.prod hV)]
  change (((gridDigitLaw b d).prod (markedEnvironmentLaw d p)).prod ν)
    ((observeZeroSigns rank) ⁻¹' (U ×ˢ V)) =
      (((gridDigitLaw b d).prod (markedEnvironmentLaw d p)).prod ν)
        ((observeZeroSigns other) ⁻¹' (U ×ˢ V))
  rw [Measure.prod_apply (measurable_observeZeroSigns rank hr (hU.prod hV)),
    Measure.prod_apply (measurable_observeZeroSigns other ho (hU.prod hV))]
  apply lintegral_congr
  intro z
  by_cases hz : z ∈ U
  · let ω : Environment d := fun y => (z.2 y).2
    have hs (r : State d → ℕ) : Prod.mk z ⁻¹' observeZeroSigns r ⁻¹' (U ×ˢ V) =
        (fun bits a => zeroPathForward r bits ω a) ⁻¹' V := by
      ext bits
      exact and_iff_right hz
    rw [hs rank,hs other]
    have hm (r : State d → ℕ) (hinj : Function.Injective r) :
        Measurable (fun bits a => zeroPathForward r bits ω a) :=
      measurable_pi_iff.mpr fun a =>
        (measurable_zeroPathForward r hinj a).comp (measurable_const.prodMk measurable_id)
    rw [← Measure.map_apply (hm rank hr) hV,← Measure.map_apply (hm other ho) hV]
    exact congrArg (fun m => m V) (zeroPathForward_rank_map rank other hr ho ω)
  · have hs (r : State d → ℕ) : Prod.mk z ⁻¹' observeZeroSigns r ⁻¹' (U ×ˢ V) = ∅ := by
      ext bits
      exact iff_false_intro (fun h => hz h.1)
    rw [hs rank,hs other]

/-- Re-root the realized zero-cut sample at a physical cell offset. -/
def shiftZeroObserved (q : Site d) (z : RootedZeroSignedSample b d) : RootedZeroSignedSample b d :=
  (translateZeroGeometry (B := B) q z.1,z.2 ∘ shiftState (cellOffset B q))

@[simp] theorem shiftZeroObserved_zero (z : RootedZeroSignedSample b d) :
    shiftZeroObserved (B := B) 0 z = z := by
  have h : shiftState (0 : Site d) = id := by funext a; simp [shiftState]
  simp [shiftZeroObserved,h]

theorem shiftZeroObserved_add (q r : Site d) (z : RootedZeroSignedSample b d) :
    shiftZeroObserved (B := B) q (shiftZeroObserved (B := B) r z) =
      shiftZeroObserved (B := B) (r+q) z := by
  have h : shiftState (cellOffset B r) ∘ shiftState (cellOffset B q) =
      shiftState (cellOffset B (r+q)) := by
    funext a
    simp [shiftState,cellOffset_add,add_assoc]
  simp only [shiftZeroObserved,translateZeroGeometry_add,Function.comp_assoc,h]

private theorem shiftZeroTape_preserves (p : ℝ) (q : Site d) :
    MeasurePreserving (shiftZeroObserved (B := B) (b := b) q)
      (rootedZeroSignedLaw b d p) (rootedZeroSignedLaw b d p) := by
  let _ : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  exact (translateZeroGeometry_preserves p q).prod
    (commonSignLaw_reindex_flip_preserves (shiftStateEquiv (cellOffset B q)) (fun _ => false))

/-- The original geometry and the realized orientation field are
jointly stationary under whole-cell translations. -/
theorem shiftZeroObserved_preserves (p : ℝ) (q : Site d) (rank : State d → ℕ)
    (hr : Function.Injective rank) :
    MeasurePreserving (shiftZeroObserved (B := B) (b := b) q)
      (zeroObservedLaw b d p rank) (zeroObservedLaw b d p rank) := by
  let shift := shiftZeroObserved (B := B) (b := b) q
  let x := cellOffset B q
  let r := rank ∘ shiftState x
  have hr' : Function.Injective r := hr.comp (shiftState_injective x)
  have hS := shiftZeroTape_preserves (B := B) (b := b) p q
  have he : shift ∘ observeZeroSigns rank = observeZeroSigns r ∘ shift := by
    funext z
    apply Prod.ext
    · rfl
    · funext a
      exact (zeroPathForward_translate_rank rank hr z.2 (fun y => (z.1.2 y).2) x a).symm
  refine ⟨hS.measurable,?_⟩
  unfold zeroObservedLaw
  rw [Measure.map_map hS.measurable (measurable_observeZeroSigns rank hr),he,
    ← Measure.map_map (measurable_observeZeroSigns r hr') hS.measurable,hS.map_eq]
  exact zeroObservedLaw_rank_eq p r rank hr' hr

end LorentzMirror.Homogenization
