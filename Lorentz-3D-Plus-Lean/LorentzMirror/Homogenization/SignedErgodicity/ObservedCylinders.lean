import LorentzMirror.Homogenization.ZeroObservedStationarity
import LorentzMirror.Homogenization.SignedErgodicity.UnsignedCylinders

open Set MeasureTheory
open scoped Classical ENNReal symmDiff

namespace LorentzMirror.Homogenization
open Retention

variable {b d : ℕ} [NeZero b]

/-- Measurable events depending on the original geometry and finitely
many realized direction coordinates. -/
def observedSignCylinders : Set (Set (RootedZeroSignedSample b d)) :=
  {A | ∃ S : Finset (State d), ∃ U : Set (RootedZeroCutSample b d × (S → Bool)),
    MeasurableSet U ∧ A = (fun z : RootedZeroSignedSample b d => (z.1,S.restrict z.2)) ⁻¹' U}

private theorem observedSignRead_measurable (S : Finset (State d)) :
    Measurable (fun z : RootedZeroSignedSample b d => (z.1,S.restrict z.2)) :=
  measurable_fst.prodMk (S.measurable_restrict.comp measurable_snd)

private theorem observedSignRead_restrict {S T : Finset (State d)} (h : S ⊆ T) :
    Measurable (fun z : RootedZeroCutSample b d × (T → Bool) =>
      (z.1,fun s : S => z.2 ⟨s.val,h s.property⟩)) :=
  measurable_fst.prodMk (measurable_pi_iff.mpr fun _ => (measurable_pi_apply _).comp measurable_snd)

theorem isSetRing_observedSignCylinders : IsSetRing (observedSignCylinders (b := b) (d := d)) := by
  refine ⟨⟨∅,∅,MeasurableSet.empty,(preimage_empty).symm⟩,?_,?_⟩
  · rintro _ _ ⟨S,U,hU,rfl⟩ ⟨T,V,hV,rfl⟩
    let r (z : RootedZeroCutSample b d × (↥(S ∪ T) → Bool)) :=
      (z.1,fun s : S => z.2 ⟨s.val,Finset.subset_union_left s.property⟩)
    let t (z : RootedZeroCutSample b d × (↥(S ∪ T) → Bool)) :=
      (z.1,fun a : T => z.2 ⟨a.val,Finset.subset_union_right a.property⟩)
    exact ⟨S ∪ T,r ⁻¹' U ∪ t ⁻¹' V,
      ((observedSignRead_restrict Finset.subset_union_left) hU).union
        ((observedSignRead_restrict Finset.subset_union_right) hV),rfl⟩
  · rintro _ _ ⟨S,U,hU,rfl⟩ ⟨T,V,hV,rfl⟩
    let r (z : RootedZeroCutSample b d × (↥(S ∪ T) → Bool)) :=
      (z.1,fun s : S => z.2 ⟨s.val,Finset.subset_union_left s.property⟩)
    let t (z : RootedZeroCutSample b d × (↥(S ∪ T) → Bool)) :=
      (z.1,fun a : T => z.2 ⟨a.val,Finset.subset_union_right a.property⟩)
    exact ⟨S ∪ T,Set.diff (r ⁻¹' U) (t ⁻¹' V),
      ((observedSignRead_restrict Finset.subset_union_left) hU).diff
        ((observedSignRead_restrict Finset.subset_union_right) hV),rfl⟩

theorem generateFrom_observedSignCylinders :
    MeasurableSpace.generateFrom (observedSignCylinders (b := b) (d := d)) =
      (inferInstance : MeasurableSpace (RootedZeroSignedSample b d)) := by
  apply le_antisymm
  · apply MeasurableSpace.generateFrom_le
    rintro A ⟨S,U,hU,rfl⟩
    exact observedSignRead_measurable S hU
  · let m := MeasurableSpace.generateFrom (observedSignCylinders (b := b) (d := d))
    have hgeom : Measurable[m, inferInstance] (Prod.fst : RootedZeroSignedSample b d → RootedZeroCutSample b d) := by
      intro U hU
      apply MeasurableSpace.measurableSet_generateFrom
      exact ⟨∅,Prod.fst ⁻¹' U,measurable_fst hU,rfl⟩
    have hsign : Measurable[m, inferInstance] (Prod.snd : RootedZeroSignedSample b d → State d → Bool) := by
      apply measurable_pi_lambda
      intro a U hU
      apply MeasurableSpace.measurableSet_generateFrom
      let S := ({a} : Finset (State d))
      let i : S := ⟨a,Finset.mem_singleton_self _⟩
      exact ⟨S,(fun z => z.2 i) ⁻¹' U,((measurable_pi_apply i).comp measurable_snd) hU,rfl⟩
    have hh := (hgeom.prodMk hsign).comap_le
    have heta : (fun a : RootedZeroSignedSample b d => (a.1,a.2)) = id := funext Prod.eta
    rw [heta,MeasurableSpace.comap_id] at hh
    exact hh

theorem exists_observedSignCylinder_near (p : ℝ) (rank : State d → ℕ)
    {A : Set (RootedZeroSignedSample b d)} (hA : MeasurableSet A) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ C ∈ observedSignCylinders, zeroObservedLaw b d p rank (C ∆ A) < ε := by
  let : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  let : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let : IsFiniteMeasure (rootedZeroSignedLaw b d p) := by unfold rootedZeroSignedLaw; infer_instance
  let : IsFiniteMeasure (zeroObservedLaw b d p rank) := by
    unfold zeroObservedLaw
    exact (rootedZeroSignedLaw b d p).isFiniteMeasure_map _
  apply exists_measure_symmDiff_lt_of_generateFrom_isSetRing isSetRing_observedSignCylinders _
    generateFrom_observedSignCylinders.symm hA hε
  refine ⟨{univ},Set.countable_singleton _,Set.singleton_subset_iff.mpr ⟨∅,univ,MeasurableSet.univ,
    preimage_univ.symm⟩,?_⟩
  simp

end LorentzMirror.Homogenization
