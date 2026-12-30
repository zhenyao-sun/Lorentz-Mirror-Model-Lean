import LorentzMirror.Homogenization.ObservedDeparturePartition
import LorentzMirror.Homogenization.SignedErgodicity.ObservedCylinders
import Mathlib.MeasureTheory.Measure.SeparableMeasure

open MeasureTheory Set
open scoped Classical ENNReal symmDiff

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b B d : ℕ} [NeZero b] [NeZero B]

/-- Retain the original uncut geometry and the actual departure
flags. Vacant slots carry the false flag. This is a readout of the
original signed sample, with its original law. -/
noncomputable def zeroDepartureView (L M K slope : ℝ) (z : RootedZeroSignedSample b d) :
    RootedZeroSignedSample b d :=
  (z.1,fun a => zeroObservedOutgoing (B := B) L M K slope a z)

theorem measurable_zeroDepartureView (L M K slope : ℝ) :
    Measurable (zeroDepartureView (B := B) (b := b) (d := d) L M K slope) :=
  measurable_fst.prodMk (measurable_pi_iff.mpr fun a =>
    measurable_zeroObservedOutgoing (B := B) L M K slope a)

/-- The actual finite departure tests approximate every measurable
event of the departure graph in original observed-law measure, including
arbitrary measurable information about the frozen geometry. -/
theorem exists_departurePartition_near (L M K slope p : ℝ) (rank : State d → ℕ)
    {E : Set (RootedZeroSignedSample b d)} (hE : MeasurableSet E) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ S : Finset (State d), ∃ D : DeparturePartition b d S Bool,
      zeroObservedLaw b d p rank
        ({z | D.zero (B := B) L M K slope z = true} ∆ (zeroDepartureView (B := B) L M K slope ⁻¹' E)) < δ := by
  let μ := zeroObservedLaw b d p rank
  let view := zeroDepartureView (B := B) (b := b) (d := d) L M K slope
  let ν := μ.map view
  let _ : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let _ : IsProbabilityMeasure (rootedZeroSignedLaw b d p) := by unfold rootedZeroSignedLaw; infer_instance
  let _ : IsFiniteMeasure μ := by unfold μ zeroObservedLaw; infer_instance
  let _ : IsFiniteMeasure ν := by unfold ν; infer_instance
  have hnear :
      ∃ E' ∈ observedSignCylinders (b := b) (d := d), ν (E' ∆ E) < δ := by
    apply exists_measure_symmDiff_lt_of_generateFrom_isSetRing isSetRing_observedSignCylinders _
      generateFrom_observedSignCylinders.symm hE hδ
    refine ⟨{univ},Set.countable_singleton _,Set.singleton_subset_iff.mpr ⟨∅,univ,MeasurableSet.univ,
      preimage_univ.symm⟩,?_⟩
    simp
  obtain ⟨E',⟨S,U,hU,rfl⟩,hNear⟩ := hnear
  let D : DeparturePartition b d S Bool :=
    ⟨Subtype.val,fun z s => if (z,s) ∈ U then true else false,
      by change Measurable (fun x => if x ∈ U then true else false)
         exact measurable_const.ite hU measurable_const⟩
  refine ⟨S,D,?_⟩
  have he : {z | D.zero (B := B) L M K slope z = true} =
      view ⁻¹' ((fun z : RootedZeroSignedSample b d => (z.1,S.restrict z.2)) ⁻¹' U) := by
    ext z
    let v : S → Bool := fun j => zeroObservedOutgoing (B := B) L M K slope j.val z
    change ((if (z.1,v) ∈ U then true else false) = true) ↔ (z.1,v) ∈ U
    by_cases h : (z.1,v) ∈ U <;> simp [h]
  rw [he,← preimage_symmDiff]
  have hView : Measurable view := measurable_zeroDepartureView (B := B) L M K slope
  have hS : Measurable (fun z : RootedZeroSignedSample b d => (z.1,S.restrict z.2)) :=
    measurable_fst.prodMk (S.measurable_restrict.comp measurable_snd)
  rw [← Measure.map_apply hView ((hS hU).symmDiff hE)]
  exact hNear

/-- Indicator tests of the actual departure graph have finite-cylinder
approximations in the original observed-law L² norm. -/
theorem exists_departurePartition_indicator_L2_near
    (L M K slope p : ℝ) (rank : State d → ℕ)
    {E : Set (RootedZeroSignedSample b d)} (hE : MeasurableSet E) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ S : Finset (State d), ∃ D : DeparturePartition b d S Bool,
      eLpNorm ({z | D.zero (B := B) L M K slope z = true}.indicator (fun _ => (1 : ℂ)) -
        (zeroDepartureView (B := B) L M K slope ⁻¹' E).indicator (fun _ => (1 : ℂ)))
        2 (zeroObservedLaw b d p rank) < δ ^ (1/2 : ℝ) := by
  obtain ⟨S,D,hD⟩ := exists_departurePartition_near (B := B)
    L M K slope p rank hE hδ
  refine ⟨S,D,?_⟩
  have hC : MeasurableSet {z | D.zero (B := B) L M K slope z = true} := by
    change MeasurableSet ((D.zero (B := B) L M K slope) ⁻¹' {true})
    exact D.measurable_zero (B := B) L M K slope (measurableSet_singleton true)
  have hV := measurable_zeroDepartureView (B := B) (b := b) (d := d) L M K slope hE
  rw [eLpNorm_indicator_sub_indicator _ hC.nullMeasurableSet hV.nullMeasurableSet,
    eLpNorm_indicator_const (hC.symmDiff hV).nullMeasurableSet (by norm_num) (by norm_num)]
  norm_num
  exact ENNReal.rpow_lt_rpow hD (by norm_num)

/-- Single digit, frozen-site and departure coordinates give a
countable generating family for the common departure view. Each
generator is read by an actual finite cylinder. -/
theorem exists_countableDepartureCylinderGenerators :
    ∃ G : Set (Set (RootedZeroSignedSample b d)), G.Countable ∧
      MeasurableSpace.generateFrom G = (inferInstance : MeasurableSpace (RootedZeroSignedSample b d)) ∧
      G ⊆ observedSignCylinders := by
  let Ω := RootedZeroSignedSample b d
  let m₀ : MeasurableSpace Ω := inferInstance
  let D : Set (Set Ω) := Set.range fun (i : (Fin d × ℕ) × Fin b) => {z | z.1.1 i.1 = i.2}
  let M : Set (Set Ω) := Set.range fun (i : Site d × (Bool × Matching d)) => {z | z.1.2 i.1 = i.2}
  let S : Set (Set Ω) := Set.range fun (i : State d × Bool) => {z | z.2 i.1 = i.2}
  let G := D ∪ M ∪ S
  have hsub : G ⊆ observedSignCylinders := by
    rintro E ((⟨⟨k,v⟩,rfl⟩ | ⟨⟨x,v⟩,rfl⟩) | ⟨⟨a,v⟩,rfl⟩)
    · let read (z : RootedZeroCutSample b d × ((∅ : Finset (State d)) → Bool)) := z.1.1 k
      refine ⟨∅,read ⁻¹' {v},?_,rfl⟩
      have hm : Measurable read := (measurable_pi_apply k).comp (measurable_fst.comp measurable_fst)
      exact hm (measurableSet_singleton v)
    · let read (z : RootedZeroCutSample b d × ((∅ : Finset (State d)) → Bool)) := z.1.2 x
      refine ⟨∅,read ⁻¹' {v},?_,rfl⟩
      have hm : Measurable read := (measurable_pi_apply x).comp (measurable_snd.comp measurable_fst)
      exact hm (measurableSet_singleton v)
    · let T : Finset (State d) := {a}
      let j : T := ⟨a,Finset.mem_singleton_self a⟩
      let read (z : RootedZeroCutSample b d × (T → Bool)) := z.2 j
      refine ⟨T,read ⁻¹' {v},?_,rfl⟩
      have hm : Measurable read := (measurable_pi_apply j).comp measurable_snd
      exact hm (measurableSet_singleton v)
  refine ⟨G,(Set.countable_range _).union (Set.countable_range _) |>.union (Set.countable_range _),?_, hsub⟩
  apply le_antisymm
  · rw [← generateFrom_observedSignCylinders]
    exact MeasurableSpace.generateFrom_mono hsub
  · let m := MeasurableSpace.generateFrom G
    have hD : Measurable[m, inferInstance] (fun z : Ω => z.1.1) := by
      apply measurable_pi_lambda
      intro k
      apply measurable_to_countable'
      intro v
      exact MeasurableSpace.measurableSet_generateFrom (Or.inl (Or.inl ⟨(k,v),rfl⟩))
    have hM : Measurable[m, inferInstance] (fun z : Ω => z.1.2) := by
      apply measurable_pi_lambda
      intro x
      apply measurable_to_countable'
      intro v
      exact MeasurableSpace.measurableSet_generateFrom (Or.inl (Or.inr ⟨(x,v),rfl⟩))
    have hS : Measurable[m, inferInstance] (fun z : Ω => z.2) := by
      apply measurable_pi_lambda
      intro a
      apply measurable_to_countable'
      intro v
      exact MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨(a,v),rfl⟩)
    have hh : Measurable[m,m₀] (fun z : Ω => ((z.1.1,z.1.2),z.2)) :=
      (hD.prodMk hM).prodMk hS
    have he : (fun z : Ω => ((z.1.1,z.1.2),z.2)) = id := by
      funext z
      rcases z with ⟨⟨u,v⟩,w⟩
      rfl
    rw [he] at hh
    change m₀ ≤ m
    simpa only [MeasurableSpace.comap_id] using hh.comap_le

/-- The departure-view law is the pushforward of the original
uncut signed law by its own measurable readout. -/
noncomputable def zeroDepartureViewLaw (L M K slope p : ℝ) (rank : State d → ℕ) :
    Measure (RootedZeroSignedSample b d) :=
  (zeroObservedLaw b d p rank).map (zeroDepartureView (B := B) L M K slope)

theorem zeroDepartureView_preserves (L M K slope p : ℝ) (rank : State d → ℕ) :
    MeasurePreserving (zeroDepartureView (B := B) L M K slope) (zeroObservedLaw b d p rank)
      (zeroDepartureViewLaw (B := B) L M K slope p rank) :=
  ⟨measurable_zeroDepartureView (B := B) L M K slope,rfl⟩

/-- The actual departure observation space has a separable complex
L² space on which to extract a common weak field. -/
theorem separable_zeroDepartureViewL2 (L M K slope p : ℝ) (rank : State d → ℕ) :
    TopologicalSpace.SeparableSpace (Lp ℂ 2 (zeroDepartureViewLaw (B := B) (b := b) L M K slope p rank)) := by
  obtain ⟨G,hG,hgen,_⟩ := exists_countableDepartureCylinderGenerators (b := b) (d := d)
  let _ : MeasurableSpace.CountablyGenerated (RootedZeroSignedSample b d) := ⟨G,hG,hgen.symm⟩
  let _ : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let _ : IsProbabilityMeasure (rootedZeroSignedLaw b d p) := by unfold rootedZeroSignedLaw; infer_instance
  let _ : IsFiniteMeasure (zeroObservedLaw b d p rank) := by unfold zeroObservedLaw; infer_instance
  let _ : IsFiniteMeasure (zeroDepartureViewLaw (B := B) (b := b) L M K slope p rank) := by
    unfold zeroDepartureViewLaw
    infer_instance
  let _ : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let _ : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  infer_instance

/-- A field extracted in the departure readout pulls back to the exact
signed law with the same L² norm. -/
theorem isometry_zeroDepartureViewLpPullback (L M K slope p : ℝ) (rank : State d → ℕ) :
    Isometry (Lp.compMeasurePreserving (E := ℂ) (p := 2)
      (zeroDepartureView (B := B) (b := b) L M K slope)
      (zeroDepartureView_preserves (B := B) L M K slope p rank)) := by
  let _ : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  exact Lp.isometry_compMeasurePreserving _

end LorentzMirror.Homogenization
