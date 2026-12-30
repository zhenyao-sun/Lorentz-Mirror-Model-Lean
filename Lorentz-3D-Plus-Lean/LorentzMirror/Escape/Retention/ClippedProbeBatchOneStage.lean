import LorentzMirror.Escape.Retention.ClippedProbeBatchSurvival
import LorentzMirror.Escape.Retention.ClippedProbeAvailabilityScale

namespace LorentzMirror.Retention.ClippedUnionExterior

open MeasureTheory ProbabilityTheory LorentzMirror.Escape.Coefficient ClippedProbeScale
open scoped Classical ProbabilityTheory BigOperators

variable {I : Type*} [Fintype I] [Nonempty I] {d : ℕ} {width : I → Fin d → ℕ}
variable {lower : I → Site d} {positive : I → Fin d → Bool}
variable (report : ClippedUnionExterior (width := width) lower positive)

/-- Fixed geometry of one finite batch, including the signed
starting plane assigned to each erased box. -/
structure BatchGeometry (dPlane : ℕ) (p κ : ℝ) where
  origin : I → Site d
  face : ∀ {a y : FlightVelocity width}, report.link a = some y →
    ∃ i, unionPhysicalSite (lower := lower) (positive := positive) a.1 i = origin a.1.1 i ∨
      unionPhysicalSite (lower := lower) (positive := positive) a.1 i =
        origin a.1.1 i+3*(box p:ℤ)-1
  injective : Function.Injective (batchPhysical (width := width) (lower := lower) (positive := positive))
  noSelf : ∀ a, report.link a ≠ some a
  reverse : ∀ a b, report.link a = some b → report.link b = some a
  chart : ∀ j i, positive j i = true
  widthLower : ∀ j i, box p/4+1 ≤ width j i
  widthUpper : ∀ j i, width j i ≤ 3*box p
  axis : I → Fin dPlane ⊕ Bool ≃ Fin d
  velocity : I → Port d
  offset : I → Site d
  start : I → Fin (box p) × Fin (box p) → FlightVelocity width
  envelope : ∀ j u, (start j u).1 ∈ earlyEnvelope (lower := lower) (positive := positive) origin (box p) j 0
  site : ∀ j u, unionPhysicalSite (lower := lower) (positive := positive) (start j u).1 =
    probePlaneStart (axis j) (offset j) u
  port : ∀ j u, (start j u).2 = velocity j
  normal : ∀ j, (velocity j).1 = axis j (.inr true)
  arms : report.exteriorLinks.UnionArmedRows
  armCount : ∀ j, κ*(box p:ℝ)^(d-1)/((box p:ℝ)*p) ≤ (arms.rows j).card

theorem batchRecord_fiber_measurable (η : MarkedEnvironment d)
    (starts : Finset (FlightVelocity width)) (M : ℕ) :
    MeasurableSet {ξ | report.batchRecord ξ starts M = report.batchRecord η starts M} := by
  rw [report.batchRecord_fiber]
  exact (report.batchKnown η starts M).measurable_restrict MeasurableSet.of_discrete

/-- The one-probe estimate applied to the actual completed batch
record uses the actual full mark and matching fiber. Only live
records below the combined budget enter this estimate. -/
theorem batchConditionalOneProbe_small_p
    {p κ ε : ℝ} {k : ℕ} (hd : 3 ≤ d) (hκ : 0 < κ)
    (scale : Admissible d k κ ε p) (geom : BatchGeometry report k p κ)
    (η : MarkedEnvironment d) (hblank : ∀ z, (η z).1 = false → (η z).2 = Matching.straight d)
    (starts : Finset (FlightVelocity width)) (hcount : starts.card ≤ trials p (Fintype.card I))
    (hlive : ∀ x ∈ starts, (report.clippedQueryStep (fun z => (η z).2))^[horizon p] (some x) ≠ none)
    (hbudget : 2*(( (report.batchMarks η starts (horizon p)).card*(2*d)+2*starts.card)*
      (box p/4+1)+starts.card*horizon p) ≤ rowCap p*Fintype.card I*(box p/4+1))
    (hpos : markedEnvironmentLaw d p
      {ξ | report.batchRecord ξ starts (horizon p) = report.batchRecord η starts (horizon p)} ≠ 0) :
    availablePlaneAverage (report.batchAvailable η starts (horizon p) (rowCap p)) (fun j u =>
      ((ProbabilityTheory.cond (markedEnvironmentLaw d p)
        {ξ | report.batchRecord ξ starts (horizon p) = report.batchRecord η starts (horizon p)})
        {ξ | (report.clippedQueryStep (fun z => (ξ z).2))^[horizon p] (some (geom.start j u)) ≠ none}).toReal) ≤
      ε*Real.sqrt p := by
  let M := horizon p
  let cell := {ξ | report.batchRecord ξ starts M = report.batchRecord η starts M}
  let known := report.batchKnown η starts M
  let old := report.batchOldSites η starts M
  let available := report.batchAvailable η starts M (rowCap p)
  let physical := batchPhysical (width := width) (lower := lower) (positive := positive)
  let record := known.restrict (fun z => (η z).2)
  let prior := report.batchPrior η starts M
  let rows := report.batchRows η starts M
  let marked := report.batchMarkedIn η starts M
  have hM : 0 < M := by
    have h := scale.blockMass
    have hh := scale.aligned
    unfold alignedHorizon at hh
    omega
  have hlive' (x) (hx : x ∈ starts) :
      (report.clippedQueryStep (fun z => (η z).2))^[M-1] (some x) ≠ none := by
    intro hn
    have hh : M = (M-1)+1 := by omega
    have hc := hlive x hx
    change (report.clippedQueryStep (fun z => (η z).2))^[M] (some x) ≠ none at hc
    rw [hh,Function.iterate_succ_apply',hn] at hc
    exact hc rfl
  have hhalf : Fintype.card I ≤ 2*available.card :=
    report.batchAvailable_card η hblank starts hM (W := box p/4+1) (by omega)
      geom.widthLower hlive' hbudget
  have ha : available.Nonempty := by
    apply Finset.card_pos.mp
    have hc : 0 < Fintype.card I := Fintype.card_pos
    omega
  have hcell : cell = known.restrict (π := fun _ => MarkedSite d) ⁻¹' {known.restrict η} :=
    report.batchRecord_fiber η starts M
  have hcpos : markedEnvironmentLaw d p (known.restrict (π := fun _ => MarkedSite d) ⁻¹'
      {known.restrict η}) ≠ 0 := by rw [← hcell]; exact hpos
  have hpos' : environmentLaw d p (probePriorEvent known record []) ≠ 0 := by
    simp [probePriorEvent,probeHistoryEvent]
    exact matching_record_pos_of_full_marked d p known (known.restrict η) hcpos
  have horiginal := report.availableConditionalOneProbe_small_p hd hκ scale geom.origin
    geom.face geom.injective geom.noSelf geom.reverse geom.widthLower available ha hhalf
    geom.axis geom.velocity geom.offset geom.start (fun j _ => geom.envelope j)
    (fun j _ => geom.site j) (fun j _ => geom.port j) (fun j _ => geom.normal j)
    geom.widthUpper geom.arms geom.armCount known record hpos' prior rows marked
    (fun j hj => (Finset.mem_filter.mp hj).2) (fun _ _ _ hv => Finset.mem_image.mpr ⟨_,hv,rfl⟩)
    old ((report.batchOldSites_card_le η starts M).trans (Nat.mul_le_mul_right M hcount))
    (report.batchOld_of_known geom.injective η starts M)
    (fun j _ a hj hk => report.batchMarkedIn_of_nonstraight geom.injective η hblank starts M a j hj hk)
    (fun j _ a hj ha => by
      obtain ⟨u,hu,he⟩ := report.batchPrior_of_known geom.injective η starts M a j hj ha
      exact ⟨u,hu,congrArg physical he⟩)
  have hproj : Measurable (fun ξ : MarkedEnvironment d => fun z => (ξ z).2) :=
    Measurable.of_eval fun z => measurable_snd.comp (measurable_pi_apply z)
  have hmap : (ProbabilityTheory.cond (markedEnvironmentLaw d p) cell).map
      (fun ξ z => (ξ z).2) = ProbabilityTheory.cond (environmentLaw d p) (probePriorEvent known record []) := by
    rw [hcell]
    simp [probePriorEvent,probeHistoryEvent]
    exact fullMarkedRecord_environment_projection d p known (known.restrict η) hcpos
  have hmass (j : I) (u : Fin (box p) × Fin (box p)) :
      (ProbabilityTheory.cond (markedEnvironmentLaw d p) cell)
        {ξ | (report.clippedQueryStep (fun z => (ξ z).2))^[M] (some (geom.start j u)) ≠ none} =
      (ProbabilityTheory.cond (environmentLaw d p) (probePriorEvent known record []))
        {ω | frozenProbeSurvives report.exteriorLinks physical ω M
          ((geom.start j u).1,(geom.start j u).2.opposite)} := by
    let x := geom.start j u
    let E := {ω | frozenProbeSurvives report.exteriorLinks physical ω M (x.1,x.2.opposite)}
    have he : MeasurableSet E := frozenProbeSurvival_measurable _ _ _ _
    rw [← hmap,Measure.map_apply hproj he]
    apply congrArg (ProbabilityTheory.cond (markedEnvironmentLaw d p) cell)
    ext ξ
    exact (report.frozenProbeSurvives_iff_query geom.chart (fun z => (ξ z).2) x M).symm
  change availablePlaneAverage available (fun j u =>
    ((ProbabilityTheory.cond (markedEnvironmentLaw d p) cell)
      {ξ | (report.clippedQueryStep (fun z => (ξ z).2))^[M] (some (geom.start j u)) ≠ none}).toReal) ≤ _
  simp_rw [hmass]
  exact horiginal

end LorentzMirror.Retention.ClippedUnionExterior
