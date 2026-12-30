import LorentzMirror.Affine.OriginalGapDefect

open Set

namespace LorentzMirror.Affine.Raw

open Moments Retention

variable {d : ℕ} {sites : Finset (Site d)} {R : Type*}

/-- Off the original raw base event, the actual stopped transcript
completes and its whole inspection footprint has no physical cut. -/
theorem faceBaseFailure_complement (root : R → Site d) (cutoff : ℕ)
    (normal : Fin d) (K : ℕ) (hc : 1 < cutoff) (z : FaceExperiment sites × (R × R))
    (hbase : z ∉ faceBaseFailure root normal K cutoff) :
    let V := sampleVolume sites z.1.2
    let η := (faceExperimentPhysical z.1).1
    let s := initial (root z.2.1) (root z.2.2) normal K
    let flags := stoppedTranscript cutoff (root z.2.1) (root z.2.2) normal K hc (fun x => (η x).1)
    CompleteFlags cutoff s flags ∧ Intact V (transcriptFootprint cutoff s flags) ∧
      transcriptErased cutoff s flags ⊆ V.sites := by
  intro V η s flags
  classical
  let F := z.1.1.1
  have hf : (fun x => (η x).1) = fun x => F (.inl x) := rfl
  have hraw : F ∉ geometricBad cutoff (root z.2.1) (root z.2.2) normal K :=
    fun h => hbase (Or.inr (Or.inl h))
  have hwhole : Intact V (inspectionRegion (root z.2.1) (root z.2.2) ((K+1)*cutoff+1)) := by
    by_contra h
    exact hbase (Or.inr (Or.inr h))
  have hintact : Intact V (transcriptFootprint cutoff s flags) := fun x hx =>
    hwhole x (stopped_footprint_subset cutoff (root z.2.1) (root z.2.2) normal K hc _ hx)
  refine ⟨⟨stoppedTranscript_stops cutoff (root z.2.1) (root z.2.2) normal K hc _,?_⟩,
    hintact,fun x hx => (hintact x (Finset.mem_union_right _ hx)).choose⟩
  let n := Nat.find (physical_stops cutoff (root z.2.1) (root z.2.2) normal K hc (fun x => F (.inl x)))
  have hflags : flags = Adaptive.physicalHistory (query cutoff s) (fun x => F (.inl x)) n := by
    simp only [flags,stoppedTranscript,hf,n,s]
  rw [hflags, replay_physical_eq_ideal cutoff s F (fun h => hraw (Or.inr h))]
  exact Bool.eq_false_iff.mpr (fun h => hraw (Or.inl (Or.inl ⟨n,h⟩)))

section

open scoped Classical

variable {B : ℕ} [NeZero B]
variable [Fintype R] [Nonempty R] [MeasurableSpace R] [MeasurableSingletonClass R]

/-- The excluded original-law events suffice to clear every
nonregistered exterior report on the complete physical midpoint
transcript. The comparison uses the full selected route, including
routes whose ports are returned in reverse order. -/
theorem midpoint_no_exterior_of_no_physical_failure
    (corners : MarkedSample sites × CutSample sites → Finset (Site d))
    (inside : ∀ z c, c ∈ corners z → CutVolume.cellSites c B ⊆ (sampleVolume sites z.2).sites)
    (cells : Finset (Site d)) (root : R → Site d) (rt : R × R) (cutoff : ℕ)
    (normal : Fin d) (K : ℕ) (hc : 1 < cutoff)
    (η : Site d → Bool × Matching d) (cuts : CutSample sites)
    (hfield : ∀ x, (η x).1 = false → (η x).2 = Matching.straight d)
    (hcover : ∀ x ∈ inspectionRegion (root rt.1) (root rt.2) ((K+1)*cutoff+1),
      ∃ c ∈ cells, x ∈ CutVolume.cellSites c B) :
    let V := sampleVolume sites cuts
    let z := (sites.restrict η,cuts)
    let s := initial (root rt.1) (root rt.2) normal K
    let flags := stoppedTranscript cutoff (root rt.1) (root rt.2) normal K hc (fun x => (η x).1)
    let erased := transcriptErased cutoff s flags
    let core := V.retainedCore (profileEnvironment sites z.1) (finiteMarkField z.1) (corners z) (inside z)
    Intact V (transcriptFootprint cutoff s flags) →
    (z,rt) ∉ originalCellGapHit corners inside cells root normal K →
    η ∉ midpointSelectedSameRoot V cutoff (root rt.1) (root rt.2) normal K hc
      (faceInspectionRegion root ((K+1)*cutoff+1)) →
    ¬ selectedAdaptiveCross V core root rt.1 rt.2 cutoff normal K hc η →
    ∀ (h : CompleteFlags cutoff s flags) (hfit : erased ⊆ V.sites),
      let E := stagePortEquiv V cutoff s flags (by simp [s,initial]) h hfit
      let reg := stageRegistration E (midpointForestEdge cutoff (root rt.1) (root rt.2) normal K flags h)
      selectedExteriorPorts V (fun x => (η x).2) erased (fun a b => ¬ reg a b) = none := by
  intro V z s flags erased core hintact hgap hsame hcross h hfit E reg
  obtain ⟨hcore,hactive⟩ := midpoint_report_retained_active_of_no_gapHit corners inside cells root rt
    cutoff normal K hc η cuts hfield hcover hgap hintact h hfit
  cases hsel : selectedExteriorPorts V (fun x => (η x).2) erased (fun a b => ¬ reg a b) with
  | none => rfl
  | some xy =>
    obtain ⟨a,b⟩ := xy
    have hr := route_of_selectedExteriorPorts hsel
    have ha := hactive ⟨a,hr.departure_mem_window V (fun x => (η x).2) erased⟩
    rcases selected_midpoint_exterior_cases V core root rt.1 rt.2 cutoff normal K hc η hfield
      hintact hcore h hfit a b ha hsel with hs | hx
    · exact (hsame hs).elim
    · exact (hcross hx).elim

/-- All of the physical registration gates hold on the live experiment
off the actual base, defect and two exterior events. The matching field
is exactly the realization sampled by the original law. -/
theorem faceExperiment_report_gates
    (corners : MarkedSample sites × CutSample sites → Finset (Site d))
    (inside : ∀ z c, c ∈ corners z → CutVolume.cellSites c B ⊆ (sampleVolume sites z.2).sites)
    (cells : Finset (Site d)) (root : R → Site d) (cutoff : ℕ)
    (normal : Fin d) (K : ℕ) (hc : 1 < cutoff) (z : FaceExperiment sites × (R × R))
    (hcover : ∀ x ∈ faceInspectionRegion root ((K+1)*cutoff+1),
      ∃ c ∈ cells, x ∈ CutVolume.cellSites c B) :
    let V := sampleVolume sites z.1.2
    let η := (faceExperimentPhysical z.1).1
    let w := (sites.restrict η,z.1.2)
    let s := initial (root z.2.1) (root z.2.2) normal K
    let flags := stoppedTranscript cutoff (root z.2.1) (root z.2.2) normal K hc (fun x => (η x).1)
    let erased := transcriptErased cutoff s flags
    let core := V.retainedCore (profileEnvironment sites w.1) (finiteMarkField w.1) (corners w) (inside w)
    z ∉ faceBaseFailure root normal K cutoff →
    (w,z.2) ∉ originalCellGapHit corners inside cells root normal K →
    η ∉ midpointSelectedSameRoot V cutoff (root z.2.1) (root z.2.2) normal K hc
      (faceInspectionRegion root ((K+1)*cutoff+1)) →
    ¬ selectedAdaptiveCross V core root z.2.1 z.2.2 cutoff normal K hc η →
    ∃ (h : CompleteFlags cutoff s flags) (hfit : erased ⊆ V.sites),
      let E := stagePortEquiv V cutoff s flags (by simp [s,initial]) h hfit
      let edge := midpointForestEdge cutoff (root z.2.1) (root z.2.2) normal K flags h
      erased ⊆ core ∧ (∀ a : registeredPorts V erased, V.Active (fun x => (η x).2) (.inl a.val)) ∧
      (∀ a b, edge a b → ErasedRoute V (fun x => (η x).2) erased (E a).val (E b).val) ∧
      selectedExteriorPorts V (fun x => (η x).2) erased
        (fun a b => ¬ stageRegistration E edge a b) = none := by
  intro V η w s flags erased core hbase hgap hsame hcross
  have hfield (x : Site d) (hx : (η x).1 = false) : (η x).2 = Matching.straight d := by
    change z.1.1.1 (.inl x) = false at hx
    simp [η,faceExperimentPhysical,realizeMarkedSite,hx]
  have hlocal : ∀ x ∈ inspectionRegion (root z.2.1) (root z.2.2) ((K+1)*cutoff+1),
      ∃ c ∈ cells, x ∈ CutVolume.cellSites c B := by
    intro x hx
    apply hcover x
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Finset.mem_biUnion.mpr ⟨z.2.1,Finset.mem_univ _,hx⟩
    · exact Finset.mem_biUnion.mpr ⟨z.2.2,Finset.mem_univ _,hx⟩
  obtain ⟨h,hintact,hfit⟩ := faceBaseFailure_complement root cutoff normal K hc z hbase
  obtain ⟨hretain,hactive⟩ := midpoint_report_retained_active_of_no_gapHit corners inside cells root z.2
    cutoff normal K hc η z.1.2 hfield hlocal hgap hintact h hfit
  refine ⟨h,hfit,hretain,hactive, ?_, ?_⟩
  · exact midpointForestEdge_route V cutoff (root z.2.1) (root z.2.2) normal K hc flags η hfield
      (stoppedTranscript_report cutoff (root z.2.1) (root z.2.2) normal K hc _) hintact h hfit
  · exact midpoint_no_exterior_of_no_physical_failure corners inside cells root z.2 cutoff normal K hc
      η z.1.2 hfield hlocal hintact hgap hsame hcross h hfit

end

end LorentzMirror.Affine.Raw
