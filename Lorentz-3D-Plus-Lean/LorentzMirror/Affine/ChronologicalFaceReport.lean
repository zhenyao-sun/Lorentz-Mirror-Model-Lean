import LorentzMirror.Affine.ActualMidpointForest
import LorentzMirror.Affine.FiniteMidpointFrameSound
import LorentzMirror.Affine.OriginalFaceSuccess

open scoped Classical

namespace LorentzMirror.Affine.Raw

open Moments Retention

variable {d : ℕ}

/-- The actual chronological report uses the physical stopped prefix and
the same shared matching field as the untrimmed numbered tape. -/
theorem midpointReportOfDraw_actual (V : CutVolume d) (cutoff n : ℕ)
    (lo₁ lo₂ : Site d) (normal : Fin d) (K : ℕ) (hc : 1 < cutoff)
    (hn : cutoff * (4 * searchBudget d K) ≤ n)
    (F : Site d ⊕ ℕ → Bool)
    (draw : MatchingDraw d (Site d) (Fin (initial lo₁ lo₂ normal K).idealSize))
    (hraw : F ∉ geometricBad cutoff lo₁ lo₂ normal K) :
    let s := initial lo₁ lo₂ normal K
    let field := fun x => F (.inl x)
    let flags := stoppedTranscript cutoff lo₁ lo₂ normal K hc field
    let ω := fun x => (realizeMarkedSite (field x, draw.1 x)).2
    let m := shareSeeds ({f : List Bool | CompleteFlags cutoff s f}) (forestSite cutoff s) flags draw
    midpointReportOfDraw V cutoff n lo₁ lo₂ normal K (F,draw) =
      (flags,(fun a : V.sites => ω a.val),m) := by
  intro s field flags ω m
  let tape := Adaptive.history (query cutoff s) F n
  have hflags : stopFlags cutoff s tape = flags :=
    stopFlags_history_eq_stopped cutoff lo₁ lo₂ normal K n hc F hn
      (fun h => hraw (Or.inr h))
  have hReplay : replay cutoff s tape = replay cutoff s flags :=
    (replay_stopFlags cutoff s tape).symm.trans (congrArg (replay cutoff s) hflags)
  have hgood : CompleteFlags cutoff s tape := by
    refine ⟨?_,?_⟩
    · rw [hReplay]
      exact stoppedTranscript_stops cutoff lo₁ lo₂ normal K hc field
    · exact Bool.eq_false_iff.mpr (fun h => hraw (Or.inl (Or.inl ⟨n,h⟩)))
  have hp : CompleteFlags cutoff s flags := by
    simpa only [CompleteFlags,hReplay] using hgood
  have hm : shareSeeds ({f : List Bool | CompleteFlags cutoff s f}) (forestSite cutoff s)
      tape draw = m := by
    unfold m shareSeeds
    funext l
    simp only [Set.mem_setOf_eq,if_pos hgood,if_pos hp,forestSite,hReplay]
  change (stopFlags cutoff s tape, (fun a : V.sites => ω a.val),
    shareSeeds {f | CompleteFlags cutoff s f} (forestSite cutoff s) tape draw) =
      (flags, (fun a : V.sites => ω a.val),m)
  rw [hflags,hm]

/-- The physical prefix uses the actual numbered geometric waits at
every booked discovery, with the first-step convention of the
midpoint forest. -/
theorem midpointStopped_geometric_distance (cutoff n : ℕ)
    (lo₁ lo₂ : Site d) (normal : Fin d) (K : ℕ) (hc : 1 < cutoff)
    (hn : cutoff * (4 * searchBudget d K) ≤ n) (F : Site d ⊕ ℕ → Bool)
    (hgood : F ∉ geometricBad cutoff lo₁ lo₂ normal K) :
    let s := initial lo₁ lo₂ normal K
    let flags := stoppedTranscript cutoff lo₁ lo₂ normal K hc (fun x => F (.inl x))
    ∀ (h : CompleteFlags cutoff s flags) (i : StageScans s),
      (acceptedStageTask cutoff s flags h i).distance =
        waitingPrefix _ (Adaptive.answer (query cutoff s) F) i +
          if (stageRay s i).parent = none then 0 else 1 := by
  intro s flags h i
  let tape := Adaptive.history (query cutoff s) F n
  have hs : stopFlags cutoff s tape = flags :=
    stopFlags_history_eq_stopped cutoff lo₁ lo₂ normal K n hc F hn (fun ha => hgood (Or.inr ha))
  obtain ⟨j,hj,he⟩ := stopFlags_eq_take cutoff s tape
  have hj' : j ≤ n := by simpa [tape,Adaptive.length_history] using hj
  have hflags : flags = Adaptive.history (query cutoff s) F j :=
    hs.symm.trans (he.trans (Adaptive.history_take (query cutoff s) F hj'))
  revert h
  rw [hflags]
  exact fun h => midpointStage_geometric_distance cutoff hc lo₁ lo₂ normal K F j h i

variable {B : ℕ} [NeZero B] {sites : Finset (Site d)} {R : Type*}
variable [Fintype R] [Nonempty R] [MeasurableSpace R] [MeasurableSingletonClass R]

/-- On an accepted original face report, every noninitial
chronological stage scans the actual retained jump with its exact
waiting length. This simultaneously supplies the child-flight inputs
to the decorated score comparison. -/
theorem faceExperiment_chronological_children
    (corners : MarkedSample sites × CutSample sites → Finset (Site d))
    (inside : ∀ w c, c ∈ corners w → CutVolume.cellSites c B ⊆ (sampleVolume sites w.2).sites)
    (cells : Finset (Site d)) (root : R → Site d) (cutoff n : ℕ)
    (normal : Fin d) (K : ℕ) (hc : 1 < cutoff)
    (hn : cutoff * (4 * searchBudget d K) ≤ n) (z : FaceExperiment sites × (R × R))
    (hcover : ∀ x ∈ inspectionRegion (root z.2.1) (root z.2.2) ((K+1)*cutoff+1),
      ∃ c ∈ cells, x ∈ CutVolume.cellSites c B) (axis : Fin d) (p : ℝ) :
    let V := sampleVolume sites z.1.2
    let η := (faceExperimentPhysical z.1).1
    let w := (sites.restrict η,z.1.2)
    let s := initial (root z.2.1) (root z.2.2) normal K
    let flags := stoppedTranscript cutoff (root z.2.1) (root z.2.2) normal K hc (fun x => (η x).1)
    let core := V.retainedCore (profileEnvironment sites w.1) (finiteMarkField w.1) (corners w) (inside w)
    z ∉ faceBaseFailure root normal K cutoff →
    (w,z.2) ∉ originalCellGapHit corners inside cells root normal K →
    ∀ (S : V.PathSigns (fun x => (η x).2)) (h : CompleteFlags cutoff s flags) (i : StageScans s),
      (stageRay s i).depth < K →
      (acceptedStageTask cutoff s flags h i).distance =
        waitingPrefix _ (Adaptive.answer (query cutoff s) z.1.1.1) i + 1 ∧
      PhysicalTranscriptChild V η core S axis p (acceptedStageTask cutoff s flags h i) := by
  intro V η w s flags core hbase hgap S h i hi
  have hraw : z.1.1.1 ∉ geometricBad cutoff (root z.2.1) (root z.2.2) normal K :=
    fun h => hbase (Or.inr (Or.inl h))
  obtain ⟨_,hintact,hfit⟩ := faceBaseFailure_complement root cutoff normal K hc z hbase
  have hfield (x : Site d) (hx : (η x).1 = false) : (η x).2 = Matching.straight d := by
    change z.1.1.1 (.inl x) = false at hx
    simp [η,faceExperimentPhysical,realizeMarkedSite,hx]
  obtain ⟨hretain,hactive⟩ := midpoint_report_retained_active_of_no_gapHit corners inside cells root z.2
    cutoff normal K hc η z.1.2 hfield hcover hgap hintact h hfit
  have hcore (x : Site d) (hx : x ∈ core) : (η x).1 = true := by
    have hh : x ∈ V.sites ∧ finiteMarkField w.1 x = true := by
      classical
      simp only [core, CutVolume.retainedCore, Finset.mem_filter] at hx
      exact ⟨hx.1,hx.2.1⟩
    have hs : x ∈ sites := hh.1
    simpa [finiteMarkField,w,hs,Finset.restrict] using hh.2
  constructor
  · have hdep := initial_plan_atDepth K s (fun t ht => (initial_task_data _ _ _ _ ht).1)
      _ (List.get_mem _ i)
    have hparent : (stageRay s i).parent ≠ none := fun ha => hi.ne (hdep.2.mp ha)
    have hh : (acceptedStageTask cutoff s flags h i).distance =
        waitingPrefix _ (Adaptive.answer (query cutoff s) z.1.1.1) i +
          if (stageRay s i).parent = none then 0 else 1 :=
      midpointStopped_geometric_distance cutoff n (root z.2.1) (root z.2.2) normal K hc hn z.1.1.1 hraw h i
    rwa [if_neg hparent] at hh
  · have hd := congrArg ForestRay.depth (acceptedStageTask_aligned cutoff s flags h i)
    exact accepted_child_physical_arrow V cutoff (root z.2.1) (root z.2.2) normal K hc η flags _
      (acceptedStageTask_accepted cutoff s flags h i) (hd.trans_lt hi) hfield
      (stoppedTranscript_report cutoff (root z.2.1) (root z.2.2) normal K hc _) hintact
      core hcore hretain (fun a ha => hactive ⟨a,ha⟩) S axis p

/-- Off the four physical failures, the chronological padded reporter
selects the original registered frame. Its site labels and scatter
table are those used by the physical score transfer. -/
theorem faceExperiment_chronological_frame
    (corners : MarkedSample sites × CutSample sites → Finset (Site d))
    (inside : ∀ w c, c ∈ corners w → CutVolume.cellSites c B ⊆ (sampleVolume sites w.2).sites)
    (cells : Finset (Site d)) (root : R → Site d) (cutoff n : ℕ)
    (normal : Fin d) (K : ℕ) (hc : 1 < cutoff)
    (hn : cutoff * (4 * searchBudget d K) ≤ n) (z : FaceExperiment sites × (R × R))
    (fresh : Fin (initial (root z.2.1) (root z.2.2) normal K).idealSize → Matching d)
    (hcover : ∀ x ∈ faceInspectionRegion root ((K+1)*cutoff+1),
      ∃ c ∈ cells, x ∈ CutVolume.cellSites c B) :
    let V := sampleVolume sites z.1.2
    let η := (faceExperimentPhysical z.1).1
    let w := (sites.restrict η,z.1.2)
    let s := initial (root z.2.1) (root z.2.2) normal K
    let flags := stoppedTranscript cutoff (root z.2.1) (root z.2.2) normal K hc (fun x => (η x).1)
    let erased := transcriptErased cutoff s flags
    let core := V.retainedCore (profileEnvironment sites w.1) (finiteMarkField w.1) (corners w) (inside w)
    let draw := (z.1.1.1,z.1.1.2,fresh)
    let Q := midpointReportOfDraw V cutoff n (root z.2.1) (root z.2.2) normal K draw
    z ∉ faceBaseFailure root normal K cutoff →
    (w,z.2) ∉ originalCellGapHit corners inside cells root normal K →
    η ∉ midpointSelectedSameRoot V cutoff (root z.2.1) (root z.2.2) normal K hc
      (faceInspectionRegion root ((K+1)*cutoff+1)) →
    ¬ selectedAdaptiveCross V core root z.2.1 z.2.2 cutoff normal K hc η →
    ∃ (h : CompleteFlags cutoff s flags) (hfit : erased ⊆ V.sites),
      let E := stagePortEquiv V cutoff s flags (by simp [s,initial]) h hfit
      ∃ f : OrderedStageFrame V s,
        midpointFrameFromReport V cutoff (root z.2.1) (root z.2.2) normal K Q = some f ∧
        f.val.edge = midpointForestEdge cutoff (root z.2.1) (root z.2.2) normal K flags h ∧
        (∀ a, (f.val.labels a).val = (E a).val) ∧
        V.scatter f.val.environment = V.scatter (fun x => (η x).2) ∧
        f.val.matching = Q.2.2 := by
  intro V η w s flags erased core draw Q hbase hgap hsame hcross
  obtain ⟨h,hfit,_,hactive,hcert,hreport⟩ := faceExperiment_report_gates corners inside cells root cutoff
    normal K hc z hcover hbase hgap hsame hcross
  have hraw : z.1.1.1 ∉ geometricBad cutoff (root z.2.1) (root z.2.2) normal K :=
    fun h => hbase (Or.inr (Or.inl h))
  let ω := fun x => (η x).2
  let m := shareSeeds ({f : List Bool | CompleteFlags cutoff s f}) (forestSite cutoff s)
    flags (z.1.1.2,fresh)
  have hQ : Q = (flags,(fun a : V.sites => ω a.val),m) :=
    midpointReportOfDraw_actual V cutoff n (root z.2.1) (root z.2.2) normal K hc hn
      z.1.1.1 (z.1.1.2,fresh) hraw
  refine ⟨h,hfit,?_⟩
  rw [hQ]
  exact midpointFrame_original_success V cutoff (root z.2.1) (root z.2.2) normal K flags h hfit ω m
    (fun a => stagePortEquiv_shared_turn V cutoff s flags (by simp [s,initial]) h hfit
      (fun x => (η x).1) (by simp [s,initial])
      (stoppedTranscript_report cutoff (root z.2.1) (root z.2.2) normal K hc _)
      z.1.1.2 fresh a)
    hcert hreport hactive

end LorentzMirror.Affine.Raw
