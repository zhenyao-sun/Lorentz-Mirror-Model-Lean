import LorentzMirror.Affine.ChronologicalFaceReport
import LorentzMirror.Affine.PhysicalFaceDepth
import LorentzMirror.Affine.FaceIdealScore

open scoped Classical unitInterval

namespace LorentzMirror.Affine.Raw

open Moments Retention DirectedNetwork
open _root_.LorentzMirror.Affine.CutVolume

variable {d : ℕ}

/-- Both chronological half-roots are the endpoints of the actual
crossing at the sampled positive bond. The original path sign chooses
which half is the head, with the precise ports retained. -/
theorem midpointStage_actual_crossing
    (V : Moments.CutVolume d) (cutoff : ℕ) (lo₁ lo₂ : Site d)
    (normal : Fin d) (K : ℕ) (hc : 1 < cutoff)
    (η : Site d → Bool × Matching d) (flags : List Bool) (second : Bool)
    (hfield : ∀ x, (η x).1 = false → (η x).2 = Matching.straight d)
    (hreport : PhysicalReport (query cutoff (initial lo₁ lo₂ normal K)) (fun x => (η x).1) flags)
    (hintact : Intact V (transcriptFootprint cutoff (initial lo₁ lo₂ normal K) flags))
    (h : CompleteFlags cutoff (initial lo₁ lo₂ normal K) flags)
    (hfit : transcriptErased cutoff (initial lo₁ lo₂ normal K) flags ⊆ V.sites)
    (core : Finset (Site d)) (hmark : ∀ x ∈ core, (η x).1 = true)
    (hretain : transcriptErased cutoff (initial lo₁ lo₂ normal K) flags ⊆ core)
    (hactive : ∀ x : registeredPorts V (transcriptErased cutoff (initial lo₁ lo₂ normal K) flags),
      V.Active (fun x => (η x).2) (.inl x.val))
    (O : V.Orientation (fun x => (η x).2) core) :
    let s := initial lo₁ lo₂ normal K
    let lo := if second then lo₂ else lo₁
    let ω := fun x => (η x).2
    let E := stagePortEquiv V cutoff s flags (by simp [s,initial]) h hfit
    let hit b := (E (discoveryLabel s (midpointStage cutoff lo₁ lo₂ normal K flags h second b),
      (normal,!b))).val
    ∃ z : Crossing V ω core O, (positiveBond V ω core O z).1.val = lo ∧
      (positiveBond V ω core O z).2 = (normal,true) ∧
      ∃ b : Bool, ∃ l r : ℕ,
        (hit (!b)).1.val = midpointRay lo normal (!b) l ∧
        (hit b).1.val = midpointRay lo normal b r ∧
        z.1.val.val.val.val = .inl (hit (!b)) ∧
        (V.reverseJump ω core z.1.val.val).val.val = .inl (hit b) ∧
        crossingSign V ω core O z = if b then 1 else -1 := by
  intro s lo ω E hit
  have hlo : lo = lo₁ ∨ lo = lo₂ := by cases second <;> simp [lo]
  obtain ⟨l,_,hl,hlf,hlb,_,_,_,_⟩ :=
    successful_midpoint_hit cutoff lo₁ lo₂ normal K hc flags _ hreport h.1 h.2 lo hlo false
  obtain ⟨r,_,hr,hrf,hrb,_,_,_,_⟩ :=
    successful_midpoint_hit cutoff lo₁ lo₂ normal K hc flags _ hreport h.1 h.2 lo hlo true
  have hhalf (b : Bool) :
      MidpointFirst (fun x => (η x).1) lo normal b (hit b).1.val := by
    change MidpointFirst (fun x => (η x).1) lo normal b
      (forestSite cutoff s flags (discoveryLabel s (midpointStage cutoff lo₁ lo₂ normal K flags h second b)))
    rw [acceptedStageTask_site cutoff s flags h]
    exact accepted_midpoint_first cutoff lo₁ lo₂ normal K hc flags _ hreport lo b _
      (acceptedStageTask_accepted cutoff s flags h _) (midpointStage_birth cutoff lo₁ lo₂ normal K flags h second b)
  have hleft : (hit false).1.val = midpointRay lo normal false l :=
    (hhalf false).unique ⟨l,rfl,hmark _ (hretain (transcript_root_mem_erased hl)),hlb⟩
  have hright : (hit true).1.val = midpointRay lo normal true r :=
    (hhalf true).unique ⟨r,rfl,hmark _ (hretain (transcript_root_mem_erased hr)),hrb⟩
  have herased (b : Bool) : (hit b).1.val ∈ transcriptErased cutoff s flags :=
    (E (discoveryLabel s (midpointStage cutoff lo₁ lo₂ normal K flags h second b),(normal,!b))).property
  have hfoot (j : ℕ) (hj : j ≤ l + 1 + r) :
      raySite (midpointRay lo normal false l) (normal,true) j ∈ transcriptFootprint cutoff s flags := by
    rw [midpoint_segment_position]
    split
    · exact hlf _ (by omega)
    · exact hrf _ (by omega)
  have hv (j : ℕ) (hj : j ≤ l+1+r) :
      raySite (midpointRay lo normal false l) (normal,true) j ∈ V.sites := (hintact _ (hfoot j hj)).choose
  have hcut (j : ℕ) (hj : j < l+1+r) :
      ¬V.IsTerminated (⟨raySite (midpointRay lo normal false l) (normal,true) j,hv j hj.le⟩,
        (normal,true)) := (hintact _ (hfoot j hj.le)).choose_spec _
  have hblank (x : Site d) (hx : (η x).1 = false) : x ∉ core ∧ ω x = Matching.straight d :=
    ⟨fun h => Bool.noConfusion (hx.symm.trans (hmark x h)),hfield x hx⟩
  have ha (x : V.PortAt) (hx : x.1.val = midpointRay lo normal false l) (hd : x.2 = (normal,true)) :
      V.Active ω (.inl x) := by
    apply hactive ⟨x, hx.symm ▸ hleft ▸ herased false⟩
  obtain ⟨z,hz,hv',_,xl,xr,hxl,hxr,hlv,hrv,hdir⟩ :=
    midpoint_central_physical_crossing_ports V ω core O lo normal l r hv hcut
      (hleft ▸ hretain (herased false)) (hright ▸ hretain (herased true))
      (fun j hj => hblank _ (hlb j hj)) (fun j hj => hblank _ (hrb j hj)) ha
  have hel : xl = hit false := Prod.ext (Subtype.ext (hxl.trans hleft.symm)) hlv
  have her : xr = hit true := Prod.ext (Subtype.ext (hxr.trans hright.symm)) hrv
  rw [hel,her] at hdir
  refine ⟨z,hz,hv',?_⟩
  rcases hdir with hdir | hdir
  · exact ⟨true,l,r,hleft,hright,hdir⟩
  · exact ⟨false,r,l,hright,hleft,hdir⟩

variable {B : ℕ} [NeZero B] {sites : Finset (Site d)} {R : Type*}
variable [Fintype R] [Nonempty R] [MeasurableSpace R] [MeasurableSingletonClass R]

/-- On the complement of the four physical failure events, the original
sampled face flux score is the score of the actual chronologically
padded decorated forest. The orientation selects one of the two
certified half-roots of the booked face bond. -/
theorem faceExperiment_chronological_score
    (corners : MarkedSample sites × CutSample sites → Finset (Site d))
    (inside : ∀ w c, c ∈ corners w → CutVolume.cellSites c B ⊆ (sampleVolume sites w.2).sites)
    (cells : Finset (Site d)) (root : R → Site d) (cutoff n : ℕ)
    (normal : Fin d) (K : ℕ) (hc : 1 < cutoff)
    (hn : cutoff * (4 * searchBudget d K) ≤ n) (z : FaceExperiment sites × (R × R))
    (hcover : ∀ x ∈ faceInspectionRegion root ((K+1)*cutoff+1),
      ∃ c ∈ cells, x ∈ CutVolume.cellSites c B)
    (axis : Fin d) (p : I) (k : ℕ) (hk : k ≤ K) (hK : 0 < K) (second : Bool) :
    let V := sampleVolume sites z.1.2
    let η := (faceExperimentPhysical z.1).1
    let w := (sites.restrict η,z.1.2)
    let lo₁ := root z.2.1
    let lo₂ := root z.2.2
    let s := initial lo₁ lo₂ normal K
    let flags := stoppedTranscript cutoff lo₁ lo₂ normal K hc (fun x => (η x).1)
    let core := V.retainedCore (profileEnvironment sites w.1) (finiteMarkField w.1) (corners w) (inside w)
    let ω := fun x => (η x).2
    z ∉ faceBaseFailure root normal K cutoff →
    (w,z.2) ∉ originalCellGapHit corners inside cells root normal K →
    η ∉ midpointSelectedSameRoot V cutoff lo₁ lo₂ normal K hc
      (faceInspectionRegion root ((K+1)*cutoff+1)) →
    ¬ selectedAdaptiveCross V core root z.2.1 z.2.2 cutoff normal K hc η →
    ∀ (fresh : Fin s.idealSize → Matching d) (rank : StagePort s ↪ ℕ) (embed : V.Dart ↪ ℕ)
      (source : StageLocalSource s) (unused : StageForestTape s K),
    let S := V.signsOfCoins ω (fun q => source.1 (.inl (embed q.val.val.val)))
    let O := V.orientationFromSigns ω core S
    let G := V.directed ω core O
    let a := increment V ω core S axis (p : ℝ)
    let actual := midpointStageData V cutoff n lo₁ lo₂ normal K rank embed
      ((z.1.1.1,z.1.1.2,fresh),source)
    let forest := paddedStageForest K (midpointStage_address_length_le lo₁ lo₂ normal K)
      (actual.1,fun j => actual.2 (discoveryLabel s j)) unused
    ∃ (h : CompleteFlags cutoff s flags) (q : Crossing V ω core O) (b : Bool) (l r : ℕ),
      l = actual.1 (midpointStage cutoff lo₁ lo₂ normal K flags h second (!b)) ∧
      r = actual.1 (midpointStage cutoff lo₁ lo₂ normal K flags h second b) ∧
      (positiveBond V ω core O q).1.val = (if second then lo₂ else lo₁) ∧
      (positiveBond V ω core O q).2 = (normal,true) ∧
      (bondScore V ω core O (G.fluxWeight a (trial G a k)) (positiveBond V ω core O q) =
        idealDecoratedMidpointScore p axis normal b K k (by omega) l r
          (forest (stageTreeRoot (midpointStage cutoff lo₁ lo₂ normal K flags h second b))).2) ∧
      bondScore V ω core O (G.fluxWeight a (trial G a k)) (positiveBond V ω core O q) =
        idealFaceMidpointScore p axis normal K k (by omega)
          (forest (midpointRootSlot lo₁ lo₂ normal K second false))
          (forest (midpointRootSlot lo₁ lo₂ normal K second true)) := by
  intro V η w lo₁ lo₂ s flags core ω hbase hgap hsame hcross fresh rank embed source unused S O G a actual forest
  obtain ⟨h,hfit,hretain,hactive,hcert,hreport⟩ :=
    faceExperiment_report_gates corners inside cells root cutoff normal K hc z hcover hbase hgap hsame hcross
  obtain ⟨_,hintact,_⟩ := faceBaseFailure_complement root cutoff normal K hc z hbase
  have hraw : z.1.1.1 ∉ geometricBad cutoff lo₁ lo₂ normal K := fun h => hbase (Or.inr (Or.inl h))
  have hfield (x : Site d) (hx : (η x).1 = false) : (η x).2 = Matching.straight d := by
    change z.1.1.1 (.inl x) = false at hx
    simp [η,faceExperimentPhysical,realizeMarkedSite,hx]
  have hmark (x : Site d) (hx : x ∈ core) : (η x).1 = true := by
    classical
    simp only [core,CutVolume.retainedCore,Finset.mem_filter] at hx
    have hs : x ∈ sites := hx.1
    simpa [finiteMarkField,w,hs,Finset.restrict] using hx.2.1
  let E := stagePortEquiv V cutoff s flags (by simp [s,initial]) h hfit
  obtain ⟨q,hq,hq',b,l,r,hl,hr,htail,hhead,hsign⟩ :=
    midpointStage_actual_crossing V cutoff lo₁ lo₂ normal K hc η flags second hfield
      (stoppedTranscript_report cutoff lo₁ lo₂ normal K hc _) hintact h hfit
      core hmark hretain hactive O
  obtain ⟨h',hfit',f,hf,hEdge,hLabels,hScatter,hMatch⟩ :=
    faceExperiment_chronological_frame corners inside cells root cutoff n normal K hc hn z fresh
      hcover hbase hgap hsame hcross
  let Q := midpointReportOfDraw V cutoff n lo₁ lo₂ normal K (z.1.1.1,z.1.1.2,fresh)
  let m := shareSeeds ({f : List Bool | CompleteFlags cutoff s f}) (forestSite cutoff s)
    flags (z.1.1.2,fresh)
  have hQ : Q = (flags,(fun x : V.sites => ω x.val),m) :=
    midpointReportOfDraw_actual V cutoff n lo₁ lo₂ normal K hc hn z.1.1.1
      (z.1.1.2,fresh) hraw
  have hEqMatch : f.val.matching = m := hMatch.trans (congrArg (fun q : MidpointFrameReport V s => q.2.2) hQ)
  have hturn (q : StagePort s) : E (stageTurn f.val.matching q) = registeredTurn V ω
      (transcriptErased cutoff s flags) (E q) := by
    rw [hEqMatch]
    exact stagePortEquiv_shared_turn V cutoff s flags (by simp [s,initial]) h hfit
      (fun x => (η x).1) (by simp [s,initial])
      (stoppedTranscript_report cutoff lo₁ lo₂ normal K hc _) z.1.1.2 fresh q
  let i := midpointStage cutoff lo₁ lo₂ normal K flags h second b
  have hib : i.val < s.pending.length := by
    cases second <;> cases b <;> simp [i,s,midpointStage,midpointSlot,initial]
  have hip : (stageRay s i).parent = none := (initial_plan_none_iff s _ i.isLt).mpr hib
  have hid : (stageRay s i).depth = K :=
    (initial_plan_atDepth K s (fun q hq => (initial_task_data lo₁ lo₂ normal K hq).1)
      _ (List.get_mem _ i)).2.mp hip
  have hdir := midpointStage_direction cutoff lo₁ lo₂ normal K flags h second b
  have hchildren (j : StageScans s) (hj : (stageRay s j).depth < K) :=
    faceExperiment_chronological_children corners inside cells root cutoff n normal K hc hn z
      (fun x hx => hcover x (by
        rcases Finset.mem_union.mp hx with hx | hx
        · exact Finset.mem_biUnion.mpr ⟨z.2.1,Finset.mem_univ _,hx⟩
        · exact Finset.mem_biUnion.mpr ⟨z.2.2,Finset.mem_univ _,hx⟩))
      axis p hbase hgap S h j hj
  let wait := waitingPrefix (forestPlan s.discoveries.length s.idealRoots).length
    (Adaptive.answer (query cutoff s) z.1.1.1)
  have hwaitRoot (upper : Bool) (distance : ℕ)
      (hsite : (E (discoveryLabel s (midpointStage cutoff lo₁ lo₂ normal K flags h second upper),
          (normal,!upper))).val.1.val = midpointRay (if second then lo₂ else lo₁) normal upper distance) :
      distance = wait (midpointStage cutoff lo₁ lo₂ normal K flags h second upper) := by
    let j := midpointStage cutoff lo₁ lo₂ normal K flags h second upper
    have hj : j.val < s.pending.length := by
      cases second <;> cases upper <;> simp [j,s,midpointStage,midpointSlot,initial]
    have hjp : (stageRay s j).parent = none := (initial_plan_none_iff s _ j.isLt).mpr hj
    have hdist : (acceptedStageTask cutoff s flags h j).distance = wait j := by
      have hw : (acceptedStageTask cutoff s flags h j).distance =
          wait j + if (stageRay s j).parent = none then 0 else 1 :=
        midpointStopped_geometric_distance cutoff n lo₁ lo₂ normal K hc hn z.1.1.1 hraw h j
      simpa only [hjp,ite_eq_left,Nat.add_zero] using hw
    have hb := midpointStage_birth cutoff lo₁ lo₂ normal K flags h second upper
    change forestSite cutoff s flags (discoveryLabel s j) = _ at hsite
    rw [acceptedStageTask_site cutoff s flags h] at hsite
    unfold RayTask.site at hsite
    rw [← hb.1,← hb.2.1,hdist] at hsite
    cases upper with
    | false =>
      exact (raySite_injective (if second then lo₂ else lo₁) (normal,false) hsite).symm
    | true =>
      exact (raySite_injective ((if second then lo₂ else lo₁) + Port.displacement (normal,true))
        (normal,true) hsite).symm
  let left := (E (discoveryLabel s (midpointStage cutoff lo₁ lo₂ normal K flags h second (!b)),
    (normal,!(!b)))).val
  have hresult := paddedMidpointScore_original V cutoff lo₁ lo₂ normal K flags h hfit η core
    hretain hactive axis f hEdge hLabels hScatter hturn
    (by rw [hEdge]; exact hcert) (by rw [hEdge]; exact hreport)
    rank embed source p wait unused (fun j hj => (hchildren j hj).1) (fun j hj => (hchildren j hj).2)
    i (K-1) k (by rw [hid]; omega) (by omega) (if second then lo₂ else lo₁) b l r hdir q left
    hl hr htail hhead hsign
  refine ⟨h,q,b,l,r,hwaitRoot (!b) l hl,hwaitRoot b r hr,hq,hq',?_⟩
  have hforest : forest = paddedStageForest K (midpointStage_address_length_le lo₁ lo₂ normal K)
      (wait, fun j : StageScans s =>
        (f.val.matching (discoveryLabel s j),
          fun v => stagePairTapeForFrame rank embed (some f) source (discoveryLabel s j,v))) unused := by
    dsimp only [forest,actual,midpointStageData]
    change paddedStageForest K _ (wait, fun j : StageScans s =>
      (Q.2.2 (discoveryLabel s j),fun v =>
        stagePairTapeForFrame rank embed (midpointFrameFromReport V cutoff lo₁ lo₂ normal K Q)
          source (discoveryLabel s j,v))) unused = _
    rw [hf, hMatch]
  have hbScore :
      bondScore V ω core O (G.fluxWeight a (trial G a k)) (positiveBond V ω core O q) =
        idealDecoratedMidpointScore p axis normal b K k (by omega) l r (forest (stageTreeRoot i)).2 := by
    rw [hforest]
    exact hresult.trans (idealMidpointScore_tapeStageTree_root _ i hip p axis normal b (K-1) k _ _ l r)
  refine ⟨hbScore,hbScore.trans ?_⟩
  let low := midpointStage cutoff lo₁ lo₂ normal K flags h second false
  let a₀ : StagePort s := (discoveryLabel s low,(normal,true))
  let draw := (wait, fun j : StageScans s =>
    (f.val.matching (discoveryLabel s j),
      fun v => stagePairTapeForFrame rank embed (some f) source (discoveryLabel s j,v)))
  have hRoot (upper : Bool) := midpointStage_parent_none cutoff lo₁ lo₂ normal K flags h second upper
  have hSlot (upper : Bool) := midpointStage_treeRoot cutoff lo₁ lo₂ normal K flags h second upper
  have hSeed : IdealDecoratedTree.seed K (forest (midpointRootSlot lo₁ lo₂ normal K second false)).2 = draw.2 low := by
    rw [hforest,← hSlot false]
    have he : stageTreeRoot low = ⟨low.val,(initial_plan_none_iff s _ low.isLt).mp (hRoot false)⟩ := by
      apply Fin.ext
      exact congrArg Prod.fst (stageTreeAddress_root s low (hRoot false))
    change IdealDecoratedTree.seed K ((paddedStageForest K _ draw unused (stageTreeRoot low)).2) = _
    rw [he]
    exact paddedStageForest_seed_at_root K _ draw unused low (hRoot false)
  have hWait (upper : Bool) :
      (forest (midpointRootSlot lo₁ lo₂ normal K second upper)).1 =
        wait (midpointStage cutoff lo₁ lo₂ normal K flags h second upper) := by
    rw [hforest,← hSlot upper]
    exact paddedStageForest_wait_at_root K _ draw unused _ (hRoot upper)
  let lowPort := (E a₀).val
  have hlowMark : lowPort.1.val ∈ core := hretain (E a₀).property
  let j := coreJumpAt (ω := ω) core lowPort hlowMark (hactive (E a₀))
  have hjb : O.forward j = b := by
    cases b
    · have hh : V.reverseJump ω core q.1.val.val = j := Subtype.ext (Subtype.ext hhead)
      rw [← hh,O.reverse_forward,q.1.val.property]
      rfl
    · have hh : q.1.val.val = j := Subtype.ext (Subtype.ext htail)
      exact hh ▸ q.1.val.property
  have hbDir : centralTreeDirection K (normal,true)
      (forest (midpointRootSlot lo₁ lo₂ normal K second false)).2 = b := by
    unfold centralTreeDirection
    rw [hSeed]
    let TF := fixedStageTrailTape f.val.labels f.val.edge f.val.environment f.val.matching
      f.val.turn f.val.routes f.val.exterior f.val.active rank embed source.1
    let TB := fixedStageTrailTape E f.val.edge ω f.val.matching hturn
      (by rw [hEdge]; exact hcert) (by rw [hEdge]; exact hreport) hactive rank embed source.1
    have he₁ := freshPairCoinTape_rootOut f.val.labels f.val.edge f.val.environment f.val.matching
      f.val.turn f.val.routes f.val.exterior f.val.active rank embed source.1 source.2 a₀
      (by rw [hEdge]; exact midpointLower_has_no_incoming cutoff lo₁ lo₂ normal K flags h second)
    change rootOut (draw.2 low).1 (draw.2 low).2 (normal,true) =
      stageOutFromTape f.val.edge f.val.matching rank TF a₀ at he₁
    rw [he₁]
    have he₂ : stageOutFromTape f.val.edge f.val.matching rank TF a₀ =
        stageOutFromTape f.val.edge f.val.matching rank TB a₀ :=
      midpointStageTape_out_original V cutoff lo₁ lo₂ normal K flags h hfit η hactive f hLabels
        hScatter hturn (by rw [hEdge]; exact hcert) (by rw [hEdge]; exact hreport) rank embed source a₀
    rw [he₂]
    have he₃ := stageOutFromTape_eq_physical E f.val.edge ω f.val.matching hturn
      (by rw [hEdge]; exact hcert) (by rw [hEdge]; exact hreport) hactive rank embed source.1 a₀
    change stageOutFromTape f.val.edge f.val.matching rank TB a₀ = O.forward j at he₃
    exact he₃.trans hjb
  rw [idealFaceMidpointScore,hbDir,hWait false,hWait true]
  have hl' := hwaitRoot (!b) l hl
  have hr' := hwaitRoot b r hr
  rw [hl',hr',hSlot b]
  cases b <;> rfl


end LorentzMirror.Affine.Raw
