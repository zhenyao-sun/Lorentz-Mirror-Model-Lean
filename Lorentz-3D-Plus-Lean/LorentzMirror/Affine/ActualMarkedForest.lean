import LorentzMirror.Affine.ChronologicalMarkedReport
import LorentzMirror.Affine.ActualMidpointForest

open MeasureTheory ProbabilityTheory
open scoped Classical unitInterval

namespace LorentzMirror.Affine.Raw

open Moments Retention

variable {d : ℕ}

local instance : MeasurableSpace (List Bool) := ⊤
local instance : MeasurableSingletonClass (List Bool) := ⟨fun _ => trivial⟩

/-- Construct the actual registered graph in finite volume. Failed
certificates select the independent fallback before any coin is read. -/
noncomputable def markedFrameFromReport (V : CutVolume d) (cutoff : ℕ)
    (root : Site d) (K : ℕ)
    (q : MidpointFrameReport V (initialMarked root K)) :
    Option (OrderedStageFrame V (initialMarked root K)) := by
  let s := initialMarked root K
  let core := transcriptErased cutoff s q.1
  let ω := extendMatchingTable V q.2.1
  exact if h : CompleteFlags cutoff s q.1 then
    if hfit : core ⊆ V.sites then
      let E := stagePortEquiv V cutoff s q.1 (by simp [s,initialMarked]) h hfit
      let edge := markedStageEdge root K
      if ht : ∀ a, E (stageTurn q.2.2 a) = registeredTurn V ω core (E a) then
        if hc : ∀ a b, edge a b → ErasedRoute V ω core (E a).val (E b).val then
          if he : selectedExteriorPorts V ω core (fun x y => ¬ stageRegistration E edge x y) = none then
            if ha : ∀ a : registeredPorts V core, V.Active ω (.inl a.val) then
              some ⟨⟨core,ω,edge,E,q.2.2,ht,hc,he,ha⟩,
                markedStageEdge_parentOrder root K⟩
            else none
          else none
        else none
      else none
    else none
  else none

theorem measurable_markedFrameReadout {X : Type*} [MeasurableSpace X]
    {V : CutVolume d} (cutoff : ℕ) (root : Site d) (K : ℕ)
    (report : X → MidpointFrameReport V (initialMarked root K)) (hr : Measurable report)
    (rank : StagePort (initialMarked root K) ↪ ℕ) (embed : V.Dart ↪ ℕ) :
    Measurable (fun z : X × StageLocalSource (initialMarked root K) =>
      stagePairTapeForFrame rank embed (markedFrameFromReport V cutoff root K (report z.1)) z.2) := by
  have hm : Measurable (fun z : MidpointFrameReport V (initialMarked root K) ×
      StageLocalSource (initialMarked root K) =>
      stagePairTapeForFrame rank embed (markedFrameFromReport V cutoff root K z.1) z.2) :=
    measurable_from_prod_countable_right fun q =>
      measurable_stagePairTapeForFrame rank embed (markedFrameFromReport V cutoff root K q)
  exact hm.comp (hr.prodMap measurable_id)

theorem measurable_markedReportOfDraw (V : CutVolume d) (cutoff n : ℕ) (root : Site d) (K : ℕ) :
    Measurable (markedReportOfDraw V cutoff n root K) := by
  let s := initialMarked root K
  have hh := measurable_numbered_history (s := s) cutoff n
  refine (((measurable_of_countable (stopFlags cutoff s)).comp hh).comp measurable_fst).prodMk ((measurable_pi_iff.2 fun a => ?_).prodMk ?_)
  · have hf : Measurable (fun F : Site d ⊕ ℕ → Bool => markedRootField root F a.val) := by
      by_cases ha : a.val = root
      · simpa [markedRootField,ha] using (measurable_const (a := true) :
          Measurable (fun _ : Site d ⊕ ℕ → Bool => true))
      · simpa [markedRootField,ha] using measurable_pi_apply (Sum.inl a.val : Site d ⊕ ℕ)
    exact (measurable_of_countable (fun q : Bool × Matching d => (realizeMarkedSite q).2)).comp
      ((hf.comp measurable_fst).prodMk
        ((measurable_pi_apply a.val).comp (measurable_fst.comp measurable_snd)))
  · exact shareSeeds_measurable _
      (hh (show MeasurableSet {l : List Bool | CompleteFlags cutoff s l} from MeasurableSet.of_discrete)) _
      (fun j => (measurable_of_countable (fun l : List Bool => forestSite cutoff s l j)).comp hh)

set_option quotPrecheck false in
/-- The finite reporter accepts the same successful stage certificates
as the original environment and recovers the exact registry and
matching field used in the recursive physical score transfer. -/
theorem markedFrame_original_success (V : CutVolume d) (cutoff : ℕ) (root : Site d) (K : ℕ) (flags : List Bool)
    (h : CompleteFlags cutoff (initialMarked root K) flags)
    (hfit : transcriptErased cutoff (initialMarked root K) flags ⊆ V.sites)
    (ω : Environment d) (m : Fin (initialMarked root K).idealSize → Matching d)
    (hturn : ∀ a,
      let E := stagePortEquiv V cutoff (initialMarked root K) flags (by simp [initialMarked]) h hfit
      E (stageTurn m a) = registeredTurn V ω (transcriptErased cutoff (initialMarked root K) flags) (E a))
    (hcert : ∀ a b, markedStageEdge root K a b →
      let E := stagePortEquiv V cutoff (initialMarked root K) flags (by simp [initialMarked]) h hfit
      ErasedRoute V ω (transcriptErased cutoff (initialMarked root K) flags) (E a).val (E b).val)
    (hreport : selectedExteriorPorts V ω (transcriptErased cutoff (initialMarked root K) flags)
      (fun x y => ¬stageRegistration
        (stagePortEquiv V cutoff (initialMarked root K) flags (by simp [initialMarked]) h hfit)
        (markedStageEdge root K) x y) = none)
    (hactive : ∀ a : registeredPorts V (transcriptErased cutoff (initialMarked root K) flags),
      V.Active ω (.inl a.val)) :
    let s := initialMarked root K
    let E := stagePortEquiv V cutoff s flags (by simp [s,initialMarked]) h hfit
    ∃ f : OrderedStageFrame V s,
      markedFrameFromReport V cutoff root K (flags,(fun a => ω a.val),m) = some f ∧
      f.val.edge = markedStageEdge root K ∧
      (∀ a, (f.val.labels a).val = (E a).val) ∧
      V.scatter f.val.environment = V.scatter ω ∧ f.val.matching = m := by
  intro s E
  let ξ := extendMatchingTable V (fun a => ω a.val)
  let core := transcriptErased cutoff s flags
  let edge := markedStageEdge root K
  have hlocal (x : Site d) (hx : x ∈ V.sites) : ξ x = ω x := extendMatchingTable_on_volume V ω hx
  have hscatter : V.scatter ξ = V.scatter ω := scatter_extendMatchingTable V ω
  have ht (a) : E (stageTurn m a) = registeredTurn V ξ core (E a) := by
    rw [hturn a]
    apply Subtype.ext
    change ((E a).val.1, ω (E a).val.1.val (E a).val.2) =
      ((E a).val.1, ξ (E a).val.1.val (E a).val.2)
    rw [hlocal _ (E a).val.1.property]
  have hc (a b) (hab : edge a b) : ErasedRoute V ξ core (E a).val (E b).val :=
    (ErasedRoute.congr (fun x hx _ => hlocal x hx) (E a).val (E b).val).mpr (hcert a b hab)
  have he : selectedExteriorPorts V ξ core (fun x y => ¬stageRegistration E edge x y) = none :=
    (selectedExteriorPorts_congr V ξ core ω (fun x hx _ => hlocal x hx) _).trans hreport
  have ha (a : registeredPorts V core) : V.Active ξ (.inl a.val) := by
    rw [V.active_eq_of_scatter_eq hscatter]
    exact hactive a
  let f : OrderedStageFrame V s :=
    ⟨⟨core,ξ,edge,E,m,ht,hc,he,ha⟩,markedStageEdge_parentOrder root K⟩
  refine ⟨f, ?_, rfl, fun _ => rfl, hscatter, rfl⟩
  unfold markedFrameFromReport
  dsimp only
  rw [dite_eq_left h, dite_eq_left hfit, dite_eq_left ht, dite_eq_left hc, dite_eq_left he, dite_eq_left ha]

noncomputable def markedStageData (V : CutVolume d) (cutoff n : ℕ) (root : Site d) (K : ℕ) (rank : StagePort (initialMarked root K) ↪ ℕ) (embed : V.Dart ↪ ℕ)
    (z : MidpointRawDraw (initialMarked root K)) :
    (StageScans (initialMarked root K) → ℕ) ×
      (Fin (initialMarked root K).idealSize → PortSeed d) :=
  let s := initialMarked root K
  let q := markedReportOfDraw V cutoff n root K z.1
  let coins := stagePairTapeForFrame rank embed (markedFrameFromReport V cutoff root K q) z.2
  (waitingPrefix (forestPlan s.discoveries.length s.idealRoots).length (Adaptive.answer (query cutoff s) z.1.1),
    fun j => (q.2.2 j, fun v => coins (j,v)))

theorem markedStageData_measurePreserving (V : CutVolume d) (cutoff n : ℕ) (root : Site d) (K : ℕ) (p : I) (hp : p ≠ 0)
    (rank : StagePort (initialMarked root K) ↪ ℕ) (embed : V.Dart ↪ ℕ) :
    let s := initialMarked root K
    MeasurePreserving (markedStageData V cutoff n root K rank embed) (midpointRawLaw s p)
      ((Measure.pi (fun _ : StageScans s => geometricMeasure p)).prod
        (Measure.pi fun _ : Fin s.idealSize => portSeedLaw d)) := by
  intro s
  let report := markedReportOfDraw V cutoff n root K
  let frame := markedFrameFromReport V cutoff root K ∘ report
  have hr := measurable_markedReportOfDraw V cutoff n root K
  have hf := measurable_markedFrameReadout cutoff root K report hr rank embed
  refine ⟨?_,joint_geometric_discoverySeed_law cutoff n p hp (by simp [s,initialMarked]) rank embed frame hf⟩
  apply ((ideal_stage_lengths_law cutoff s p hp
    (forestPlan s.discoveries.length s.idealRoots).length).measurable.comp
      (measurable_fst.comp measurable_fst)).prodMk
  apply measurable_pi_iff.2
  intro j
  exact ((measurable_pi_apply j).comp (measurable_snd.comp (measurable_snd.comp
    (hr.comp measurable_fst)))).prodMk
    (measurable_pi_iff.2 fun v => (measurable_pi_apply (j,v)).comp hf)

/-- The tagged seed occupies exactly the single stage preceding the
discovery labels. The split retains all discovery seeds. -/
noncomputable def markedStageLabels (root : Site d) (K : ℕ) :
    Unit ⊕ StageScans (initialMarked root K) ≃ Fin (initialMarked root K).idealSize := by
  let s := initialMarked root K
  let f : Unit ⊕ StageScans s → Fin s.idealSize :=
    Sum.elim (fun _ => markedRootLabel root K) (discoveryLabel s)
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro a b h
    rcases a with ⟨⟩ | a <;> rcases b with ⟨⟩ | b
    · rfl
    · have hb := congrArg Fin.val h
      change 0 = 1 + b.val at hb
      omega
    · have ha := congrArg Fin.val h
      change 1 + a.val = 0 at ha
      omega
    · exact congrArg Sum.inr (discoveryLabel_injective s h)
  · intro j
    rcases markedStage_root_or_discovery root K j with hj | ⟨i,hi⟩
    · exact ⟨.inl (),Fin.ext hj.symm⟩
    · exact ⟨.inr i,hi⟩

theorem markedStageSeedSplit_measurePreserving (root : Site d) (K : ℕ) :
    let s := initialMarked root K
    MeasurePreserving
      (fun z : Fin s.idealSize → PortSeed d => (z (markedRootLabel root K),fun j => z (discoveryLabel s j)))
      (Measure.pi fun _ : Fin s.idealSize => portSeedLaw d)
      ((portSeedLaw d).prod (Measure.pi fun _ : StageScans s => portSeedLaw d)) := by
  intro s
  let μ := portSeedLaw d
  letI : IsProbabilityMeasure μ := by unfold μ portSeedLaw; infer_instance
  let e := markedStageLabels root K
  have h₁ := measurePreserving_piCongrLeft (fun _ : Unit ⊕ StageScans s => μ) e.symm
  have h₂ := measurePreserving_sumPiEquivProdPi (fun _ : Unit ⊕ StageScans s => μ)
  have h₃ : MeasurePreserving (fun z : Unit → PortSeed d => z ())
      (Measure.pi fun _ : Unit => μ) μ := by
    refine ⟨measurable_pi_apply (),?_⟩
    rw [← Measure.infinitePi_eq_pi,Measure.infinitePi_map_eval]
  have h := (h₃.prod (MeasurePreserving.id _)).comp (h₂.comp h₁)
  convert h using 1
  funext z
  apply Prod.ext
  · simp [Function.comp_def, Prod.map, MeasurableEquiv.coe_sumPiEquivProdPi, Equiv.sumPiEquivProdPi,
      MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply,
      e,markedStageLabels]
    rfl
  · funext j
    simp [Function.comp_def, Prod.map, MeasurableEquiv.coe_sumPiEquivProdPi, Equiv.sumPiEquivProdPi,
      MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply,
      e,markedStageLabels]
    rfl

/-- The padded physical draw exports the tagged seed and all its
initial child trees jointly. The tagged seed remains independent of
the entire padded forest, including waits on ignored branches. -/
theorem actualMarkedForest_measurePreserving (V : CutVolume d) (cutoff n : ℕ) (root : Site d)
    (K N : ℕ) (p : I) (hp : p ≠ 0)
    (rank : StagePort (initialMarked root K) ↪ ℕ) (embed : V.Dart ↪ ℕ)
    (hN : ∀ i : StageScans (initialMarked root K),
      (stageTreeAddress (initialMarked root K) i).2.length ≤ N) :
    let s := initialMarked root K
    MeasurePreserving (fun z : MidpointRawDraw s × StageForestTape s N =>
      let actual := markedStageData V cutoff n root K rank embed z.1
      (actual.2 (markedRootLabel root K),paddedStageForest N hN
        (actual.1,fun j => actual.2 (discoveryLabel s j)) z.2))
      ((midpointRawLaw s p).prod (stageForestTapeLaw s p N))
      ((portSeedLaw d).prod
        (Measure.pi fun _ : Fin s.pending.length => (geometricMeasure p).prod (idealDecoratedLaw d p N))) := by
  intro s
  let ν := Measure.pi fun _ : StageScans s => geometricMeasure p
  let μ := portSeedLaw d
  let ξ := Measure.pi fun _ : StageScans s => portSeedLaw d
  let π := stageForestTapeLaw s p N
  haveI : IsProbabilityMeasure μ := by unfold μ portSeedLaw; infer_instance
  have hs := (MeasurePreserving.id ν).prod (markedStageSeedSplit_measurePreserving root K)
  have hc := markedStageData_measurePreserving V cutoff n root K p hp rank embed
  have hpairs : MeasurePreserving (fun z : _ × (_ × _) => (z.2.1,(z.1,z.2.2)))
      (ν.prod (μ.prod ξ)) (μ.prod (ν.prod ξ)) := by
    exact (measurePreserving_prodAssoc μ ν ξ).comp
      ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).prod (MeasurePreserving.id ξ) |>.comp
        (measurePreserving_prodAssoc ν μ ξ).symm)
  exact ((MeasurePreserving.id μ).prod (paddedStageForest_measurePreserving p N hN)).comp
    ((measurePreserving_prodAssoc μ (ν.prod ξ) π).comp
      (((hpairs.comp (hs.comp hc))).prod (MeasurePreserving.id π)))

/-- The reserved root has no incoming registered edge. Every scan
has its exact inward port, including the scans from the root. -/
theorem markedStage_arrivals (root : Site d) (K : ℕ) :
    let s := initialMarked root K
    let edge := markedStageEdge root K
    (∀ a b, edge a b → b.1 ≠ markedRootLabel root K) ∧
    ∀ i : StageScans s, ∃ a, edge a (discoveryLabel s i,(stageRay s i).direction.opposite) := by
  intro s edge
  constructor
  · intro a b hb he
    have hlabel (i : StageScans s) : discoveryLabel s i ≠ markedRootLabel root K := by
      intro hh
      have hh' := congrArg Fin.val hh
      change 1+i.val = 0 at hh'
      omega
    rcases hb with ⟨i,j,_,_,rfl⟩ | ⟨i,_,_,rfl⟩
    · exact hlabel i he
    · exact hlabel i he
  · intro i
    cases hp : (stageRay s i).parent with
    | none => exact ⟨_,Or.inr ⟨i,hp,rfl,rfl⟩⟩
    | some q =>
      let j := stageParentScan s i q hp
      exact ⟨(discoveryLabel s j,(stageRay s i).direction),
        Or.inl ⟨i,discoveryLabel s j,(stageParentScan_label s i q hp).symm ▸ hp,rfl,rfl⟩⟩

/-- The fair root-pair bits on the finite accepted frame recover the
unchanged physical oriented port readout at the tagged mark. -/
theorem markedFrame_rootOut_tape (V : CutVolume d) (root : Site d) (K : ℕ)
    (f : OrderedStageFrame V (initialMarked root K)) (he : f.val.edge = markedStageEdge root K)
    (rank : StagePort (initialMarked root K) ↪ ℕ) (embed : V.Dart ↪ ℕ)
    (source : StageLocalSource (initialMarked root K)) (v : Port d) :
    let i := markedRootLabel root K
    let tape := fixedStageTrailTape f.val.labels f.val.edge f.val.environment f.val.matching
      f.val.turn f.val.routes f.val.exterior f.val.active rank embed source.1
    rootOut (f.val.matching i) (fun a => stagePairTapeForFrame rank embed (some f) source (i,a)) v =
      stageOutFromTape f.val.edge f.val.matching rank tape (i,v) := by
  intro i tape
  exact freshPairCoinTape_rootOut f.val.labels f.val.edge f.val.environment f.val.matching
    f.val.turn f.val.routes f.val.exterior f.val.active rank embed source.1 source.2 (i,v)
    (by rw [he]; exact (markedStage_arrivals root K).1)

/-- The fair child-pair bits on the finite accepted frame recover each
physical out-port when its registered arrival is inward. -/
theorem markedFrame_childOut_tape (V : CutVolume d) (root : Site d) (K : ℕ)
    (f : OrderedStageFrame V (initialMarked root K)) (he : f.val.edge = markedStageEdge root K)
    (rank : StagePort (initialMarked root K) ↪ ℕ) (embed : V.Dart ↪ ℕ)
    (source : StageLocalSource (initialMarked root K)) (i : StageScans (initialMarked root K)) :
    let s := initialMarked root K
    let j := discoveryLabel s i
    let entry := (stageRay s i).direction.opposite
    let tape := fixedStageTrailTape f.val.labels f.val.edge f.val.environment f.val.matching
      f.val.turn f.val.routes f.val.exterior f.val.active rank embed source.1
    stageOutFromTape f.val.edge f.val.matching rank tape (j,entry) = false →
    ∀ v, childOut (f.val.matching j) (fun w => stagePairTapeForFrame rank embed (some f) source (j,w)) entry v =
      stageOutFromTape f.val.edge f.val.matching rank tape (j,v) := by
  intro s j entry tape hin v
  obtain ⟨parent,hparent⟩ := (markedStage_arrivals root K).2 i
  exact freshPairCoinTape_childOut f.val.labels f.val.edge f.val.environment f.val.matching
    f.val.turn f.val.routes f.val.exterior f.val.active rank f.property embed source.1 source.2
    (parent := parent) (incoming := (j,entry)) (a := (j,v)) (he.symm ▸ hparent) rfl hin

variable {B : ℕ} [NeZero B] {sites : Finset (Site d)}

/-- The successful finite decoder on the live physical draw returns
the same registered labels and scatter table used in the physical score. -/
theorem originalMarked_frame_success
    (corners : MarkedSample sites × CutSample sites → Finset (Site d))
    (inside : ∀ z c, c ∈ corners z → CutVolume.cellSites c B ⊆ (sampleVolume sites z.2).sites)
    (cells : Finset (Site d)) (hcover : ∀ x ∈ sites, ∃ c ∈ cells, x ∈ CutVolume.cellSites c B)
    (cutoff n K : ℕ) (hc : 1 < cutoff) (hn : markedScanLength cutoff d K ≤ n)
    (w : MarkedRootSample sites) (hm : w ∈ finiteRootMarked sites) (F : Site d ⊕ ℕ → Bool)
    (draw : MatchingDraw d (Site d) (Fin (initialMarked w.2.val K).idealSize))
    (hdraw : sites.restrict (markedPhysicalDraw w.2.val F draw.1) = w.1.1)
    (ha : F ∉ activeDisagrees cutoff (initialMarked w.2.val K))
    (hgap : w ∉ originalMarkedGapHit corners inside cells (K+1))
    (hext : w ∉ originalMarkedExteriorFailure cutoff K) (axis : Fin d) :
    let V := sampleVolume sites w.1.2
    let s := initialMarked w.2.val K
    let field := finiteMarkField w.1.1
    let ω := profileEnvironment sites w.1.1
    let flags := markedStoppedFlags cutoff w.2.val K field
    let Q := markedReportOfDraw V cutoff n w.2.val K (F,draw)
    Intact V (transcriptFootprint cutoff s flags) →
      ∀ (h : CompleteFlags cutoff s flags) (hfit : transcriptErased cutoff s flags ⊆ V.sites),
        let E := stagePortEquiv V cutoff s flags (by simp [s,initialMarked]) h hfit
        ∃ f : OrderedStageFrame V s,
          markedFrameFromReport V cutoff w.2.val K Q = some f ∧
          f.val.edge = markedStageEdge w.2.val K ∧
          (∀ a, (f.val.labels a).val = (E a).val) ∧
          V.scatter f.val.environment = V.scatter ω ∧ f.val.matching = Q.2.2 := by
  intro V s field ω flags Q hi h hfit E
  have hb (a : sites) (ha : (w.1.1 a).1 = false) : (w.1.1 a).2 = Matching.straight d := by
    have he : markedPhysicalDraw w.2.val F draw.1 a.val = w.1.1 a := congrFun hdraw a
    rw [← he] at ha ⊢
    change markedRootField w.2.val F a.val = false at ha
    simp [markedPhysicalDraw,realizeMarkedSite,ha]
  obtain ⟨_,hac,hcert,hrep,_⟩ := originalMarked_chronological_gates corners inside cells hcover cutoff K hc
    w hm hb hgap hext axis 0 hi h hfit
  obtain ⟨hfl,htable,hmatch,_⟩ := originalMarked_numbered_data cutoff n K hc hn w F draw hdraw ha hi h
  have hQ : Q = (flags,(fun a : V.sites => ω a.val),Q.2.2) :=
    Prod.ext hfl (Prod.ext (funext htable) rfl)
  have ht (a) : E (stageTurn Q.2.2 a) = registeredTurn V ω (transcriptErased cutoff s flags) (E a) := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change Q.2.2 a.1 a.2 = ω (forestSite cutoff s flags a.1) a.2
      rw [hmatch]
  obtain ⟨f,hf,hedge,hl,hs,hm⟩ := markedFrame_original_success V cutoff w.2.val K flags h hfit
    ω Q.2.2 ht hcert hrep hac
  exact ⟨f,hQ.symm ▸ hf,hedge,hl,hs,hm⟩

/-- Every physical port has exactly one initial scan slot. -/
noncomputable def markedRootPortSlots (root : Site d) (K : ℕ) :
    Fin (initialMarked root K).pending.length ≃ Port d := by
  let s := initialMarked root K
  have hl : s.pending.length = (ports d).length := by simp [s,initialMarked]
  let f (i : Fin s.pending.length) : Port d := (ports d).get ⟨i.val,hl ▸ i.isLt⟩
  have hn : (ports d).Nodup := by
    change ((List.ofFn fun i : Fin d => i).product [false,true]).Nodup
    exact (List.nodup_ofFn_ofInjective (fun _ _ h => h)).product (by decide)
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro i j h
    have he := hn.get_inj_iff.mp h
    exact Fin.ext (congrArg (fun x : Fin (ports d).length => x.val) he)
  · intro a
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp (mem_ports a)
    exact ⟨⟨i.val,hl.symm ▸ i.isLt⟩,hi⟩

/-- Decode the tagged root and all padded branches into one decorated
tree, retaining the explicit waiting length at each departing port. -/
noncomputable def decodeMarkedForest (root : Site d) (K N : ℕ)
    (z : PortSeed d × DecoratedStageForest (initialMarked root K) N) :
    IdealDecoratedTree d (N+1) :=
  let e := markedRootPortSlots root K
  ((z.1,fun v => (z.2 (e.symm v)).1),fun v => (z.2 (e.symm v)).2)

theorem decodeMarkedForest_measurePreserving (root : Site d) (K N : ℕ) (p : I) :
    let s := initialMarked root K
    MeasurePreserving (decodeMarkedForest root K N)
      ((portSeedLaw d).prod
        (Measure.pi fun _ : Fin s.pending.length => (geometricMeasure p).prod (idealDecoratedLaw d p N)))
      (idealDecoratedLaw d p (N+1)) := by
  intro s
  let μ := portSeedLaw d
  let ν := geometricMeasure p
  let ξ := idealDecoratedLaw d p N
  haveI : IsProbabilityMeasure μ := by unfold μ portSeedLaw; infer_instance
  let e := markedRootPortSlots root K
  have h₁ := measurePreserving_piCongrLeft (fun _ : Port d => ν.prod ξ) e
  have h₂ := measurePreserving_arrowProdEquivProdArrow ℕ (IdealDecoratedTree d N) (Port d)
    (fun _ => ν) (fun _ => ξ)
  have hp := (measurePreserving_prodAssoc μ (Measure.pi fun _ : Port d => ν)
    (Measure.pi fun _ : Port d => ξ)).symm.comp ((MeasurePreserving.id μ).prod (h₂.comp h₁))
  convert hp using 1 <;> try rfl
  apply heq_of_eq
  funext z
  let read := (MeasurableEquiv.piCongrLeft (fun _ : Port d => ℕ × IdealDecoratedTree d N) e) z.2
  change ((z.1,fun v => (z.2 (e.symm v)).1),fun v => (z.2 (e.symm v)).2) =
    ((z.1,fun v => (read v).1),fun v => (read v).2)
  simp [read,MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply]

/-- Read the full padded tree from the common live tape. -/
noncomputable def actualMarkedTree (V : CutVolume d) (cutoff n : ℕ) (root : Site d)
    (K N : ℕ) (rank : StagePort (initialMarked root K) ↪ ℕ) (embed : V.Dart ↪ ℕ)
    (hN : ∀ i : StageScans (initialMarked root K),
      (stageTreeAddress (initialMarked root K) i).2.length ≤ N)
    (z : MidpointRawDraw (initialMarked root K) × StageForestTape (initialMarked root K) N) :
    IdealDecoratedTree d (N+1) :=
  let s := initialMarked root K
  let actual := markedStageData V cutoff n root K rank embed z.1
  decodeMarkedForest root K N (actual.2 (markedRootLabel root K),paddedStageForest N hN
    (actual.1,fun j => actual.2 (discoveryLabel s j)) z.2)

/-- The common live tape has the complete ideal tagged-root tree law,
including independent padding on unvisited branches. -/
theorem actualMarkedTree_measurePreserving (V : CutVolume d) (cutoff n : ℕ) (root : Site d)
    (K N : ℕ) (p : I) (hp : p ≠ 0)
    (rank : StagePort (initialMarked root K) ↪ ℕ) (embed : V.Dart ↪ ℕ)
    (hN : ∀ i : StageScans (initialMarked root K),
      (stageTreeAddress (initialMarked root K) i).2.length ≤ N) :
    let s := initialMarked root K
    MeasurePreserving (actualMarkedTree V cutoff n root K N rank embed hN)
      ((midpointRawLaw s p).prod (stageForestTapeLaw s p N))
      (idealDecoratedLaw d p (N+1)) :=
  (decodeMarkedForest_measurePreserving root K N p).comp
    (actualMarkedForest_measurePreserving V cutoff n root K N p hp rank embed hN)

/-- The padded slot of the physical root child is the exact slot
decoded for its departing port, with the empty child address. -/
theorem markedRootChildChoice_address (cutoff : ℕ) (root : Site d) (K : ℕ) (flags : List Bool)
    (h : CompleteFlags cutoff (initialMarked root K) flags) (v : Port d)
    (fallback : StageScans (initialMarked root K)) :
    stageTreeAddress (initialMarked root K) (markedRootChildChoice root K v fallback) =
      (((markedRootPortSlots root K).symm v).val,[]) := by
  let s := initialMarked root K
  let i := markedRootChildChoice root K v fallback
  have hi := markedRootChildChoice_spec cutoff root K flags h v fallback
  have hp : (stageRay s i).parent = none := hi.1
  have hs : i.val < s.pending.length := (initial_plan_none_iff s i.val i.isLt).mp hp
  let j : Fin s.pending.length := ⟨i.val,hs⟩
  obtain ⟨tail,he,_⟩ := forestPlan_initial_prefix s.discoveries.length s.idealRoots [] (by simp)
  simp only [List.append_nil] at he
  have hlen : i.val < s.idealRoots.length := by simpa [SearchState.idealRoots] using hs
  have hr : stageRay s i = s.idealRoots[i.val] := by
    have hEq := congrArg (fun l : List (ForestRay d) => l[i.val]?) he
    rw [List.getElem?_eq_getElem i.isLt,List.getElem?_append_left hlen,List.getElem?_eq_getElem hlen] at hEq
    exact Option.some.inj hEq
  have hv : markedRootPortSlots root K j = (stageRay s i).direction := by
    rw [hr]
    simp [markedRootPortSlots,j,s,SearchState.idealRoots,initialMarked,RayTask.forestRay]
    rfl
  have hj : j = (markedRootPortSlots root K).symm v :=
    ((Equiv.symm_apply_eq _).mpr (hv.trans hi.2).symm).symm
  rw [stageTreeAddress_root s i hp]
  exact Prod.ext (congrArg Fin.val hj) rfl

/-- The source padded depth includes every occupied physical stage. -/
theorem markedStage_address_length_le (root : Site d) (K : ℕ)
    (i : StageScans (initialMarked root K)) :
    (stageTreeAddress (initialMarked root K) i).2.length ≤ K :=
  Nat.le.intro (stageTreeAddress_length_depth (initialMarked root K) K
    (fun _ ht => (initialMarked_task_data root K ht).2.2) i)

end LorentzMirror.Affine.Raw
