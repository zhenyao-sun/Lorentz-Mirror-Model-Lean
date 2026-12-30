import LorentzMirror.Homogenization.RootedSourceSelection

open scoped Classical

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments

variable {d : ℕ}

/-- Direct scalar observation in a physical finite box, starting at the
two named genuine cut sources and retaining the first-path end markers. -/
noncomputable def physicalBoxScoreWith
    (readout : PortWalkChart d → PhysicalDart d → (State d → ℂ) → (ℕ → PortCoin d) → ℂ)
    (V : CutVolume d) (ω : Environment d) (s : V.PathSigns ω) (K : Finset (Site d))
    (mark : Site d → Bool) (ports : List (State d)) (C : Set (List (RootedGraphReadout d)))
    (a other : State d) (f : State d → ℂ) (depth : ℕ)
    (g : List (RootedGraphReadout d) → List (Option (PhysicalDart d)) → ℂ)
    (coins : (ℕ → PortCoin d) × (ℕ → PortCoin d)) : ℝ :=
  let c := ports.map (finiteRootedGraphAt V ω s K mark)
  let A := physicalPortWalkChart V ω K (V.orientationFromSigns ω K s)
  let start (q : State d) :=
    ((namedReturn ω (finiteBoxCut V) (K : Set (Site d)) (.inr q)).map Prod.snd).getD (.inr q)
  let payoff (q : State d) :=
    ((terminalReadout ω (keptBonds V.sites V.cuts) (reverseState q)).map (f ∘ Prod.snd)).getD 0
  let path := tracePrefix (namedFirstReturnAssignedNext ω (finiteBoxCut V)
    (K : Set (Site d))) (.inr a) depth
  if c ∈ C ∧ rootedFiniteSourceAt V ω s a ∧ rootedFiniteSourceAt V ω s other then
    exitScore (payoff a) (payoff other) (g c (some (.inr a) :: path))
      (readout A (start a) f coins.1) (readout A (start other) f coins.2)
  else 0

set_option maxHeartbeats 800000 in
/-- The canonical plan's finite scalar is exactly the direct physical
one, with both localization and genuine-cut selection expressed in the
same named graph coordinates. -/
theorem finiteCanonicalScoreWith_eq_physicalBoxScoreWith
    (readout : PortWalkChart d → PhysicalDart d → (State d → ℂ) → (ℕ → PortCoin d) → ℂ)
    (V : CutVolume d) (selectCore : BoxFlags V → BoxBits V → Finset (Site d))
    (w : FairProfile V.sites V.cuts) (hw : validMarkedProfile V w)
    (mark : Site d → Bool) (hm : ∀ x : V.sites, (w.1 x).1 = mark x.val)
    (ports : List (State d)) (C : Set (List (RootedGraphReadout d))) (a other : State d)
    (f : State d → ℂ) (depth : ℕ)
    (g : List (RootedGraphReadout d) → List (Option (PhysicalDart d)) → ℂ)
    (coins : (ℕ → PortCoin d) × (ℕ → PortCoin d)) :
    let ω := profileEnvironment V.sites w.1
    let s := V.pathSignsOfHalfSigns ω w.2
    let K := selectCore (fun x => (w.1 x).1) (observedActiveBits V w)
    finiteCanonicalScoreWith (selectCore := selectCore) readout
      (fun o => finiteGraphCylinder V ports o ∈ C ∧
        V.cut (physicalBond a) = true ∧ V.cut (physicalBond other) = true)
      a other f depth (fun r path => g ((r.map (finiteGraphCylinder V ports)).getD [])
        (some (.inr a) :: path)) w coins =
    physicalBoxScoreWith readout V ω s K mark ports C a other f depth g coins := by
  intro ω s K
  let c := ports.map (finiteRootedGraphAt V ω s K mark)
  have hc := finiteGraphCylinder_eq_physicalPortReadouts V selectCore w hw ports mark hm
  rw [show physicalBoxScoreWith readout V ω s K mark ports C a other f depth g coins = _
    from rfl]
  have hLoc : (∃ o, finiteObservedGrid V selectCore w = some o ∧
      finiteGraphCylinder V ports o ∈ C ∧
      V.cut (physicalBond a) = true ∧ V.cut (physicalBond other) = true) ↔
      c ∈ C ∧ V.cut (physicalBond a) = true ∧ V.cut (physicalBond other) = true := by
    obtain ⟨o,ho⟩ : ∃ o, finiteObservedGrid V selectCore w = some o := by
      simp [finiteObservedGrid,hw]
    rw [ho] at hc
    have hval : finiteGraphCylinder V ports o = c := Option.some.inj hc
    rw [ho]
    constructor
    · rintro ⟨o',ho',hC,ha,hb⟩
      exact ⟨hval ▸ Option.some.inj ho' ▸ hC,ha,hb⟩
    · rintro ⟨hC,ha,hb⟩
      exact ⟨o,rfl,hval.symm ▸ hC,ha,hb⟩
  unfold finiteCanonicalScoreWith physicalBoxScoreWith
  dsimp only
  rw [hc]
  refine if_congr ?_ rfl rfl
  rw [hLoc,reportPhysicalSource_iff,reportPhysicalSource_iff]
  constructor
  · rintro ⟨⟨hC,ha,hb⟩,ha',hb'⟩
    exact ⟨hC,(reportPhysicalSource_genuineCut_iff V w a).mp ⟨ha,ha'⟩,
      (reportPhysicalSource_genuineCut_iff V w other).mp ⟨hb,hb'⟩⟩
  · rintro ⟨hC,ha,hb⟩
    obtain ⟨ha,ha'⟩ := (reportPhysicalSource_genuineCut_iff V w a).mpr ha
    obtain ⟨hb,hb'⟩ := (reportPhysicalSource_genuineCut_iff V w other).mpr hb
    exact ⟨⟨hC,ha,hb⟩,ha',hb'⟩

set_option maxHeartbeats 800000 in
/-- The actual physical two-tape score is unchanged by reconstructing
the exterior matching and by localizing the cut field to the finite
footprint. The footprint contains the two source cuts and all graph
port cuts. -/
theorem physicalBoxScoreWith_normalized
    (readout : PortWalkChart d → PhysicalDart d → (State d → ℂ) → (ℕ → PortCoin d) → ℂ)
    (box : Finset (Site d)) (Q : Finset (PhysicalBond d)) (hQ : internalBonds box ⊆ Q)
    (cut : PhysicalBond d → Bool) (ω η : Environment d) (hωη : ∀ x ∈ box, ω x = η x)
    (K : Finset (Site d)) (hK : K ⊆ box) (mark : Site d → Bool)
    (rank : State d → ℕ) (hr : Function.Injective rank) (bits : State d → Bool)
    (ports : List (State d)) (C : Set (List (RootedGraphReadout d)))
    (a other : State d) (f : State d → ℂ) (depth : ℕ)
    (g : List (RootedGraphReadout d) → List (Option (PhysicalDart d)) → ℂ)
    (ha : physicalBond a ∈ Q) (ho : physicalBond other ∈ Q)
    (hports : ∀ q ∈ ports, physicalBond q ∈ Q)
    (coins : (ℕ → PortCoin d) × (ℕ → PortCoin d)) :
    let V := CutVolume.mk box (extendCutFootprint Q (Q.restrict cut))
    let U := CutVolume.mk box cut
    physicalBoxScoreWith readout V ω (sharedPhysicalPathSigns V ω rank hr bits) K mark
      ports C a other f depth g coins =
    physicalBoxScoreWith readout U η (sharedPhysicalPathSigns U η rank hr bits) K mark
      ports C a other f depth g coins := by
  intro V U
  let s := sharedPhysicalPathSigns V ω rank hr bits
  let t := sharedPhysicalPathSigns U η rank hr bits
  have hG (q : State d) (hq : physicalBond q ∈ Q) :
      finiteRootedGraphAt V ω s K mark q = finiteRootedGraphAt U η t K mark q :=
    (finiteRootedGraphAt_extendCutFootprint box Q hQ cut ω K mark rank hr bits q hq).trans
      (finiteRootedGraphAt_boxMatching_congr U ω η hωη K mark rank hr bits q)
  have hG' : ports.map (finiteRootedGraphAt V ω s K mark) =
      ports.map (finiteRootedGraphAt U η t K mark) :=
    List.map_congr_left fun q hq => hG q (hports q hq)
  have hsource (q : State d) (hq : physicalBond q ∈ Q) :
      rootedFiniteSourceAt V ω s q ↔ rootedFiniteSourceAt U η t q := by
    by_cases hs : q.1 ∈ box
    · rw [rootedFiniteSourceAt_iff_graph V ω s K mark q hs,
        rootedFiniteSourceAt_iff_graph U η t K mark q hs,hG q hq]
    · simp only [rootedFiniteSourceAt,show V.sites = box from rfl,show U.sites = box from rfl,
        hs,false_and]
  have hchart :
      physicalPortWalkChart V ω K (V.orientationFromSigns ω K s) =
        physicalPortWalkChart U η K (U.orientationFromSigns η K t) :=
    (physicalPortWalkChart_extendCutFootprint box Q hQ cut ω K hK rank hr bits).trans
      (physicalPortWalkChart_boxMatching_congr U ω η hωη K hK rank hr bits)
  have hreturn (q : State d) (hq : q.1 ∈ box) :
      namedReturn ω (finiteBoxCut V) (K : Set (Site d)) (.inr q) =
        namedReturn η (finiteBoxCut U) (K : Set (Site d)) (.inr q) :=
    (congrFun (namedReturn_extendCutFootprint box Q hQ cut ω (K : Set (Site d))) (.inr q)).trans
      (namedReturn_boxCut_congr U ω η hωη _ _ hq)
  have hterminal (q : State d) (hq : q.1 ∈ box) (hcut : U.cut (physicalBond q) = true) :
      terminalReadout ω (keptBonds V.sites V.cuts) (reverseState q) =
        terminalReadout η (keptBonds U.sites U.cuts) (reverseState q) := by
    have hnot : physicalBond (reverseState q) ∉ keptBonds U.sites U.cuts := by
      rw [physicalBond_reverseState]
      intro h
      exact (physicalBond_mem_keptBonds.mp h).1 (by simpa [CutVolume.cuts,cutSet] using hcut)
    have hin : (reverseState (reverseState q)).1 ∈ U.sites := by simpa using hq
    have hkeep := keptBonds_extendCutFootprint box Q hQ cut
    change keptBonds V.sites V.cuts = keptBonds U.sites U.cuts at hkeep
    rw [hkeep]
    exact terminalReadout_boxMatching_congr U ω η hωη (reverseState q) hin hnot
  change physicalBoxScoreWith readout V ω s K mark ports C a other f depth g coins =
    physicalBoxScoreWith readout U η t K mark ports C a other f depth g coins
  unfold physicalBoxScoreWith
  dsimp only
  rw [hG',propext (hsource a ha),propext (hsource other ho)]
  split
  · rename_i hgate
    have hs := hgate.2.1
    have ht := hgate.2.2
    have hp : tracePrefix (namedFirstReturnAssignedNext ω (finiteBoxCut V)
        (K : Set (Site d))) (.inr a) depth =
      tracePrefix (namedFirstReturnAssignedNext η (finiteBoxCut U)
        (K : Set (Site d))) (.inr a) depth :=
      (namedAssignedPrefix_extendCutFootprint box Q hQ cut ω _ _ _).trans
        (namedAssignedPrefix_boxMatching_congr U ω η hωη (K : Set (Site d)) (.inr a) hs.1 depth)
    rw [hchart,hreturn a hs.1,hreturn other ht.1,hterminal a hs.1 hs.2.1,
      hterminal other ht.1 ht.2.1,hp]
  · rfl

variable {b B : ℕ} [NeZero b] [NeZero B]

/-- The physical finite rooted score on the unfactored common sample. -/
noncomputable def rootedPhysicalBoxScore
    (lineCap trailCap incompleteCap expansion : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (ports : List (State d))
    (C : Set (List (RootedGraphReadout d))) (a other : State d)
    (f : State d → ℂ) (depth : ℕ)
    (g : List (RootedGraphReadout d) → List (Option (PhysicalDart d)) → ℂ)
    (readout : PortWalkChart d → PhysicalDart d → (State d → ℂ) → (ℕ → PortCoin d) → ℂ)
    (n : ℕ) (z : JointScoreSample b d) : ℝ :=
  let sample := z.1
  let box := digitRootBox B (sampleDigits sample) n
  let cut := sampleCut sample
  let V := CutVolume.mk box cut
  let ω := sampleMatching sample
  let K := finiteMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion
    (sampleMark sample) ω (sampleDigits sample) cut n
  physicalBoxScoreWith readout V ω (sharedPhysicalPathSigns V ω rank hr z.2.1) K
    (sampleMark sample) ports C a other f depth g z.2.2

set_option maxHeartbeats 1200000 in
/-- The exact finite score on the root/cut atom is the direct score
on the raw box of that same sample, for any choice of walk cutoff. -/
theorem jointFiniteCanonicalScore_eq_rootedPhysicalBoxScore
    (lineCap trailCap incompleteCap expansion : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (ports : List (State d))
    (C : Set (List (RootedGraphReadout d))) (a other : State d)
    (f : State d → ℂ) (depth : ℕ)
    (g : List (RootedGraphReadout d) → List (Option (PhysicalDart d)) → ℂ)
    (readout : PortWalkChart d → PhysicalDart d → (State d → ℂ) → (ℕ → PortCoin d) → ℂ)
    (n : ℕ) (Q : Finset (PhysicalBond d)) (z : JointScoreSample b d)
    (hBlank : ∀ x, sampleMark z.1 x = false → sampleMatching z.1 x = Matching.straight d)
    (hQ : internalBonds (digitRootBox B (sampleDigits z.1) n) ⊆ Q)
    (ha : physicalBond a ∈ Q) (ho : physicalBond other ∈ Q)
    (hports : ∀ q ∈ ports, physicalBond q ∈ Q) :
    jointFiniteCanonicalScore (B := B) lineCap trailCap incompleteCap expansion rank hr
      ports C a other f depth g readout n Q z =
    rootedPhysicalBoxScore (B := B) lineCap trailCap incompleteCap expansion rank hr
      ports C a other f depth g readout n z := by
  let cut := sampleCut z.1
  let c := extendCutFootprint Q (Q.restrict cut)
  let D := extendDigitPrefix n (readDigitPrefix n z.1.1)
  let V := CutVolume.mk (digitRootBox B D n) c
  let U := CutVolume.mk (digitRootBox B (sampleDigits z.1) n) cut
  let K := retainedGridReportCore (B := B) D n lineCap trailCap incompleteCap expansion c
  let bits := z.2.1
  let w := sharedFairProfile V rank hr (z.1.2.1,bits)
  let mark := sampleMark z.1
  let ω := sampleMatching z.1
  let η := profileEnvironment V.sites w.1
  let core := finiteMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion
    mark ω (sampleDigits z.1) cut n
  have hw : validMarkedProfile V w := fun x => hBlank x.val
  have hm (x : V.sites) : (w.1 x).1 = mark x.val := rfl
  have hcore : K (fun x => (w.1 x).1) (observedActiveBits V w) = core :=
    retainedGridReportCore_onNormalizedAtom lineCap trailCap incompleteCap expansion z.1.1 n Q cut hQ
      (z.1.2.1,bits) rank hr
  have hc : core ⊆ U.sites := by
    intro x hx
    let D := sampleDigits z.1
    let F := finiteMarkedGridBase (B := B) lineCap trailCap incompleteCap expansion mark ω D cut n
    have hk := (mem_retainedCore_of_uniqueCell U ω mark _ (rootedRetainedGridCorners_subset D n F)
      _ x (rootedRetainedGridCorners_unique (B := B) D n F x)).mp hx
    obtain ⟨_,hc,L,k,he,_⟩ := hk
    have hs : L.site (gridCellCorner B (gridCellIndex B x)) k ∈ U.sites :=
      rootedRetainedGridCorners_subset D n F _ hc (L.site_mem_cell _ k)
    exact he ▸ hs
  have hbox : V.sites = U.sites := digitRootBox_extendDigitPrefix n z.1.1
  have hω (x : Site d) (hx : x ∈ U.sites) : η x = ω x :=
    sharedFairProfile_matching V rank hr (z.1.2.1,bits) x (hbox.symm ▸ hx)
  change finiteCanonicalScoreWith (selectCore := K) readout
    (fun o => finiteGraphCylinder V ports o ∈ C ∧
      V.cut (physicalBond a) = true ∧ V.cut (physicalBond other) = true)
    a other f depth (fun r path => g ((r.map (finiteGraphCylinder V ports)).getD [])
      (some (.inr a) :: path)) w z.2.2 =
    physicalBoxScoreWith readout U ω (sharedPhysicalPathSigns U ω rank hr bits) core mark
      ports C a other f depth g z.2.2
  rw [finiteCanonicalScoreWith_eq_physicalBoxScoreWith readout V K w hw mark hm,
    hcore,sharedFairProfile_pathSigns]
  have hV : V = CutVolume.mk U.sites c := congrArg (fun box => CutVolume.mk box c) hbox
  change physicalBoxScoreWith readout V η (sharedPhysicalPathSigns V η rank hr bits) core mark
    ports C a other f depth g z.2.2 = _
  rw [hV]
  exact physicalBoxScoreWith_normalized readout U.sites Q hQ cut η ω hω core hc mark
    rank hr bits ports C a other f depth g ha ho hports z.2.2

end LorentzMirror.Homogenization
