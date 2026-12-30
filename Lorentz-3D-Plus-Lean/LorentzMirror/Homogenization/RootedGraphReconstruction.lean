import LorentzMirror.Homogenization.RootedInfiniteScore

open MeasureTheory Set
open scoped Classical

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]

/-- The entire exposed physical graph is recorded by its named ports. -/
abbrev RootedGraphReport (d : ℕ) := State d → RootedGraphReadout d

local instance reconstructionReadoutSpace : MeasurableSpace (RootedGraphReadout d) := ⊤
local instance reconstructionReadoutSingleton : MeasurableSingletonClass (RootedGraphReadout d) :=
  ⟨fun _ => trivial⟩
local instance reconstructionOptionSpace : MeasurableSpace (Option (Port d)) := ⊤
local instance reconstructionOptionSingleton : MeasurableSingletonClass (Option (Port d)) :=
  ⟨fun _ => trivial⟩

noncomputable def rootedGraphReport (lineCap trailCap incompleteCap expansion : ℝ)
    (rank : State d → ℕ) (z : RootedSignedSample b d) : RootedGraphReport d :=
  rootedGraphAt (B := B) lineCap trailCap incompleteCap expansion rank z

theorem measurable_rootedGraphReport (lineCap trailCap incompleteCap expansion : ℝ)
    (rank : State d → ℕ) :
    Measurable (rootedGraphReport (B := B) (b := b) lineCap trailCap incompleteCap expansion rank) :=
  measurable_pi_iff.mpr fun a => measurable_rootedGraphAt (B := B) (b := b)
    lineCap trailCap incompleteCap expansion rank a

/-- Core sites are exactly the sites with a hidden pairing report. -/
def reportedCore (g : RootedGraphReport d) : Set (Site d) :=
  {x | ∃ p, (g (x,p)).2.2.2.2 = none}

/-- Decode the matching wherever all its partners were revealed.
The default matching is only used at hidden or invalid report sites. -/
noncomputable def reportedMatching (g : RootedGraphReport d) : Environment d :=
  fun x => if h : ∃ m : Matching d, ∀ p, (g (x,p)).2.2.2.2 = some (m p)
    then Classical.choose h else Matching.straight d

/-- Every physical bond has its flag encoded at either of its half
ports. The value on nonphysical pairs is irrelevant to the graph. -/
noncomputable def reportedCuts (g : RootedGraphReport d) (e : PhysicalBond d) : Bool :=
  if h : ∃ a, physicalBond a = e then (g (Classical.choose h)).1 else false

theorem measurableSet_reportedCore (x : Site d) :
    MeasurableSet {g : RootedGraphReport d | x ∈ reportedCore g} := by
  have he : {g : RootedGraphReport d | x ∈ reportedCore g} =
      ⋃ p : Port d, {g | (g (x,p)).2.2.2.2 = none} := by
    ext g
    simp [reportedCore]
  rw [he]
  exact MeasurableSet.iUnion fun p =>
    ((measurable_of_countable (fun r : RootedGraphReadout d => r.2.2.2.2)).comp
      (measurable_pi_apply (x,p))) (measurableSet_singleton none)

theorem measurable_reportedCuts : Measurable (reportedCuts : RootedGraphReport d → _) := by
  apply measurable_pi_iff.mpr
  intro e
  unfold reportedCuts
  split
  · exact (measurable_of_countable (fun r : RootedGraphReadout d => r.1)).comp (measurable_pi_apply _)
  · exact measurable_const

private theorem measurableSet_reportedMatchingCompatible (x : Site d) (m : Matching d) :
    MeasurableSet {g : RootedGraphReport d | ∀ p, (g (x,p)).2.2.2.2 = some (m p)} := by
  have he : {g : RootedGraphReport d | ∀ p, (g (x,p)).2.2.2.2 = some (m p)} =
      ⋂ p : Port d, {g | (g (x,p)).2.2.2.2 = some (m p)} := by
    ext g
    simp
  rw [he]
  exact MeasurableSet.iInter fun p =>
    ((measurable_of_countable (fun r : RootedGraphReadout d => r.2.2.2.2)).comp
      (measurable_pi_apply (x,p))) (measurableSet_singleton _)

theorem measurable_reportedMatching : Measurable (reportedMatching : RootedGraphReport d → _) := by
  apply measurable_pi_iff.mpr
  intro x
  apply measurable_to_countable'
  intro m
  let good (g : RootedGraphReport d) (v : Matching d) := ∀ p, (g (x,p)).2.2.2.2 = some (v p)
  have hu (g : RootedGraphReport d) (u v : Matching d) (hu : good g u) (hv : good g v) : u = v := by
    apply Subtype.ext
    funext p
    exact Option.some.inj ((hu p).symm.trans (hv p))
  have he : {g : RootedGraphReport d | reportedMatching g x = m} =
      {g | good g m} ∪ ({g | ∃ v, good g v}ᶜ ∩ {g | Matching.straight d = m}) := by
    ext g
    change reportedMatching g x = m ↔ good g m ∨
      (¬(∃ v, good g v) ∧ Matching.straight d = m)
    unfold reportedMatching
    change (if h : ∃ v, good g v then Classical.choose h else Matching.straight d) = m ↔
      good g m ∨ (¬(∃ v, good g v) ∧ Matching.straight d = m)
    by_cases h : ∃ v, good g v
    · rw [dite_eq_left h]
      simp only [h,not_true_eq_false,false_and,or_false]
      exact ⟨fun he => he ▸ Classical.choose_spec h,fun hm => hu g _ m (Classical.choose_spec h) hm⟩
    · rw [dite_eq_right h]
      simp only [h,not_false_eq_true,true_and]
      exact ⟨Or.inr,fun hh => hh.elim (fun hm => (h ⟨m,hm⟩).elim) id⟩
  change MeasurableSet {g : RootedGraphReport d | reportedMatching g x = m}
  rw [he]
  have hExists : MeasurableSet {g : RootedGraphReport d | ∃ v, good g v} := by
    have hj : {g : RootedGraphReport d | ∃ v, good g v} =
        ⋃ v : Matching d, {g | good g v} := by ext g; simp
    rw [hj]
    exact MeasurableSet.iUnion (measurableSet_reportedMatchingCompatible x)
  exact (measurableSet_reportedMatchingCompatible x m).union
    (hExists.compl.inter (MeasurableSet.const _))

variable (lineCap trailCap incompleteCap expansion : ℝ) (rank : State d → ℕ)
local notation "K" => rootedInfiniteCore (B := B) lineCap trailCap incompleteCap expansion
local notation "report" => rootedGraphReport (B := B) lineCap trailCap incompleteCap expansion rank

theorem reportedCore_eq_rootedInfiniteCore (z : RootedSignedSample b d) (p : Port d) :
    reportedCore (report z) = K z := by
  ext x
  change (∃ q, infiniteGridKnown (sampleMatching z.1) (K z) (x,q) = none) ↔ x ∈ K z
  by_cases hx : x ∈ K z
  · exact ⟨fun _ => hx,fun _ => ⟨p,by simp [infiniteGridKnown,hx]⟩⟩
  · simp [infiniteGridKnown,hx]

theorem reportedMatching_eq_outside_core (z : RootedSignedSample b d) {x : Site d}
    (hx : x ∉ K z) : reportedMatching (report z) x = sampleMatching z.1 x := by
  have h : ∃ m : Matching d, ∀ p, (report z (x,p)).2.2.2.2 = some (m p) :=
    ⟨sampleMatching z.1 x,fun p => by simp [rootedGraphReport,rootedGraphAt,infiniteGridKnown,hx]⟩
  unfold reportedMatching
  rw [dite_eq_left h]
  apply Subtype.ext
  funext p
  have hp := Classical.choose_spec h p
  change infiniteGridKnown (sampleMatching z.1) (K z) (x,p) = _ at hp
  simpa [infiniteGridKnown,hx] using hp.symm

theorem reportedCuts_eq_physical (z : RootedSignedSample b d) (a : State d) :
    reportedCuts (report z) (physicalBond a) = sampleCut z.1 (physicalBond a) := by
  unfold reportedCuts
  have h : ∃ q, physicalBond q = physicalBond a := ⟨a,rfl⟩
  rw [dite_eq_left h]
  exact congrArg (sampleCut z.1) (Classical.choose_spec h)

/-- The actual named first-return readout is determined by the
exposed graph, without hidden pairings at core vertices. -/
theorem namedReturn_eq_report (z : RootedSignedSample b d) (p : Port d)
    (a : PhysicalDart d) :
    namedReturn (reportedMatching (report z)) (reportedCuts (report z)) (reportedCore (report z)) a =
      namedReturn (sampleMatching z.1) (sampleCut z.1) (K z) a := by
  rw [reportedCore_eq_rootedInfiniteCore lineCap trailCap incompleteCap expansion rank z p]
  have ht : namedTurn (reportedMatching (report z)) (K z) = namedTurn (sampleMatching z.1) (K z) := by
    funext e
    cases e with
    | inl q =>
      by_cases h : q.1 ∈ K z
      · simp [namedTurn,h]
      · simp [namedTurn,h,reportedMatching_eq_outside_core lineCap trailCap incompleteCap expansion rank z h]
    | inr q => rfl
  have hc : namedCross (reportedCuts (report z)) = namedCross (sampleCut z.1) := by
    funext e
    cases e with
    | inl q =>
      simp only [namedCross,reportedCuts_eq_physical lineCap trailCap incompleteCap expansion rank z q]
    | inr q => rfl
  have hs : namedStep (reportedMatching (report z)) (reportedCuts (report z)) (K z) =
      namedStep (sampleMatching z.1) (sampleCut z.1) (K z) := by
    unfold namedStep
    rw [ht,hc]
  unfold namedReturn
  simp only [hs,ht]

/-- The uniform outgoing chart decoded from only the complete
exposed signed graph report. -/
noncomputable def reportedWalkChart (g : RootedGraphReport d) : PortWalkChart d where
  outgoing x := Finset.univ.filter fun p =>
    x ∈ reportedCore g ∧ (g (x,p)).2.2.1 = true ∧ (g (x,p)).2.2.2.1 = true
  jumpEnd a := ((namedReturn (reportedMatching g) (reportedCuts g) (reportedCore g)
    (.inl a)).map Prod.snd).getD (.inl a)

theorem reportedWalkChart_eq_rootedInfiniteChart (z : RootedSignedSample b d) (p : Port d) :
    reportedWalkChart (report z) =
      rootedInfiniteChart (B := B) lineCap trailCap incompleteCap expansion rank z := by
  have hreturn (a : State d) := namedReturn_eq_report (B := B) lineCap trailCap
    incompleteCap expansion rank z p (.inl a)
  unfold reportedWalkChart rootedInfiniteChart infinitePhysicalPortWalkChart
  congr
  · funext x
    ext q
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    rw [reportedCore_eq_rootedInfiniteCore (B := B) lineCap trailCap incompleteCap expansion rank z p]
    simp only [rootedGraphReport,rootedGraphAt,decide_eq_true_eq]
    tauto
  · funext a
    rw [hreturn]

/-- Both the outgoing chart and the initial head of a cut source are
functions of the full graph report. -/
noncomputable def reportedSourceHead (g : RootedGraphReport d) (a : State d) : PhysicalDart d :=
  ((namedReturn (reportedMatching g) (reportedCuts g) (reportedCore g) (.inr a)).map
    Prod.snd).getD (.inr a)

theorem reportedSourceHead_eq_rootedSourceHead (z : RootedSignedSample b d) (a : State d) :
    reportedSourceHead (report z) a =
      ((namedReturn (sampleMatching z.1) (sampleCut z.1) (K z) (.inr a)).map
        Prod.snd).getD (.inr a) := by
  unfold reportedSourceHead
  rw [namedReturn_eq_report (B := B) lineCap trailCap incompleteCap expansion rank z a.2 (.inr a)]

local instance reconstructionDartSpace : MeasurableSpace (PhysicalDart d) := ⊤
local instance reconstructionDartSingleton : MeasurableSingletonClass (PhysicalDart d) :=
  ⟨fun _ => trivial⟩
local instance reconstructionReturnSpace : MeasurableSpace (Option (ℕ × PhysicalDart d)) := ⊤
local instance reconstructionPortSetSpace : MeasurableSpace (Finset (Port d)) := ⊤
local instance reconstructionPortSetSingleton : MeasurableSingletonClass (Finset (Port d)) :=
  ⟨fun _ => trivial⟩

private theorem measurable_reportedReturn (a : PhysicalDart d) :
    Measurable (fun g : RootedGraphReport d =>
      namedReturn (reportedMatching g) (reportedCuts g) (reportedCore g) a) :=
  measurable_namedReturn measurable_reportedMatching measurable_reportedCuts
    measurableSet_reportedCore measurable_const

theorem measurable_reportedSourceHead (a : State d) :
    Measurable (fun g : RootedGraphReport d => reportedSourceHead g a) :=
  (measurable_of_countable (fun q : Option (ℕ × PhysicalDart d) =>
    (q.map Prod.snd).getD (.inr a))).comp (measurable_reportedReturn (.inr a))

private theorem measurable_reportedChartOutgoing (x : Site d) :
    Measurable (fun g : RootedGraphReport d => (reportedWalkChart g).outgoing x) := by
  let P (g : RootedGraphReport d) (p : Port d) :=
    x ∈ reportedCore g ∧ (g (x,p)).2.2.1 = true ∧ (g (x,p)).2.2.2.1 = true
  have hm := measurable_filter_observations Finset.univ P (by
    intro p _
    exact (measurableSet_reportedCore x).inter
      ((((measurable_of_countable (fun r : RootedGraphReadout d => r.2.2.1)).comp
        (measurable_pi_apply (x,p))) (measurableSet_singleton true)).inter
        (((measurable_of_countable (fun r : RootedGraphReadout d => r.2.2.2.1)).comp
          (measurable_pi_apply (x,p))) (measurableSet_singleton true))))
  convert hm using 1
  funext g
  ext p
  simp [P, reportedWalkChart]

theorem measurable_reportedChartJumpEnd (a : State d) :
    Measurable (fun g : RootedGraphReport d => (reportedWalkChart g).jumpEnd a) :=
  (measurable_of_countable (fun q : Option (ℕ × PhysicalDart d) =>
    (q.map Prod.snd).getD (.inl a))).comp (measurable_reportedReturn (.inl a))

private theorem measurable_reportedNextHead :
    Measurable (fun z : RootedGraphReport d × (PhysicalDart d × PortCoin d) =>
      (reportedWalkChart z.1).nextHead z.2.1 z.2.2) := by
  apply measurable_from_prod_countable_left
  rintro ⟨a,coin⟩
  cases a with
  | inr t => exact measurable_const
  | inl a =>
    let F (z : RootedGraphReport d × Finset (Port d)) :=
      match selectPhysicalPort z.2 coin with
      | none => (.inl a : PhysicalDart d)
      | some p => (reportedWalkChart z.1).jumpEnd (a.1,p)
    have hF : Measurable F := by
      apply measurable_from_prod_countable_left
      intro S
      change Measurable (fun g : RootedGraphReport d => match selectPhysicalPort S coin with
        | none => (.inl a : PhysicalDart d)
        | some p => (reportedWalkChart g).jumpEnd (a.1,p))
      cases selectPhysicalPort S coin
      · exact measurable_const
      · exact measurable_reportedChartJumpEnd _
    exact hF.comp (measurable_id.prodMk (measurable_reportedChartOutgoing a.1))

private theorem measurable_reportedHeadAt
    (a : RootedGraphReport d → PhysicalDart d) (ha : Measurable a) (n : ℕ) :
    Measurable (fun z : RootedGraphReport d × (ℕ → PortCoin d) =>
      (reportedWalkChart z.1).headAt (a z.1) z.2 n) := by
  induction n with
  | zero => exact ha.comp measurable_fst
  | succ n ih =>
    exact measurable_reportedNextHead.comp
      (measurable_fst.prodMk (ih.prodMk ((measurable_pi_apply n).comp measurable_snd)))

/-- The full uniform-walk mean is a measurable function of the graph
alone. The kernel integrates one independent physical coin tape. -/
noncomputable def reportedWalkMean (a : State d) (f : State d → ℂ)
    (g : RootedGraphReport d) : ℂ :=
  ∫ tape, chartExitPayoff (reportedWalkChart g) (reportedSourceHead g a) f tape ∂walkCoinLaw d

/-- Measurability of the physical walk mean from a measurable choice of
initial head, including a fixed retained vertex in its named port frame. -/
theorem measurable_reportedWalkMean_from
    (a : RootedGraphReport d → PhysicalDart d) (ha : Measurable a) (f : State d → ℂ) :
    Measurable (fun g : RootedGraphReport d =>
      ∫ tape, chartExitPayoff (reportedWalkChart g) (a g) f tape ∂walkCoinLaw d) := by
  let F (n : ℕ) (z : RootedGraphReport d × (ℕ → PortCoin d)) :=
    chartExitPrefix (reportedWalkChart z.1) (a z.1) f n z.2
  let H (z : RootedGraphReport d × (ℕ → PortCoin d)) :=
    chartExitPayoff (reportedWalkChart z.1) (a z.1) f z.2
  have hF (n : ℕ) : Measurable (F n) :=
    (measurable_of_countable (Sum.elim (fun _ => 0) f)).comp (measurable_reportedHeadAt a ha n)
  have hH : Measurable H := measurable_of_tendsto_metrizable (f := F) hF
    (tendsto_pi_nhds.mpr fun z => tendsto_nhds_of_eventually_eq
      (chartExitPrefix_eventually_eq (reportedWalkChart z.1) (a z.1) f z.2))
  exact hH.stronglyMeasurable.integral_prod_right.measurable

theorem measurable_reportedWalkMean (a : State d) (f : State d → ℂ) :
    Measurable (reportedWalkMean a f) :=
  measurable_reportedWalkMean_from (fun g => reportedSourceHead g a)
    (measurable_reportedSourceHead a) f

end LorentzMirror.Homogenization
