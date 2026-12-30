import LorentzMirror.Homogenization.RootedInfiniteChartMeasurable
import LorentzMirror.Homogenization.RootedScoreSample
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Set Filter
open scoped Classical Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments

variable {d b B : ℕ} [NeZero b] [NeZero B]

abbrev RootedScorePoint (b d : ℕ) := RootedGridSample b d × ScoreCoins d
abbrev RootedGraphReadout (d : ℕ) := Bool × Bool × Bool × Bool × Option (Port d)

def scoreSigned (z : RootedScorePoint b d) : RootedSignedSample b d := (z.1,z.2.1)

theorem measurable_scoreSigned : Measurable (scoreSigned : RootedScorePoint b d → RootedSignedSample b d) :=
  measurable_fst.prodMk (measurable_fst.comp measurable_snd)

local instance : MeasurableSpace (PhysicalDart d) := ⊤
local instance : MeasurableSingletonClass (PhysicalDart d) := ⟨fun _ => trivial⟩
local instance : MeasurableSpace (Option (ℕ × PhysicalDart d)) := ⊤
local instance : MeasurableSpace (Option (PhysicalDart d)) := ⊤
local instance : MeasurableSingletonClass (Option (PhysicalDart d)) := ⟨fun _ => trivial⟩
local instance : MeasurableSpace (Option (ℕ × State d)) := ⊤
local instance : MeasurableSpace (RootedGraphReadout d) := ⊤
local instance {X : Type*} : MeasurableSpace (List X) := ⊤
local instance {X : Type*} : MeasurableSingletonClass (List X) := ⟨fun _ => trivial⟩

variable (lineCap trailCap incompleteCap expansion : ℝ) (rank : State d → ℕ)

local notation "K" => rootedInfiniteCore (B := B) lineCap trailCap incompleteCap expansion
local notation "A" => rootedInfiniteChart (B := B) lineCap trailCap incompleteCap expansion rank

/-- A named port records the mark, activity, orientation, and precisely
the exposed pairing outside the retained mask. -/
noncomputable def rootedGraphAt (z : RootedSignedSample b d) (a : State d) : RootedGraphReadout d :=
  let active := Active (sampleMatching z.1) (infiniteKept (sampleCut z.1)) a
  (sampleCut z.1 (physicalBond a), sampleMark z.1 a.1, decide active,
    decide (active ∧ hasOutgoingPathWitness rank a z),
    infiniteGridKnown (sampleMatching z.1) (K z) a)

theorem measurable_rootedGraphAt (a : State d) :
    Measurable (fun z : RootedSignedSample b d => rootedGraphAt (B := B)
      lineCap trailCap incompleteCap expansion rank z a) := by
  let Z := RootedSignedSample b d
  have hA : MeasurableSet {z : Z | Active (sampleMatching z.1) (infiniteKept (sampleCut z.1)) a} :=
    measurable_fst (measurableSet_sampleInfiniteActive a)
  have hS := measurableSet_hasOutgoingPathWitness (b := b) rank a
  have hK : MeasurableSet {z : Z | a.1 ∈ K z} :=
    measurable_fst (measurableSet_infiniteMarkedGridCore (B := B)
      lineCap trailCap incompleteCap expansion a.1)
  have hP : Measurable (fun z : Z => (sampleMatching z.1 a.1) a.2) :=
    (measurable_of_countable (fun m : Matching d => m a.2)).comp
      ((measurable_pi_apply a.1).comp (measurable_sampleMatching.comp measurable_fst))
  let _ : MeasurableSpace (Option (Port d)) := ⊤
  let _ : MeasurableSingletonClass (Option (Port d)) := ⟨fun _ => trivial⟩
  let act (z : Z) : Bool := if z ∈ {z : Z |
    Active (sampleMatching z.1) (infiniteKept (sampleCut z.1)) a} then true else false
  let dir (z : Z) : Bool := if z ∈ {z : Z |
    Active (sampleMatching z.1) (infiniteKept (sampleCut z.1)) a} ∩
    {z : Z | hasOutgoingPathWitness rank a z} then true else false
  let pairing (z : Z) : Option (Port d) :=
    if a.1 ∈ K z then none else some (sampleMatching z.1 a.1 a.2)
  have hact : Measurable act := measurable_const.ite hA measurable_const
  have hdir : Measurable dir := measurable_const.ite (hA.inter hS) measurable_const
  have hpair : Measurable pairing :=
    measurable_const.ite hK ((measurable_of_countable some).comp hP)
  apply measurable_to_countable'
  rintro ⟨c,m,ac,dr,pa⟩
  have he : (fun z : Z => rootedGraphAt (B := B) lineCap trailCap incompleteCap expansion rank z a) ⁻¹'
      {⟨c,m,ac,dr,pa⟩} =
      {z : Z | sampleCut z.1 (physicalBond a) = c} ∩ {z | sampleMark z.1 a.1 = m} ∩ {z | act z = ac} ∩ {z | dir z = dr} ∩
      {z | pairing z = pa} := by
    ext z
    by_cases hA' : Active (sampleMatching z.1) (infiniteKept (sampleCut z.1)) a <;>
      by_cases hS' : hasOutgoingPathWitness rank a z <;>
      simp [rootedGraphAt,act,dir,pairing,infiniteGridKnown,hA',hS',Prod.mk.injEq] <;> tauto
  rw [he]
  have hcut : Measurable (fun z : Z => sampleCut z.1 (physicalBond a)) :=
    (measurable_pi_apply (physicalBond a)).comp (measurable_sampleCut.comp measurable_fst)
  exact ((((hcut (measurableSet_singleton c)).inter
    (((measurable_sampleMark a.1).comp measurable_fst) (measurableSet_singleton m))).inter
    (hact (measurableSet_singleton ac))).inter (hdir (measurableSet_singleton dr))).inter
      (hpair (measurableSet_singleton pa))

/-- The graph cylinder observed at a finite list of named ports. -/
noncomputable def rootedGraphCylinder (ports : List (State d)) (z : RootedSignedSample b d) :
    List (RootedGraphReadout d) :=
  ports.map (rootedGraphAt (B := B) lineCap trailCap incompleteCap expansion rank z)

theorem measurable_rootedGraphCylinder (ports : List (State d)) :
    Measurable (rootedGraphCylinder (b := b) (B := B) lineCap trailCap incompleteCap expansion rank ports) := by
  induction ports with
  | nil => exact measurable_const
  | cons a rest ih =>
    exact (measurable_of_countable (fun q : RootedGraphReadout d × List (RootedGraphReadout d) =>
      q.1 :: q.2)).comp ((measurable_rootedGraphAt (b := b) (B := B)
        lineCap trailCap incompleteCap expansion rank a).prodMk ih)

/-- The real infinite scalar used by (18), localized to a named graph
cylinder and a prescribed pair of genuine outgoing cut sources. Their
interior halves point inward, opposite to the terminal departures. -/
noncomputable def rootedInfiniteScoreWith
    (readout : PortWalkChart d → PhysicalDart d → (State d → ℂ) → (ℕ → PortCoin d) → ℂ)
    (ports : List (State d))
    (C : Set (List (RootedGraphReadout d))) (a other : State d)
    (f : State d → ℂ) (depth : ℕ)
    (g : List (RootedGraphReadout d) → List (Option (PhysicalDart d)) → ℂ)
    (z : RootedScorePoint b d) : ℝ :=
  let s := scoreSigned z
  let c := rootedGraphCylinder (B := B) lineCap trailCap incompleteCap expansion rank ports s
  let cut := sampleCut s.1
  let ω := sampleMatching s.1
  let start (a : State d) := ((namedReturn ω cut (K s) (.inr a)).map Prod.snd).getD (.inr a)
  let W (a : State d) := ((terminalReadout ω (infiniteKept cut) (reverseState a)).map (f ∘ Prod.snd)).getD 0
  let test := g c ((List.range (depth+1)).map
    (rootedAssignedTrace (B := B) lineCap trailCap incompleteCap expansion s a))
  if c ∈ C ∧ cut (physicalBond a) = true ∧ cut (physicalBond other) = true ∧
      ¬ hasOutgoingPathWitness rank a s ∧ ¬ hasOutgoingPathWitness rank other s then
    exitScore (W a) (W other) test
      (readout (A s) (start a) f z.2.2.1)
      (readout (A s) (start other) f z.2.2.2)
  else 0


/-- The outgoing walk payoffs are truncated at a fixed common depth. -/
noncomputable def rootedInfiniteScore (ports : List (State d))
    (C : Set (List (RootedGraphReadout d))) (a other : State d)
    (f : State d → ℂ) (depth : ℕ)
    (g : List (RootedGraphReadout d) → List (Option (PhysicalDart d)) → ℂ)
    (M : ℕ) (z : RootedScorePoint b d) : ℝ :=
  rootedInfiniteScoreWith (B := B) lineCap trailCap incompleteCap expansion rank
    (fun chart start f => chartExitPrefix chart start f M) ports C a other f depth g z

/-- The outgoing walk factors use the full stopped payoffs. -/
noncomputable def rootedInfiniteFullScore (ports : List (State d))
    (C : Set (List (RootedGraphReadout d))) (a other : State d)
    (f : State d → ℂ) (depth : ℕ)
    (g : List (RootedGraphReadout d) → List (Option (PhysicalDart d)) → ℂ)
    (z : RootedScorePoint b d) : ℝ :=
  rootedInfiniteScoreWith (B := B) lineCap trailCap incompleteCap expansion rank
    chartExitPayoff ports C a other f depth g z

/-- The concrete infinite scalar cylinder is measurable on the full
rooted marked, cut, sign, and two-walk product sample. -/
theorem measurable_rootedInfiniteScore (ports : List (State d))
    (C : Set (List (RootedGraphReadout d))) (a other : State d)
    (f : State d → ℂ) (depth : ℕ)
    (g : List (RootedGraphReadout d) → List (Option (PhysicalDart d)) → ℂ)
    (M : ℕ) :
    Measurable (rootedInfiniteScore (b := b) (B := B) lineCap trailCap incompleteCap expansion
      rank ports C a other f depth g M) := by
  let Z := RootedScorePoint b d
  let s : Z → RootedSignedSample b d := scoreSigned
  let c (z : Z) := rootedGraphCylinder (B := B) lineCap trailCap incompleteCap expansion rank ports (s z)
  let cut (z : Z) := sampleCut (s z).1
  let ω (z : Z) := sampleMatching (s z).1
  let start (a : State d) (z : Z) := ((namedReturn (ω z) (cut z) (K (s z))
    (.inr a)).map Prod.snd).getD (.inr a)
  let W (a : State d) (z : Z) :=
    ((terminalReadout (ω z) (infiniteKept (cut z)) (reverseState a)).map (f ∘ Prod.snd)).getD 0
  let test (z : Z) := g (c z) ((List.range (depth+1)).map (rootedAssignedTrace (B := B)
    lineCap trailCap incompleteCap expansion (s z) a))
  let coins₁ (z : Z) := z.2.2.1
  let coins₂ (z : Z) := z.2.2.2
  have hs : Measurable s := measurable_scoreSigned
  have hc : Measurable c := (measurable_rootedGraphCylinder (b := b) (B := B) lineCap trailCap incompleteCap
    expansion rank ports).comp hs
  have hcut : Measurable cut := measurable_sampleCut.comp (measurable_fst.comp hs)
  have hω : Measurable ω := measurable_sampleMatching.comp (measurable_fst.comp hs)
  have hstart (q : State d) : Measurable (start q) :=
    (measurable_of_countable (fun o : Option (ℕ × PhysicalDart d) =>
      (o.map Prod.snd).getD (.inr q))).comp
      ((measurable_rootedInfiniteReturn (B := B) lineCap trailCap incompleteCap expansion (.inr q)).comp hs)
  have hW (q : State d) : Measurable (W q) :=
    (measurable_of_countable (fun o : Option (ℕ × State d) => (o.map (f ∘ Prod.snd)).getD 0)).comp
      ((measurable_infiniteTerminalReadout (reverseState q)).comp (hω.prodMk hcut))
  have hTrace (ns : List ℕ) : Measurable (fun z : Z => ns.map
      (rootedAssignedTrace (B := B) lineCap trailCap incompleteCap expansion (s z) a)) := by
    induction ns with
    | nil => exact measurable_const
    | cons n tail ih =>
      exact (measurable_of_countable (fun p : Option (PhysicalDart d) × List (Option (PhysicalDart d)) =>
        p.1 :: p.2)).comp (((measurable_rootedAssignedTrace (B := B)
          lineCap trailCap incompleteCap expansion a n).comp hs).prodMk ih)
  have hTest : Measurable test :=
    (measurable_of_countable (fun p : List (RootedGraphReadout d) × List (Option (PhysicalDart d)) =>
      g p.1 p.2)).comp (hc.prodMk (hTrace _))
  have hWalk₁ := measurable_rootedInfiniteExitPrefix (B := B)
    lineCap trailCap incompleteCap expansion rank f M s hs (start a) (hstart a)
    coins₁ (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have hWalk₂ := measurable_rootedInfiniteExitPrefix (B := B)
    lineCap trailCap incompleteCap expansion rank f M s hs (start other) (hstart other)
    coins₂ (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hcond : MeasurableSet {z : Z | c z ∈ C ∧ cut z (physicalBond a) = true ∧
      cut z (physicalBond other) = true ∧ ¬ hasOutgoingPathWitness rank a (s z) ∧
      ¬ hasOutgoingPathWitness rank other (s z)} :=
    (hc (show MeasurableSet C from trivial)).inter
      ((((measurable_pi_apply (physicalBond a)).comp hcut) (measurableSet_singleton true)).inter
        ((((measurable_pi_apply (physicalBond other)).comp hcut) (measurableSet_singleton true)).inter
          ((hs (measurableSet_hasOutgoingPathWitness rank a).compl).inter
            (hs (measurableSet_hasOutgoingPathWitness rank other).compl))))
  have hScore : Measurable (fun z : Z => exitScore (W a z) (W other z) (test z)
      (chartExitPrefix (A (s z)) (start a z) f M (coins₁ z))
      (chartExitPrefix (A (s z)) (start other z) f M (coins₂ z))) := by
    unfold exitScore payoffPair
    fun_prop
  exact hScore.ite hcond measurable_const


/-- On every joint sample the truncated infinite score eventually equals
the full stopped score, with the same true endpoint and prefix factors. -/
theorem rootedInfiniteScore_eventually_eq_full (ports : List (State d))
    (C : Set (List (RootedGraphReadout d))) (a other : State d)
    (f : State d → ℂ) (depth : ℕ)
    (g : List (RootedGraphReadout d) → List (Option (PhysicalDart d)) → ℂ)
    (z : RootedScorePoint b d) :
    ∀ᶠ M in atTop, rootedInfiniteScore (B := B) lineCap trailCap incompleteCap expansion
      rank ports C a other f depth g M z =
      rootedInfiniteFullScore (B := B) lineCap trailCap incompleteCap expansion rank
        ports C a other f depth g z := by
  let s := scoreSigned z
  let start (a : State d) := ((namedReturn (sampleMatching s.1) (sampleCut s.1) (K s)
    (.inr a)).map Prod.snd).getD (.inr a)
  filter_upwards [chartExitPrefix_eventually_eq (A s) (start a) f z.2.2.1,
    chartExitPrefix_eventually_eq (A s) (start other) f z.2.2.2] with M h₁ h₂
  simp only [rootedInfiniteScore,rootedInfiniteFullScore,rootedInfiniteScoreWith]
  change (if _ then exitScore _ _ _ (chartExitPrefix (A s) (start a) f M z.2.2.1)
    (chartExitPrefix (A s) (start other) f M z.2.2.2) else 0) = _
  rw [h₁,h₂]

/-- Removing the walk depth cutoff from the actual infinite scalar
integral preserves its joint rooted law and score normalization. -/
theorem rootedInfiniteScore_integral_tendsto_full_on (S : Set (RootedScorePoint b d)) (ports : List (State d))
    (C : Set (List (RootedGraphReadout d))) (a other : State d)
    (f : State d → ℂ) (depth : ℕ)
    (g : List (RootedGraphReadout d) → List (Option (PhysicalDart d)) → ℂ)
    {R : ℝ} (hR : 0 ≤ R) (hf : ∀ x, ‖f x‖ ≤ R) (hg : ∀ c p, ‖g c p‖ ≤ R)
    (p : ℝ) (rate : I) :
    let μ := ((gridDigitLaw b d).prod (markedCutSampleLaw d p rate)).prod (scoreCoinLaw d)
    let μ := μ.restrict S
    Tendsto (fun M => ∫ z, rootedInfiniteScore (B := B) lineCap trailCap incompleteCap
      expansion rank ports C a other f depth g M z ∂μ) atTop
      (𝓝 (∫ z, rootedInfiniteFullScore (B := B) lineCap trailCap incompleteCap
        expansion rank ports C a other f depth g z ∂μ)) := by
  let _ : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let _ : IsProbabilityMeasure (scoreCoinLaw d) := by unfold scoreCoinLaw; infer_instance
  intro μ
  change Tendsto _ atTop _
  apply tendsto_integral_of_dominated_convergence (fun _ => 7 * R^2)
  · intro M
    exact (measurable_rootedInfiniteScore (b := b) (B := B) lineCap trailCap incompleteCap
      expansion rank ports C a other f depth g M).aestronglyMeasurable
  · exact integrable_const _
  · intro M
    refine ae_of_all _ fun z => ?_
    simp only [rootedInfiniteScore,rootedInfiniteScoreWith]
    split
    · apply exitScore_abs_le
      · cases terminalReadout _ _ _ <;> simp [hf,hR]
      · cases terminalReadout _ _ _ <;> simp [hf,hR]
      · exact hg _ _
      · exact chartExitPrefix_norm_le _ _ _ hR hf _ _
      · exact chartExitPrefix_norm_le _ _ _ hR hf _ _
    · simp [pow_nonneg hR]
  · exact ae_of_all _ fun z => tendsto_nhds_of_eventually_eq
      (rootedInfiniteScore_eventually_eq_full (B := B) lineCap trailCap incompleteCap
        expansion rank ports C a other f depth g z)


/-- Removing the walk depth cutoff from the actual infinite scalar
integral preserves its joint rooted law and score normalization. -/
theorem rootedInfiniteScore_integral_tendsto_full (ports : List (State d))
    (C : Set (List (RootedGraphReadout d))) (a other : State d)
    (f : State d → ℂ) (depth : ℕ)
    (g : List (RootedGraphReadout d) → List (Option (PhysicalDart d)) → ℂ)
    {R : ℝ} (hR : 0 ≤ R) (hf : ∀ x, ‖f x‖ ≤ R) (hg : ∀ c p, ‖g c p‖ ≤ R)
    (p : ℝ) (rate : I) :
    let μ := ((gridDigitLaw b d).prod (markedCutSampleLaw d p rate)).prod (scoreCoinLaw d)
    Tendsto (fun M => ∫ z, rootedInfiniteScore (B := B) lineCap trailCap incompleteCap
      expansion rank ports C a other f depth g M z ∂μ) atTop
      (𝓝 (∫ z, rootedInfiniteFullScore (B := B) lineCap trailCap incompleteCap
        expansion rank ports C a other f depth g z ∂μ)) := by
  simpa using rootedInfiniteScore_integral_tendsto_full_on (B := B) lineCap trailCap
    incompleteCap expansion rank Set.univ ports C a other f depth g hR hf hg p rate

end LorentzMirror.Homogenization
