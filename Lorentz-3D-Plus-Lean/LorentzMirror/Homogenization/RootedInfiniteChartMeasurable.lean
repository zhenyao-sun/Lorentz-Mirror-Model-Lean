import LorentzMirror.Homogenization.RootedSignsMeasurable
import LorentzMirror.Homogenization.ChartExitCutoff
import LorentzMirror.Homogenization.AssignedNextStability

open MeasureTheory Set Filter
open scoped Classical unitInterval Topology

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments

variable {d b B : ℕ} [NeZero b] [NeZero B]

local instance : MeasurableSpace (PhysicalDart d) := ⊤
local instance : MeasurableSingletonClass (PhysicalDart d) := ⟨fun _ => trivial⟩
local instance : MeasurableSpace (Option (ℕ × PhysicalDart d)) := ⊤
local instance : MeasurableSingletonClass (Option (ℕ × PhysicalDart d)) := ⟨fun _ => trivial⟩
local instance : MeasurableSpace (Finset (Port d)) := ⊤
local instance : MeasurableSingletonClass (Finset (Port d)) := ⟨fun _ => trivial⟩

variable (lineCap trailCap incompleteCap expansion : ℝ) (rank : State d → ℕ)

noncomputable def rootedInfiniteCore (z : RootedSignedSample b d) : Set (Site d) :=
  infiniteMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion (sampleMark z.1)
    (sampleMatching z.1) (sampleDigits z.1) (sampleCut z.1)

/-- The actual infinite chart, with the physically identical sign
record computed from completed path witnesses. -/
noncomputable def rootedInfiniteChart (z : RootedSignedSample b d) : PortWalkChart d :=
  infinitePhysicalPortWalkChart (sampleMatching z.1) (sampleCut z.1)
    (rootedInfiniteCore (B := B) lineCap trailCap incompleteCap expansion z)
    (fun a => decide (hasOutgoingPathWitness rank a z))

theorem rootedInfiniteChart_eq_shared (z : RootedSignedSample b d) (hr : Function.Injective rank)
    (hex : ∀ x, ∀ᶠ n in atTop, x ∈ digitRootBox B (sampleDigits z.1) n) :
    rootedInfiniteChart (B := B) lineCap trailCap incompleteCap expansion rank z =
    infinitePhysicalPortWalkChart (sampleMatching z.1) (sampleCut z.1)
      (rootedInfiniteCore (B := B) lineCap trailCap incompleteCap expansion z)
      (sharedInfiniteForward (sampleMatching z.1) (sampleCut z.1) rank z.2) := by
  unfold rootedInfiniteChart infinitePhysicalPortWalkChart
  congr 1
  funext x
  ext p
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,decide_eq_true_eq]
  refine ⟨fun h => ⟨h.1,h.2.1,?_⟩,fun h => ⟨h.1,h.2.1,?_⟩⟩
  · exact (hasOutgoingPathWitness_iff_sharedInfiniteForward rank hr (x,p) z _ hex h.2.1).mp h.2.2
  · exact (hasOutgoingPathWitness_iff_sharedInfiniteForward rank hr (x,p) z _ hex h.2.1).mpr h.2.2

theorem measurable_rootedInfiniteOutgoingPortSet (x : Site d) :
    Measurable (fun z : RootedSignedSample b d =>
      (rootedInfiniteChart (B := B) lineCap trailCap incompleteCap expansion rank z).outgoing x) := by
  let p (z : RootedSignedSample b d) (v : Port d) :=
    x ∈ rootedInfiniteCore (B := B) lineCap trailCap incompleteCap expansion z ∧
      Active (sampleMatching z.1) (infiniteKept (sampleCut z.1)) (x,v) ∧ hasOutgoingPathWitness rank (x,v) z
  have hp (v : Port d) : MeasurableSet {z | p z v} :=
    (measurable_fst (measurableSet_infiniteMarkedGridCore (B := B)
      lineCap trailCap incompleteCap expansion x)).inter
      ((measurable_fst (measurableSet_sampleInfiniteActive (x,v))).inter
        (measurableSet_hasOutgoingPathWitness rank (x,v)))
  have hm : Measurable (fun z => Finset.univ.filter (p z)) := by
    convert measurable_filter_observations Finset.univ p (fun v _ => hp v) using 1
    funext z
    ext v
    simp
  convert hm using 1
  funext z
  ext v
  simp [rootedInfiniteChart,p,mem_infinitePhysicalOutgoingPorts_iff]

/-- First-return readout on the infinite retained mask is jointly
measurable under the rooted digit, marked field, physical cuts and signs. -/
theorem measurable_rootedInfiniteReturn (a : PhysicalDart d) :
    Measurable (fun z : RootedSignedSample b d => namedReturn (sampleMatching z.1) (sampleCut z.1)
      (rootedInfiniteCore (B := B) lineCap trailCap incompleteCap expansion z) a) :=
  measurable_namedReturn (measurable_sampleMatching.comp measurable_fst)
    (measurable_sampleCut.comp measurable_fst)
    (fun x => measurable_fst (measurableSet_infiniteMarkedGridCore (B := B)
      lineCap trailCap incompleteCap expansion x))
    measurable_const

theorem measurable_rootedInfiniteJumpEnd (a : State d) :
    Measurable (fun z : RootedSignedSample b d =>
      (rootedInfiniteChart (B := B) lineCap trailCap incompleteCap expansion rank z).jumpEnd a) :=
  (measurable_of_countable (fun o : Option (ℕ × PhysicalDart d) => (o.map Prod.snd).getD (.inl a))).comp
    (measurable_rootedInfiniteReturn (B := B) lineCap trailCap incompleteCap expansion (.inl a))

private theorem measurable_rootedInfiniteNext (a : PhysicalDart d) (coin : PortCoin d) :
    Measurable (fun z : RootedSignedSample b d =>
      (rootedInfiniteChart (B := B) lineCap trailCap incompleteCap expansion rank z).nextHead a coin) := by
  let Z := RootedSignedSample b d
  let A (z : Z) := rootedInfiniteChart (B := B) lineCap trailCap incompleteCap expansion rank z
  cases a with
  | inr t => exact measurable_const
  | inl a =>
    let endAt (z : Z) (S : Finset (Port d)) : PhysicalDart d :=
      match selectPhysicalPort S coin with
      | none => .inl a
      | some p => (A z).jumpEnd (a.1,p)
    have he : Measurable (fun z : Z × Finset (Port d) => endAt z.1 z.2) := by
      apply measurable_from_prod_countable_left
      intro S
      change Measurable (fun z => match selectPhysicalPort S coin with
        | none => (.inl a : PhysicalDart d)
        | some p => (A z).jumpEnd (a.1,p))
      cases h : selectPhysicalPort S coin with
      | none => exact measurable_const
      | some p =>
        change Measurable (fun z : Z => (A z).jumpEnd (a.1,p))
        exact (measurable_rootedInfiniteJumpEnd (b := b) (B := B) lineCap trailCap incompleteCap expansion rank (a.1,p))
    exact he.comp (measurable_id.prodMk (measurable_rootedInfiniteOutgoingPortSet (b := b) (B := B)
      lineCap trailCap incompleteCap expansion rank a.1))

private theorem measurable_chartHeadAt_aux {Ω : Type*} [MeasurableSpace Ω]
    (A : Ω → PortWalkChart d)
    (hNext : Measurable (fun p : Ω × (PhysicalDart d × PortCoin d) =>
      (A p.1).nextHead p.2.1 p.2.2))
    {a : Ω → PhysicalDart d} (ha : Measurable a)
    {coins : Ω → ℕ → PortCoin d} (hc : Measurable coins) (n : ℕ) :
    Measurable (fun v => (A v).headAt (a v) (coins v) n) := by
  induction n with
  | zero => exact ha
  | succ n ih =>
    simp only [PortWalkChart.headAt]
    exact hNext.comp (measurable_id.prodMk (ih.prodMk ((measurable_pi_apply n).comp hc)))

/-- The fixed-depth outgoing walk observations are jointly measurable
with the common coins, including the absorbed terminal name. -/
theorem measurable_rootedInfiniteHeadAt (n : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    (z : Ω → RootedSignedSample b d) (hz : Measurable z)
    (a : Ω → PhysicalDart d) (ha : Measurable a)
    (coins : Ω → ℕ → PortCoin d) (hc : Measurable coins) :
    Measurable (fun v => (rootedInfiniteChart (B := B) lineCap trailCap incompleteCap expansion
      rank (z v)).headAt (a v) (coins v) n) := by
  let Q : RootedSignedSample b d → PortWalkChart d := rootedInfiniteChart (B := B) lineCap trailCap incompleteCap expansion rank
  have hF : Measurable (fun w : RootedSignedSample b d × (PhysicalDart d × PortCoin d) =>
      (Q w.1).nextHead w.2.1 w.2.2) :=
    measurable_from_prod_countable_left fun ac =>
      measurable_rootedInfiniteNext (B := B) lineCap trailCap incompleteCap expansion rank ac.1 ac.2
  have ht : Measurable (fun p : Ω × (PhysicalDart d × PortCoin d) => (z p.1,p.2)) :=
    (hz.comp measurable_fst).prodMk measurable_snd
  exact measurable_chartHeadAt_aux (Q ∘ z) (hF.comp ht) ha hc n

/-- The outgoing walk's truncated complex payoff is jointly measurable. -/
theorem measurable_rootedInfiniteExitPrefix (f : State d → ℂ) (n : ℕ)
    {Ω : Type*} [MeasurableSpace Ω]
    (z : Ω → RootedSignedSample b d) (hz : Measurable z)
    (a : Ω → PhysicalDart d) (ha : Measurable a)
    (coins : Ω → ℕ → PortCoin d) (hc : Measurable coins) :
    Measurable (fun v => chartExitPrefix
      (rootedInfiniteChart (B := B) lineCap trailCap incompleteCap expansion rank (z v))
      (a v) f n (coins v)) :=
  (measurable_of_countable (Sum.elim (fun _ : State d => 0) f)).comp
    (measurable_rootedInfiniteHeadAt (B := B) lineCap trailCap incompleteCap expansion rank n
      z hz a ha coins hc)

/-- The chronological next departure of the frozen physical path. At a
retained vertex it uses the actual matching, and at a terminal it
emits the absorbing absence marker. -/
noncomputable def rootedAssignedNext (z : RootedSignedSample b d) (a : PhysicalDart d) :
    Option (PhysicalDart d) :=
  namedFirstReturnAssignedNext (sampleMatching z.1) (sampleCut z.1)
    (rootedInfiniteCore (B := B) lineCap trailCap incompleteCap expansion z) a

local instance : MeasurableSpace (Option (PhysicalDart d)) := ⊤
local instance : MeasurableSingletonClass (Option (PhysicalDart d)) := ⟨fun _ => trivial⟩

private theorem measurable_rootedAssignedNext (a : PhysicalDart d) :
    Measurable (fun z : RootedSignedSample b d =>
      rootedAssignedNext (B := B) lineCap trailCap incompleteCap expansion z a) := by
  let Z := RootedSignedSample b d
  let g (w : Z × Option (ℕ × PhysicalDart d)) : Option (PhysicalDart d) :=
    match w.2 with
    | some (_, .inl a) => some (namedTurn (sampleMatching w.1.1) ∅ (.inl a))
    | _ => none
  have hg : Measurable g := by
    apply measurable_from_prod_countable_left
    intro q
    rcases q with _ | ⟨n, a | a⟩
    · exact measurable_const
    · exact (measurable_of_countable some).comp
        (measurable_namedTurn (measurable_sampleMatching.comp measurable_fst)
          (fun _ => MeasurableSet.empty) measurable_const)
    · exact measurable_const
  exact hg.comp (measurable_id.prodMk (measurable_rootedInfiniteReturn (B := B)
    lineCap trailCap incompleteCap expansion a))

/-- The named first path with the terminal end markers required by the
localized variance test. This is the assigned route, with no walk coins. -/
noncomputable def rootedAssignedTrace (z : RootedSignedSample b d)
    (a : State d) : ℕ → Option (PhysicalDart d)
  | 0 => some (.inr a)
  | n+1 => (rootedAssignedTrace z a n).bind
      (rootedAssignedNext (B := B) lineCap trailCap incompleteCap expansion z)

theorem measurable_rootedAssignedTrace (a : State d) (n : ℕ) :
    Measurable (fun z : RootedSignedSample b d =>
      rootedAssignedTrace (B := B) lineCap trailCap incompleteCap expansion z a n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    let g (w : RootedSignedSample b d × Option (PhysicalDart d)) :=
      w.2.bind (rootedAssignedNext (B := B) lineCap trailCap incompleteCap expansion w.1)
    have hg : Measurable g := by
      apply measurable_from_prod_countable_left
      rintro (_ | p)
      · exact measurable_const
      · exact measurable_rootedAssignedNext (B := B) lineCap trailCap incompleteCap expansion p
    exact hg.comp (measurable_id.prodMk ih)


end LorentzMirror.Homogenization
