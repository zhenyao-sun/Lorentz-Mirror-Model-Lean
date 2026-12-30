import LorentzMirror.Homogenization.RareRoot.RootedChargeObservables
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Constructions.Pi

open LorentzMirror.Moments LorentzMirror.Retention MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal unitInterval Topology

namespace LorentzMirror.Homogenization

variable {d b B : ℕ} [NeZero b] [NeZero B]

local instance rootedDecorationNameSpace : MeasurableSpace (PhysicalDart d) := ⊤
local instance rootedDecorationNameSingle : MeasurableSingletonClass (PhysicalDart d) :=
  ⟨fun _ => trivial⟩

set_option maxHeartbeats 600000
set_option synthInstance.maxSize 512

/-- The binary observations have countably many physical labels.
An arrow flag records its orientation and both physical end names. -/
abbrev RootedDecorationFlag (d : ℕ) :=
  Site d ⊕ (Site d × Port d × Port d) ⊕ (Site d × ℕ × Site d) ⊕
    ((PhysicalDart d × PhysicalDart d) ⊕ PhysicalDart d)

abbrev RootedDecorationSpace (b d : ℕ) :=
  (Fin d × ℕ → Fin b) × (RootedDecorationFlag d → Fin 2) ×
    (PhysicalDart d → Metric.closedBall (0 : ℂ) 2)

noncomputable def rootedFlagBit (P : Prop) : Fin 2 :=
  @ite _ P (Classical.propDecidable P) 1 0

private theorem measurable_rootedFlagBit {Z : Type*} [MeasurableSpace Z] {P : Z → Prop}
    (hP : MeasurableSet {z | P z}) :
    Measurable (fun z => rootedFlagBit (P z)) :=
  measurable_const.ite hP measurable_const

noncomputable def rootedOldAnchor (L M K h : ℝ) (q : Site d) (z : RootedSignedSample b d) :
    Option (ℕ × Site d) :=
  zeroCutAnchor (B := B) L M K h (sampleMark z.1) (sampleMatching z.1) (sampleDigits z.1) q

theorem measurableSet_rootedOldAnchor_some (L M K h : ℝ) (q x : Site d) (m : ℕ) :
    MeasurableSet {z : RootedSignedSample b d | rootedOldAnchor (B := B) L M K h q z = some (m,x)} := by
  have hm : Measurable (fun z : RootedSignedSample b d => (z.1.1,z.1.2.1)) :=
    (measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp (measurable_snd.comp measurable_fst))
  exact hm (measurableSet_zeroCutAnchor_some (B := B) (NeZero.pos b) L M K h q x m)

noncomputable def rootedDecorationFlag (L M K h : ℝ) (rank : State d → ℕ)
    (z : RootedSignedSample b d) : RootedDecorationFlag d → Fin 2
  | .inl x => rootedFlagBit (sampleMark z.1 x = true)
  | .inr (.inl (x,v,w)) => rootedFlagBit (sampleMatching z.1 x v = w)
  | .inr (.inr (.inl (q,m,x))) => rootedFlagBit (rootedOldAnchor (B := B) L M K h q z = some (m,x))
  | .inr (.inr (.inr (.inl (a,c)))) =>
      rootedFlagBit (rootedInfiniteArrowName (B := B) L M K h rank z a ∧
        rootedInfiniteArrowEnd (B := B) L M K h z a = c)
  | .inr (.inr (.inr (.inr a))) =>
      rootedFlagBit (rootedInfiniteArrowName (B := B) L M K h rank z a)

def rootedArrivalFlag (a c : PhysicalDart d) : RootedDecorationFlag d :=
  .inr (.inr (.inr (.inl (a,c))))

def rootedOutgoingFlag (a : PhysicalDart d) : RootedDecorationFlag d :=
  .inr (.inr (.inr (.inr a)))

theorem rootedDecorationFlag_arrival_iff (L M K h : ℝ) (rank : State d → ℕ)
    (z : RootedSignedSample b d) (a c : PhysicalDart d) :
    rootedDecorationFlag (B := B) L M K h rank z (rootedArrivalFlag a c) = 1 ↔
      rootedInfiniteArrowName (B := B) L M K h rank z a ∧
      rootedInfiniteArrowEnd (B := B) L M K h z a = c := by
  simp [rootedArrivalFlag,rootedDecorationFlag,rootedFlagBit]

theorem rootedDecorationFlag_outgoing_iff (L M K h : ℝ) (rank : State d → ℕ)
    (z : RootedSignedSample b d) (a : PhysicalDart d) :
    rootedDecorationFlag (B := B) L M K h rank z (rootedOutgoingFlag a) = 1 ↔
      rootedInfiniteArrowName (B := B) L M K h rank z a := by
  simp [rootedOutgoingFlag,rootedDecorationFlag,rootedFlagBit]

theorem measurable_rootedDecorationFlag (L M K h : ℝ) (rank : State d → ℕ)
    (j : RootedDecorationFlag d) :
    Measurable (fun z : RootedSignedSample b d => rootedDecorationFlag (B := B) L M K h rank z j) := by
  rcases j with x | ⟨x,v,w⟩ | ⟨q,m,x⟩ | ⟨a,c⟩ | a
  all_goals simp only [rootedDecorationFlag]
  all_goals apply measurable_rootedFlagBit
  · exact measurableSet_eq_fun ((measurable_sampleMark x).comp measurable_fst) measurable_const
  · exact measurableSet_eq_fun ((measurable_of_countable fun M : Matching d => M v).comp
      ((measurable_pi_apply x).comp (measurable_sampleMatching.comp measurable_fst))) measurable_const
  · exact measurableSet_rootedOldAnchor_some L M K h q x m
  · exact (measurableSet_rootedInfiniteArrowName (B := B) L M K h rank a).inter
      (measurableSet_eq_fun (measurable_rootedInfiniteArrowEnd (B := B) L M K h a) measurable_const)
  · exact measurableSet_rootedInfiniteArrowName (B := B) L M K h rank a

/-- Decorate named core and terminal heads by the true walk values.
At each outward root source, the initial value is the value after its
unique outgoing arrow. -/
noncomputable def rootedObservedWalkValue (L M K h : ℝ) (rank : State d → ℕ)
    (root : State d) (f : State d → ℂ) (a : PhysicalDart d) (z : RootedSignedSample b d) : ℂ :=
  let A := rootedInfiniteChart (B := B) L M K h rank z
  match a with
  | .inl x => chartWalkMean A (.inl x) f
  | .inr x => if x = root ∨ x = reverseState root then
      chartWalkMean A (rootedInfiniteArrowEnd (B := B) L M K h z a) f
    else f x

set_option backward.isDefEq.respectTransparency false in
theorem measurable_rootedObservedWalkValue (L M K h : ℝ) (rank : State d → ℕ)
    (root : State d) (f : State d → ℂ) (hf : ∀ a, ‖f a‖ ≤ 1) (a : PhysicalDart d) :
    Measurable (rootedObservedWalkValue (B := B) (b := b) L M K h rank root f a) := by
  cases a with
  | inl x => exact measurable_rootedInfiniteWalkMean L M K h rank f hf (.inl x)
  | inr x =>
    change Measurable (fun z : RootedSignedSample b d =>
      if x = root ∨ x = reverseState root then
        chartWalkMean (rootedInfiniteChart (B := B) L M K h rank z)
          (rootedInfiniteArrowEnd (B := B) L M K h z (.inr x)) f else f x)
    by_cases hx : x = root ∨ x = reverseState root
    · simp only [hx,ite_true]
      exact measurable_rootedInfiniteWalkMean_afterArrow (B := B) (b := b) L M K h rank f hf (.inr x)
    · simp [hx]

theorem norm_rootedObservedWalkValue_le (L M K h : ℝ) (rank : State d → ℕ)
    (root : State d) (f : State d → ℂ) (hf : ∀ a, ‖f a‖ ≤ 1)
    (a : PhysicalDart d) (z : RootedSignedSample b d) :
    ‖rootedObservedWalkValue (B := B) L M K h rank root f a z‖ ≤ 1 := by
  cases a with
  | inl x => exact norm_chartWalkMean_le _ _ _ (by norm_num) hf
  | inr x =>
    change ‖(if x = root ∨ x = reverseState root then
      chartWalkMean (rootedInfiniteChart (B := B) L M K h rank z)
        (rootedInfiniteArrowEnd (B := B) L M K h z (.inr x)) f else f x)‖ ≤ 1
    split
    · exact norm_chartWalkMean_le _ _ _ (by norm_num) hf
    · exact hf x

/-- Simultaneous original digits, marked matching, anchor choices,
signed physical arrows, and centered complex walk decorations. -/
noncomputable def rootedJointDecoration (L M K h : ℝ) (rank : State d → ℕ)
    (root : State d) (f : State d → ℂ) (hf : ∀ a, ‖f a‖ ≤ 1)
    (center : RootedSignedSample b d → ℂ) (hc : ∀ z, ‖center z‖ ≤ 1)
    (z : RootedSignedSample b d) : RootedDecorationSpace b d :=
  (z.1.1, rootedDecorationFlag (B := B) L M K h rank z, fun a =>
    ⟨rootedObservedWalkValue (B := B) L M K h rank root f a z - center z,
      mem_closedBall_zero_iff.mpr
        ((norm_sub_le _ _).trans (by
          have hval := norm_rootedObservedWalkValue_le (B := B) L M K h rank root f hf a z
          linarith [hc z]))⟩)

theorem measurable_rootedJointDecoration (L M K h : ℝ) (rank : State d → ℕ)
    (root : State d) (f : State d → ℂ) (hf : ∀ a, ‖f a‖ ≤ 1)
    (center : RootedSignedSample b d → ℂ) (hc : ∀ z, ‖center z‖ ≤ 1)
    (hm : Measurable center) :
    Measurable (rootedJointDecoration (B := B) L M K h rank root f hf center hc) := by
  exact (measurable_fst.comp measurable_fst).prodMk
    ((Measurable.of_eval (measurable_rootedDecorationFlag (B := B) L M K h rank)).prodMk
      (Measurable.of_eval fun a =>
        ((measurable_rootedObservedWalkValue (B := B) L M K h rank root f hf a).sub hm).subtype_mk))

theorem escapingSignedPalm_isProbability (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ))
    (a : State d) (rank : State d → ℕ) (hθ : environmentLaw d p {ω | Nonreturning ω a} ≠ 0) :
    IsProbabilityMeasure (escapingSignedPalm (b := b) p rate a rank) := by
  letI : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  letI : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  letI : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  haveI : IsProbabilityMeasure (rootedSignedLaw b d p rate) := by unfold rootedSignedLaw markedCutSampleLaw; infer_instance
  apply cond_isProbabilityMeasure
  rw [(rootedDoubleSourceProjection_preserves (b := b) p rate).measure_preimage
    (measurableSet_escapingDoubleSource a rank).nullMeasurableSet,
    escapingDoubleSource_mass p a rate hpos rank]
  exact mul_ne_zero (mul_ne_zero (by norm_num) hθ) (ENNReal.ofReal_pos.mpr hpos).ne'

/-- The simultaneous decorated original-law records are sequentially
compact. The subsequence is common to all graph and value observables. -/
theorem rootedJointDecoration_subseq (p : ℝ) (rank : State d → ℕ) (root : State d)
    (hθ : environmentLaw d p {ω | Nonreturning ω root} ≠ 0)
    (L M K h : ℝ) (rates : ℕ → I) (hpos : ∀ n, 0 < (rates n : ℝ))
    (payoffs : ℕ → State d → ℂ) (hf : ∀ n a, ‖payoffs n a‖ ≤ 1)
    (centers : ℕ → RootedSignedSample b d → ℂ) (hc : ∀ n z, ‖centers n z‖ ≤ 1)
    (hm : ∀ n, Measurable (centers n)) :
    let μ (n : ℕ) : ProbabilityMeasure (RootedSignedSample b d) :=
      ⟨escapingSignedPalm p (rates n) root rank,escapingSignedPalm_isProbability p (rates n) (hpos n) root rank hθ⟩
    let laws (n : ℕ) := (μ n).map (rootedJointDecoration (B := B) L M K h rank root
      (payoffs n) (hf n) (centers n) (hc n))
    ∃ law : ProbabilityMeasure (RootedDecorationSpace b d),
      ∃ ns : ℕ → ℕ, StrictMono ns ∧ Tendsto (laws ∘ ns) atTop (𝓝 law) := by
  intro μ laws
  exact CompactSpace.tendsto_subseq laws

end LorentzMirror.Homogenization
