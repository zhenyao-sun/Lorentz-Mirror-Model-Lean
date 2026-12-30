import LorentzMirror.Homogenization.SpatialCycleHeadCoupling
import LorentzMirror.Homogenization.SpatialCycleTest

open Filter MeasureTheory Set
open scoped Classical ENNReal BigOperators Topology unitInterval InnerProductSpace

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b B d : ℕ} [NeZero b] [NeZero B]

/-- A finite closed itinerary of named core slots. A traversal may use
a slot against its physical arrow, in which case its gradient is negated. -/
structure PhysicalCycle (d : ℕ) where
  length : ℕ
  slot : ℕ → State d
  head : ℕ → State d
  vertex : ℕ → Site d
  backward : ℕ → Bool
  closed : vertex length = vertex 0
  consecutive : ∀ i < length,
    if backward i then vertex i = (head i).1 ∧ vertex (i+1) = (slot i).1
    else vertex i = (slot i).1 ∧ vertex (i+1) = (head i).1

/-- Complex sign used in the tested line integral. -/
def PhysicalCycle.sign (C : PhysicalCycle d) (i : ℕ) : ℂ :=
  if C.backward i then -1 else 1

/-- All slots are genuine outgoing arrows, and each of their uncut
named heads is the head specified by the itinerary. -/
def PhysicalCycle.presentReadout (C : PhysicalCycle d) (L M K slope : ℝ)
    (geom : RootedZeroCutSample b d) (bit : State d → Bool) : Prop :=
  ∀ i < C.length,
    bit (C.slot i) = true ∧
    Nonreturning (fun x => (geom.2 x).2) (C.slot i) ∧
    observedZeroEndpoint (B := B) L M K slope (C.slot i) (geom,bit) = some (.inl (C.head i))

/-- The only bad outcomes for a present cycle are actual head mismatches
among its finitely many named slots; each mismatch uses the original
observed measure. -/
def PhysicalCycle.badHeads (C : PhysicalCycle d) (L M K slope : ℝ) :
    Set (RootedSignedSample b d) :=
  ⋃ i : Fin C.length, observedCycleHeadMismatch (B := B) L M K slope (C.slot i)

theorem PhysicalCycle.measurableSet_badHeads (C : PhysicalCycle d) (L M K slope : ℝ) :
    MeasurableSet (C.badHeads (B := B) (b := b) L M K slope) :=
  MeasurableSet.iUnion fun i => measurableSet_observedCycleHeadMismatch (B := B) (b := b)
    L M K slope (C.slot i)

theorem PhysicalCycle.badHeads_real_tendsto_zero
    (C : PhysicalCycle d) (L M K slope : ℝ) (p : ℝ) (rank : State d → ℕ) (hb : 1 < b)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K slope a) = 0)
    (rates : ℕ → I) (hpos : ∀ n, 0 < (rates n : ℝ))
    (hlim : Tendsto (fun n => (rates n : ℝ)) atTop (𝓝 0)) (port : Port d) :
    Tendsto (fun n => (positiveObservedLaw b d p (rates n) rank).real
      (C.badHeads (B := B) L M K slope)) atTop (𝓝 0) := by
  let _ : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let _ : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  let _ (n : ℕ) : IsProbabilityMeasure (positiveObservedLaw b d p (rates n) rank) := by
    unfold positiveObservedLaw rootedSignedLaw
    infer_instance
  refine squeeze_zero (g := fun n => ∑ i : Fin C.length, (positiveObservedLaw b d p (rates n) rank).real
    (observedCycleHeadMismatch (B := B) L M K slope (C.slot i))) (fun _ => measureReal_nonneg)
    (fun n => ?_) ?_
  · exact measureReal_iUnion_fintype_le _
  · simpa only [Finset.sum_const_zero] using tendsto_finsetSum (Finset.univ : Finset (Fin C.length))
      (fun i _ => observedCycleHeadMismatch_real_tendsto_zero (B := B) L M K slope p rank hb
        hmiss rates hpos hlim (C.slot i) port)

/-- On a cycle with the correct heads, the grounded positive potential
telescopes exactly on the original observed report. -/
theorem PhysicalCycle.sum_positiveScaledGradient_eq_zero_of_heads
    (C : PhysicalCycle d) (L M K slope : ℝ) (f : State d → ℂ) (hf : ∀ a, ‖f a‖ ≤ 1)
    (ε : ℝ) (z : RootedSignedSample b d)
    (hcycle : C.presentReadout (B := B) L M K slope (forgetRootedCuts z)
      (fun a => positiveObservedOutgoing (B := B) L M K slope a z))
    (hgood : z ∉ C.badHeads (B := B) L M K slope) :
    (∑ i ∈ Finset.range C.length, C.sign i *
      (positiveObservedGradient (B := B) L M K slope f (.inl (C.slot i)) z / (ε : ℂ))) = 0 := by
  let A := reportedWalkChart (positiveObservedReport (B := B) L M K slope z)
  by_cases hlen : C.length = 0
  · simp [hlen]
  let w (x : Site d) := chartGroundedWalkMean A f (.inl (x,(C.slot 0).2))
  have hvalue (a : State d) : chartGroundedWalkMean A f (.inl a) = w a.1 :=
    chartGroundedWalkMean_congr_incoming A f zero_le_one hf a.1 a.2 (C.slot 0).2
  have hstep (i : ℕ) (hi : i < C.length) :
      C.sign i * (positiveObservedGradient (B := B) L M K slope f (.inl (C.slot i)) z / (ε : ℂ)) =
        (w (C.vertex (i+1)) - w (C.vertex i)) / (ε : ℂ) := by
    obtain ⟨hb,hn,hend⟩ := hcycle i hi
    have hp : (C.slot i).2 ∈ A.outgoing (C.slot i).1 := by
      change positiveObservedOutgoing (B := B) L M K slope (C.slot i) z = true at hb
      rw [positiveObservedOutgoing_eq_chart,decide_eq_true_eq] at hb
      exact hb
    have hj : A.jumpEnd (C.slot i) = .inl (C.head i) := by
      have hm : z ∉ observedCycleHeadMismatch (B := B) L M K slope (C.slot i) :=
        fun hz => hgood (mem_iUnion.mpr ⟨⟨i,hi⟩,hz⟩)
      exact Option.some.inj (hend ▸ not_ne_iff.mp (fun he => hm ⟨hn,he⟩))
    have hgrad : positiveObservedGradient (B := B) L M K slope f (.inl (C.slot i)) z =
        w (C.head i).1 - w (C.slot i).1 := by
      change (if _ then chartGroundedWalkMean A f (A.jumpEnd (C.slot i))
        - chartGroundedWalkMean A f (.inl (C.slot i)) else 0) = _
      rw [if_pos hp,hj,hvalue,hvalue]
    rw [hgrad]
    have hc := C.consecutive i hi
    by_cases h : C.backward i = true
    · simp only [h,ite_true] at hc
      simp [PhysicalCycle.sign,h,hc,← neg_div,neg_sub]
    · simp only [h,Bool.false_eq_true,ite_false] at hc
      simp [PhysicalCycle.sign,h,hc]
  rw [Finset.sum_congr rfl (fun i hi => hstep i (Finset.mem_range.mp hi)), ← Finset.sum_div,
    Finset.sum_range_sub (fun i => w (C.vertex i)), C.closed, sub_self, zero_div]


end LorentzMirror.Homogenization
