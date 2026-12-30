import LorentzMirror.Homogenization.AbsoluteNamedHistory
import LorentzMirror.Homogenization.PredictionHistoryReadout
import LorentzMirror.Homogenization.PredictionPhysicalExit

open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal unitInterval

namespace LorentzMirror.Homogenization
open Moments Retention
noncomputable section
variable {d b B : ℕ} [NeZero b] [NeZero B]

local instance absoluteHistoryDartMeasurableSpace : MeasurableSpace (PhysicalDart d) := ⊤
local instance absoluteHistoryDartMeasurableSingleton : MeasurableSingletonClass (PhysicalDart d) := ⟨fun _ => trivial⟩
local instance absoluteHistoryOptionalDartMeasurableSpace : MeasurableSpace (Option (PhysicalDart d)) := ⊤
local instance absoluteHistoryOptionalDartMeasurableSingleton : MeasurableSingletonClass (Option (PhysicalDart d)) := ⟨fun _ => trivial⟩
local instance absoluteHistoryReturnMeasurableSpace : MeasurableSpace (Option (ℕ × PhysicalDart d)) := ⊤
local instance absoluteHistoryReturnMeasurableSingleton : MeasurableSingletonClass (Option (ℕ × PhysicalDart d)) := ⟨fun _ => trivial⟩
local instance absoluteHistoryStateMeasurableSpace : MeasurableSpace (State d) := ⊤
local instance absoluteHistoryStateMeasurableSingleton : MeasurableSingletonClass (State d) := ⟨fun _ => trivial⟩
local instance absoluteHistoryOptionalStateMeasurableSpace : MeasurableSpace (Option (State d)) := ⊤
local instance absoluteHistoryOptionalStateMeasurableSingleton : MeasurableSingletonClass (Option (State d)) := ⟨fun _ => trivial⟩

variable (L M K slope : ℝ) (rank : State d → ℕ)

/-- Physical-clock indexing using measured segment endpoints and steps. -/
def absoluteReportedDart (a : State d) (j n : ℕ) (z : RootedSignedSample b d) :
    Option (PhysicalDart d) :=
  if n = 0 then reportedHistorySegmentAt (B := B) L M K slope rank j 0 a z else
  match reportedHistorySegmentReturn (B := B) L M K slope rank j a z with
  | none => none
  | some (m, e) =>
    if h : 0 < m ∧ m ≤ n then
      match e with
      | .inl _ => absoluteReportedDart a (j+1) (n-m) z
      | .inr _ => if n = m then some e else none
    else reportedHistorySegmentAt (B := B) L M K slope rank j n a z
termination_by n
decreasing_by omega

theorem measurable_absoluteReportedDart (a : State d) (j n : ℕ) :
    Measurable[rootedHierarchicalGraphSigma (B := B) (b := b) L M K slope rank ⊔
      rootedPathSigma (B := B) L M K slope a]
      (absoluteReportedDart (B := B) (b := b) L M K slope rank a j n) := by
  let Ω := RootedSignedSample b d
  letI : MeasurableSpace Ω := rootedHierarchicalGraphSigma (B := B) (b := b) L M K slope rank ⊔
    rootedPathSigma (B := B) L M K slope a
  induction n using Nat.strong_induction_on generalizing j with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      have he : absoluteReportedDart (B := B) (b := b) L M K slope rank a j 0 =
          reportedHistorySegmentAt (B := B) L M K slope rank j 0 a := by
        funext z
        rw [absoluteReportedDart, ite_eq_left rfl]
      rw [he]
      exact measurable_reportedHistorySegmentAt L M K slope rank j 0 a
    let f (w : Ω × Option (ℕ × PhysicalDart d)) := match w.2 with
      | none => none
      | some (m, e) =>
        if h : 0 < m ∧ m ≤ n then
          match e with
          | .inl _ => absoluteReportedDart (B := B) L M K slope rank a (j+1) (n-m) w.1
          | .inr _ => if n = m then some e else none
        else reportedHistorySegmentAt (B := B) L M K slope rank j n a w.1
    have hf : Measurable f := by
      apply measurable_from_prod_countable_left
      rintro (_ | ⟨m,e⟩)
      · exact measurable_const
      · by_cases hm : 0 < m ∧ m ≤ n
        · cases e with
          | inl q => simpa only [f, dite_eq_left hm] using ih (n-m) (by omega) (j+1)
          | inr q => simpa only [f, dite_eq_left hm] using
              (measurable_const (a := if n = m then some (Sum.inr q : PhysicalDart d) else none))
        · simpa only [f, dite_eq_right hm] using
            (measurable_reportedHistorySegmentAt (B := B) (b := b) L M K slope rank j n a)
    have hr : Measurable (reportedHistorySegmentReturn (B := B) L M K slope rank j a) :=
      measurable_reportedHistorySegmentReturn (B := B) (b := b) L M K slope rank j a
    have he : absoluteReportedDart (B := B) L M K slope rank a j n =
        f ∘ (fun z => (z,reportedHistorySegmentReturn (B := B) L M K slope rank j a z)) := by
      funext z
      rw [absoluteReportedDart]
      simp only [ite_eq_right hn,f,Function.comp_apply]
    rw [he]
    exact hf.comp (measurable_id.prodMk hr)

theorem absoluteReportedDart_eq_decode (a : State d) (j n : ℕ) (z : RootedSignedSample b d) :
    absoluteReportedDart (B := B) L M K slope rank a j n z =
      decodeNamedHistory
        (namedStep (sampleMatching z.1) (sampleCut z.1) (rootedInfiniteCore (B := B) L M K slope z))
        (namedReturn (sampleMatching z.1) (sampleCut z.1) (rootedInfiniteCore (B := B) L M K slope z))
        (rootedAssignedTrace (B := B) L M K slope z a) j n := by
  induction n using Nat.strong_induction_on generalizing j with
  | h n ih =>
    rw [absoluteReportedDart,decodeNamedHistory,reportedHistorySegmentReturn_eq_actual]
    simp only [reportedHistorySegmentAt_eq_actual]
    generalize rootedAssignedTrace (B := B) L M K slope z a j = start
    cases start with
    | none => simp [Option.bind_none]
    | some q =>
      by_cases hn : n = 0
      · simp [hn]
      simp only [ite_eq_right hn,Option.bind_some]
      cases he : namedReturn (sampleMatching z.1) (sampleCut z.1)
        (rootedInfiniteCore (B := B) L M K slope z) q with
      | none => rfl
      | some ret =>
        rcases ret with ⟨m,e⟩
        dsimp only
        by_cases hm : 0 < m ∧ m ≤ n
        · cases e with
          | inl q => simpa only [dite_eq_left hm] using ih (n-m) (by omega) (j+1)
          | inr q => simp [hm]
        · simp [hm]

/-- Decode the actual initial velocity and backwards trajectory at
absolute physical indices. Absence records an index after the cut. -/
def reportedPastStateAt (a : State d) (n : ℕ) (z : RootedSignedSample b d) :
    Option (State d) :=
  if n = 0 then some a else
    (absoluteReportedDart (B := B) L M K slope rank a 0 n z).bind
      (Sum.elim (fun q => some (reverseState q)) (fun _ => none))

theorem measurable_reportedPastStateAt (a : State d) (n : ℕ) :
    Measurable[rootedHierarchicalGraphSigma (B := B) (b := b) L M K slope rank ⊔
      rootedPathSigma (B := B) L M K slope a]
      (reportedPastStateAt (B := B) L M K slope rank a n) := by
  unfold reportedPastStateAt
  split
  · exact measurable_const
  · exact (measurable_of_countable (fun x : Option (PhysicalDart d) =>
      x.bind (Sum.elim (fun q => some (reverseState q)) (fun _ => none)))).comp
      (measurable_absoluteReportedDart L M K slope rank a 0 n)

theorem reportedPastStateAt_eq_clock (a : State d) (n : ℕ) (z : RootedSignedSample b d)
    (hc : sampleCut z.1 (physicalBond a) = true)
    (hpos : 0 < physicalClockDistance (sampleMatching z.1) a (sampleCut z.1) true) :
    let T := physicalClockDistance (sampleMatching z.1) a (sampleCut z.1) true
    reportedPastStateAt (B := B) L M K slope rank a n z =
      if n ≤ T then some (stateAtInt (sampleMatching z.1) a (-(n:ℤ))) else none := by
  intro T
  let ω := sampleMatching z.1
  let cut := sampleCut z.1
  have h := terminalReadout_eq_physicalClock ω a cut true hc hpos
  change terminalReadout ω (infiniteKept cut) (reverseState a) =
    some (T,stateAt ω (reverseState a) T) at h
  have ht := (terminalReadout_eq_some_iff.mp h).1
  let w := fullNamedPathWitness_of_traversal ω cut a ht hpos le_rfl
  have hvisit (k : ℕ) (hk : 0 < k) (hkT : k ≤ T) :
      (namedStep ω cut ∅)^[k] (.inr a) = .inl (stateAt ω (reverseState a) k) :=
    (fullNamedPathWitness_of_traversal ω cut a ht hk hkT).visit
  have hdec := decodeNamedHistory_eq_full ω cut (rootedInfiniteCore (B := B) L M K slope z)
    (rootedAssignedTrace (B := B) L M K slope z a) (fun _ => rfl)
    0 n (T+1) (.inr a) (stateAt ω (reverseState a) T) rfl (by omega)
    w.finish (fun k hk hlt => ⟨_,hvisit k hk (by omega)⟩)
  unfold reportedPastStateAt
  by_cases hn : n = 0
  · simp [hn]
  rw [ite_eq_right hn,absoluteReportedDart_eq_decode,hdec]
  by_cases hle : n ≤ T
  · rw [if_pos (by omega : n ≤ T+1),if_pos hle,hvisit n (Nat.pos_of_ne_zero hn) hle]
    change some (reverseState (stateAtInt ω (reverseState a) (n : ℤ))) =
      some (stateAtInt ω a (-(n : ℤ)))
    have he := reverseState_stateAtInt ω (reverseState a) (n:ℤ)
    simpa only [reverseState_reverseState] using congrArg some he
  · rw [if_neg hle]
    by_cases he : n = T+1
    · subst n
      have hfinish : (namedStep ω cut ∅)^[T+1] (.inr a) =
          .inr (stateAt ω (reverseState a) T) := w.finish
      rw [if_pos le_rfl,hfinish]
      rfl
    · rw [if_neg (by omega : ¬ n ≤ T+1)]
      rfl

/-- History measured from the root with the original directed state
in entry zero. Positions relative to the root, displacements and all
velocities are functions of this finite readout. -/
def physicalPastPrefix (a : State d) (n : ℕ) (ω : Environment d) : Fin (n+1) → State d :=
  fun j => stateAtInt ω a (-(j.val : ℤ))

def reportedMaskedPastTest (a : State d) (n : ℕ) (J : (Fin (n+1) → State d) → ℂ)
    (z : RootedSignedSample b d) : ℂ :=
  if (reportedPastStateAt (B := B) L M K slope rank a n z).isSome then
    J (fun j => (reportedPastStateAt (B := B) L M K slope rank a j.val z).getD a)
  else 0

theorem measurable_reportedMaskedPastTest (a : State d) (n : ℕ)
    (J : (Fin (n+1) → State d) → ℂ) :
    Measurable[rootedHierarchicalGraphSigma (B := B) (b := b) L M K slope rank ⊔
      rootedPathSigma (B := B) L M K slope a]
      (reportedMaskedPastTest (B := B) L M K slope rank a n J) := by
  let P := rootedHierarchicalGraphSigma (B := B) (b := b) L M K slope rank ⊔
      rootedPathSigma (B := B) L M K slope a
  have hm (j : ℕ) := measurable_reportedPastStateAt (B := B) (b := b) L M K slope rank a j
  let U (z : RootedSignedSample b d) (j : Fin (n+1)) :=
    (reportedPastStateAt (B := B) L M K slope rank a j.val z).getD a
  have hU : Measurable[P] U := measurable_pi_iff.mpr fun j =>
    (measurable_of_countable (fun x : Option (State d) => x.getD a)).comp (hm j.val)
  have hD : MeasurableSet[P] {z | (reportedPastStateAt (B := B) L M K slope rank a n z).isSome = true} :=
    ((measurable_of_countable Option.isSome).comp (hm n)) (measurableSet_singleton true)
  exact (Measurable.ite hD ((measurable_of_countable J).comp hU) measurable_const)

theorem norm_reportedMaskedPastTest_le (a : State d) (n : ℕ)
    (J : (Fin (n+1) → State d) → ℂ) (hJ : ∀ x, ‖J x‖ ≤ 1) (z : RootedSignedSample b d) :
    ‖reportedMaskedPastTest (B := B) L M K slope rank a n J z‖ ≤ 1 := by
  unfold reportedMaskedPastTest
  split
  · exact hJ _
  · simp

theorem reportedMaskedPastTest_eq_physical (a : State d) (n : ℕ)
    (J : (Fin (n+1) → State d) → ℂ) (z : RootedSignedSample b d)
    (hc : sampleCut z.1 (physicalBond a) = true)
    (hpos : 0 < physicalClockDistance (sampleMatching z.1) a (sampleCut z.1) true) :
    reportedMaskedPastTest (B := B) L M K slope rank a n J z =
      (Set.Ici n).indicator (fun _ => J (physicalPastPrefix a n (sampleMatching z.1)))
        (physicalClockDistance (sampleMatching z.1) a (sampleCut z.1) true) := by
  let T := physicalClockDistance (sampleMatching z.1) a (sampleCut z.1) true
  have hm (j : ℕ) := reportedPastStateAt_eq_clock (B := B) L M K slope rank a j z hc hpos
  unfold reportedMaskedPastTest
  dsimp only at hm
  rw [hm n]
  by_cases hn : n ≤ T
  · have hT : T ∈ Set.Ici n := hn
    rw [if_pos hn,Option.isSome_some,if_pos (rfl : true = true),indicator_of_mem hT]
    congr 1
    funext j
    rw [hm j.val,if_pos (by omega : j.val ≤ T)]
    rfl
  · have hT : T ∉ Set.Ici n := hn
    rw [if_neg hn,Option.isSome_none,indicator_of_notMem hT]
    rfl

end
end LorentzMirror.Homogenization
