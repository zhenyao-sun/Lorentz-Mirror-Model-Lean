import LorentzMirror.Homogenization.PhysicalFluxDisplacementApproximation
import LorentzMirror.Homogenization.ObservedSpatialWindows

open Filter MeasureTheory
open scoped Classical unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]

/-- The actual departure displacement is read directly from the
observed signed physical report, keeping both genuine endpoint labels. -/
noncomputable def positiveObservedCoreDepartureDisplacement (L M K h : ℝ)
    (a : State d) (i : Fin d) (z : RootedSignedSample b d) : ℝ :=
  if positiveObservedOutgoing (B := B) L M K h a z then
    ((reportedCurrentEndpoint (positiveObservedReport (B := B) L M K h z) (.inl a)).map
      (fun t => rootedDartPosition t i - realSite a.1 i)).getD 0
  else 0

local instance fluxObservedDisplacementEndpointSpace : MeasurableSpace (Option (PhysicalDart d)) := ⊤

theorem measurable_positiveObservedCoreDepartureDisplacement (L M K h : ℝ)
    (a : State d) (i : Fin d) :
    Measurable (positiveObservedCoreDepartureDisplacement (B := B) (b := b) L M K h a i) := by
  let F (e : Option (PhysicalDart d)) :=
    (e.map (fun t => rootedDartPosition t i - realSite a.1 i)).getD 0
  exact ((measurable_of_countable F).comp
    ((measurable_reportedCurrentEndpoint (.inl a)).comp
      (measurable_positiveObservedReport (B := B) L M K h))).ite
    (measurable_positiveObservedOutgoing (B := B) L M K h a (measurableSet_singleton true)) measurable_const

theorem positiveObservedCoreDepartureDisplacement_pullback (L M K h : ℝ)
    (rank : State d → ℕ) (a : State d) (i : Fin d) (z : RootedSignedSample b d) :
    positiveObservedCoreDepartureDisplacement (B := B) L M K h a i (observePositiveSigns rank z) =
      rootedCoreDepartureDisplacement (B := B) L M K h rank a i z := by
  have hout : positiveObservedOutgoing (B := B) L M K h a (observePositiveSigns rank z) =
      rootedInfiniteOutgoing (B := B) L M K h rank a z := by
    rw [positiveObservedOutgoing,positiveObservedReport_pullback,rootedInfiniteOutgoing]
  have hf : (observePositiveSigns rank z).1 = z.1 := rfl
  have hcore : rootedInfiniteCore (B := B) L M K h (observePositiveSigns rank z) =
      rootedInfiniteCore (B := B) L M K h z := rfl
  rw [positiveObservedCoreDepartureDisplacement,hout,rootedInfiniteOutgoing_eq_arrowName,
    positiveObserved_currentEndpoint_eq (B := B) L M K h _ a.2,hf,hcore]
  unfold rootedCoreDepartureDisplacement rootedInfiniteArrowEnd rootedInfiniteNamedReturn
  split
  · rename_i he
    rw [if_pos (of_decide_eq_true he)]
    let v := namedReturn (sampleMatching z.1) (sampleCut z.1)
      (rootedInfiniteCore (B := B) L M K h z) (.inl a)
    change ((v.map Prod.snd).map (fun t => rootedDartPosition t i - realSite a.1 i)).getD 0 =
      rootedDartPosition ((v.map Prod.snd).getD (.inl a)) i - realSite a.1 i
    cases v <;> simp [rootedDartPosition]
  · rename_i he
    rw [if_neg (fun h => he (decide_eq_true h))]

/-- The observed physical displacement is covariant under the same
whole-cell shift as the stationary actual current. -/
theorem ae_positiveObservedCoreDepartureDisplacement_shift (L M K h p : ℝ)
    (rate : I) (hpos : 0 < (rate : ℝ)) (rank : State d → ℕ)
    (hr : Function.Injective rank) (hb : 1 < b) (q : Site d) (ref : Port d) :
    ∀ᵐ z ∂positiveObservedLaw b d p rate rank, ∀ a i,
      positiveObservedCoreDepartureDisplacement (B := B) L M K h a i (shiftPositiveObserved (B := B) q z) =
        positiveObservedCoreDepartureDisplacement (B := B) L M K h (shiftState (cellOffset B q) a) i z := by
  filter_upwards [ae_positiveObserved_currentEndpoint_shift (B := B) L M K h p rate hpos rank hr hb q ref,
    ae_positiveObservedOutgoing_translate (B := B) L M K h p rate hpos rank hr hb] with z he ho
  intro a i
  have hh := he (.inl a)
  change reportedCurrentEndpoint (positiveObservedReport (B := B) L M K h z)
    (.inl (shiftState (cellOffset B q) a)) = _ at hh
  unfold positiveObservedCoreDepartureDisplacement
  rw [ho q a,hh]
  split
  · cases reportedCurrentEndpoint (positiveObservedReport (B := B) L M K h
        (shiftPositiveObserved (B := B) q z)) (.inl a) <;>
      simp [coordinate_shiftDart,shiftState,realSite_add]
  · rfl


end LorentzMirror.Homogenization
