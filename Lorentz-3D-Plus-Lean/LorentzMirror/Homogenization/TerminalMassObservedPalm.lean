import LorentzMirror.Homogenization.TerminalMassPalmTransfer
import LorentzMirror.Homogenization.PositiveObservedStationarity

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical BigOperators Topology unitInterval

namespace LorentzMirror.Homogenization
open Moments Retention
noncomputable section
variable {d b B : ℕ} [NeZero b] [NeZero B]

/-- The full two-source gate in observed coordinates includes both
infinite transport and finite separated circuits. -/
def terminalObservedPair (a : State d) : Set (RootedSignedSample b d) :=
  {z | sampleCut z.1 (physicalBond a) = true ∧
    z.2 a = false ∧ z.2 (reverseState a) = false}

theorem measurableSet_terminalObservedPair (a : State d) :
    MeasurableSet (terminalObservedPair (b := b) a) := by
  have hcut : Measurable (fun z : RootedSignedSample b d => sampleCut z.1 (physicalBond a)) :=
    (measurable_pi_apply (physicalBond a)).comp
    ((measurable_sampleCut (b := b) (d := d)).comp measurable_fst)
  have hbit (t : State d) : Measurable (fun z : RootedSignedSample b d => z.2 t) :=
    (measurable_pi_apply t).comp measurable_snd
  exact (hcut (measurableSet_singleton true)).inter
    ((hbit a (measurableSet_singleton false)).inter (hbit (reverseState a) (measurableSet_singleton false)))

theorem terminalObservedPair_shift (q : Site d) (a : State d) (z : RootedSignedSample b d) :
    shiftPositiveObserved (B := B) q z ∈ terminalObservedPair a ↔
      z ∈ terminalObservedPair (shiftState (cellOffset B q) a) := by
  let x := cellOffset B q
  change (sampleCut z.1 (shiftBond x (physicalBond a)) = true ∧
    z.2 (shiftState x a) = false ∧ z.2 (shiftState x (reverseState a)) = false) ↔ _
  rw [← physicalBond_shiftState,← reverseState_shiftState]
  rfl

theorem ae_terminalObservedPair_eq (p : ℝ) (rate : I) (hpos : 0 < (rate:ℝ))
    (rank : State d → ℕ) (hr : Function.Injective rank) (a : State d)
    (boxes : ℕ → Finset (Site d)) (hex : ∀ x, ∀ᶠ n in atTop, x ∈ boxes n) :
    (observePositiveSigns (b := b) rank ⁻¹' terminalObservedPair a) =ᵐ[rootedSignedLaw b d p rate]
      terminalMassPalmGate rank a := by
  filter_upwards [rootedDoubleSource_iff_graphSources_ae (b := b) p rate hpos rank hr a boxes hex]
    with z hz
  apply propext
  change (sampleCut z.1 (physicalBond a) = true ∧ positiveForward rank z a = false ∧
    positiveForward rank z (reverseState a) = false) ↔
    rootedDoubleSourceProjection z ∈ doubleSourceEvent a rank
  rw [hz]
  have hc (t : State d) (ht : sampleCut z.1 (physicalBond t) = true) :
      positiveForward rank z t = false ↔ rootedOutgoingCutSource rank t z := by
    have ha : Active (sampleMatching z.1) (infiniteKept (sampleCut z.1)) t := by
      left
      use 0
      simp [stateAt,physicalBond_mem_infiniteKept,ht]
    simp [positiveForward,rootedOutgoingCutSource,ha,ht]
  by_cases h : sampleCut z.1 (physicalBond a) = true
  · have h' : sampleCut z.1 (physicalBond (reverseState a)) = true := by
      simpa only [physicalBond_reverseState] using h
    simp only [h,true_and,hc a h,hc (reverseState a) h']
  · exact iff_of_false (fun hh => h hh.1) (fun hh => h hh.1.1)

/-- Push a conditional law through an actual measure-preserving map,
allowing an almost-sure identification of the two conditioning sets. -/
private theorem terminalMass_cond_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {f : X → Y} {A : Set X} {D : Set Y}
    (hf : MeasurePreserving f μ ν) (hA : MeasurableSet A) (hD : MeasurableSet D)
    (h : f ⁻¹' D =ᵐ[μ] A) : MeasurePreserving f (cond μ A) (cond ν D) := by
  refine ⟨hf.measurable,Measure.ext fun E hE => ?_⟩
  rw [Measure.map_apply hf.measurable hE,cond_apply hA,cond_apply hD]
  have he : A ∩ f ⁻¹' E =ᵐ[μ] f ⁻¹' (D ∩ E) := by
    filter_upwards [h] with x hx
    change (x ∈ A ∧ f x ∈ E) = (f x ∈ D ∧ f x ∈ E)
    rw [← hx]
    rfl
  rw [← measure_congr h,measure_congr he,hf.measure_preimage hD.nullMeasurableSet,
    hf.measure_preimage (hD.inter hE).nullMeasurableSet]

theorem observePositiveSigns_terminalPalm_preserves (p : ℝ) (rate : I) (hpos : 0 < (rate:ℝ))
    (rank : State d → ℕ) (hr : Function.Injective rank) (a : State d)
    (boxes : ℕ → Finset (Site d)) (hex : ∀ x, ∀ᶠ n in atTop, x ∈ boxes n) :
    MeasurePreserving (observePositiveSigns rank)
      (cond (rootedSignedLaw b d p rate) (terminalMassPalmGate rank a))
      (cond (positiveObservedLaw b d p rate rank) (terminalObservedPair a)) :=
  terminalMass_cond_map (observePositiveSigns_preserves p rate rank)
    (terminalMassPalmGate_measurableSet p rate rank a) (measurableSet_terminalObservedPair a)
    (ae_terminalObservedPair_eq p rate hpos rank hr a boxes hex)

theorem shiftPositiveObserved_terminalPalm_preserves
    (p : ℝ) (rate : I) (hpos : 0 < (rate:ℝ)) (hb : 1 < b) (rank : State d → ℕ)
    (hr : Function.Injective rank) (q : Site d) (a : State d) :
    MeasurePreserving (shiftPositiveObserved (B := B) q)
      (cond (positiveObservedLaw b d p rate rank) (terminalObservedPair (shiftState (cellOffset B q) a)))
      (cond (positiveObservedLaw b d p rate rank) (terminalObservedPair a)) :=
  terminalMass_cond_map (shiftPositiveObserved_preserves (B := B) p rate hpos hb q rank hr)
    (measurableSet_terminalObservedPair _) (measurableSet_terminalObservedPair _)
    (ae_of_all _ fun z => propext (terminalObservedPair_shift q a z))

end
end LorentzMirror.Homogenization
