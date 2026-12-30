import LorentzMirror.Moments.RetainedCoreReport
import LorentzMirror.Moments.FairTerminalTally

namespace LorentzMirror.Moments

open MeasureTheory Retention Homogenization
open scoped Classical BigOperators unitInterval

variable {d : ℕ}
noncomputable instance retainedReportFintype (V : CutVolume d) : Fintype (Option (FiniteObservedGrid V)) :=
  Fintype.ofFinite _

/-- The original cut moment averages the conditional moments of the
actual finite retained-core reports. -/
theorem expectedTerminalMoment_eq_retainedReportAverage
    (sites : Finset (Site d)) (r p : ℝ) (rate : I)
    (selectCore : ∀ c : CutSample sites, BoxFlags (sampleVolume sites c) →
      BoxBits (sampleVolume sites c) → Finset (Site d)) :
    expectedTerminalMoment sites r p rate =
      ∫ c, ∑ b : Option (FiniteObservedGrid (sampleVolume sites c)),
        let V := sampleVolume sites c
        let μ := fairProfileLaw V.sites V.cuts p
        let F := finiteObservedGrid V (selectCore c) ⁻¹' {b}
        μ.real F * ∫ u : FairProfile V.sites V.cuts,
          V.terminalMoment (profileEnvironment V.sites u.1) r ∂ProbabilityTheory.cond μ F
      ∂cutLaw sites rate := by
  let R (c : CutSample sites) := Option (FiniteObservedGrid (sampleVolume sites c))
  letI : ∀ c, Fintype (R c) := fun c => retainedReportFintype (sampleVolume sites c)
  letI : ∀ c, MeasurableSpace (R c) := fun _ => ⊤
  letI : ∀ c, DiscreteMeasurableSpace (R c) := fun _ => inferInstance
  exact expectedTerminalMoment_eq_fairFibreAverage sites r p rate (R := R)
    (fun c => finiteObservedGrid (sampleVolume sites c) (selectCore c))
    (fun _ => Measurable.of_discrete)

namespace CutVolume

/-- At a valid report, the Euclidean payoff in the report average is the
physical all-label Green payoff. -/
theorem retainedReport_terminalMoment_eq_labelled (V : CutVolume d) (p r : ℝ)
    (selectCore : BoxFlags V → BoxBits V → Finset (Site d))
    (u : FairProfile V.sites V.cuts) (hu : validMarkedProfile V u)
    (hpos : fairProfileLaw V.sites V.cuts p
      (finiteObservedGrid V selectCore ⁻¹' {finiteObservedGrid V selectCore u}) ≠ 0) :
    let ω := profileEnvironment V.sites u.1
    let s := V.pathSignsOfHalfSigns ω u.2
    let flags := fun i => (u.1 i).1
    let core := selectCore flags (observedActiveBits V u)
    let hblank : ∀ i : V.sites, flags i = false → ω i.val = Matching.straight d :=
      fun i hi => by simpa [ω,profileEnvironment,i.property] using hu i hi
    let B := V.exposureBoxOrientation ω s
    let K := V.exposureKnown ω core
    let W := V.exposure_feasible ω s core flags hblank
    let μ := fairProfileLaw V.sites V.cuts p
    let F := finiteObservedGrid V selectCore ⁻¹' {finiteObservedGrid V selectCore u}
    let G := (B.physicalCompression flags K W).graph.supportGraph
    let position (a : BoxTerminal V.sites V.cuts) := V.terminalPosition (V.retentionTerminalEquiv.symm a)
    (∫ v : FairProfile V.sites V.cuts, V.terminalMoment (profileEnvironment V.sites v.1) r
      ∂ProbabilityTheory.cond μ F) =
      ∑ a : B.Entry, ∑ b : B.OutTerminal,
        G.connectionValue (B.compressedSource flags K W a).val
          (B.compressedSink flags K W b.val b.property).val *
        ‖position (B.exitTerminal b.val b.property) - position (B.entryTerminal a)‖^r := by
  intro ω s flags core hblank B K W μ F G position
  have hF : F = B.endpointFibre flags K W := V.retainedFairReport_fibre selectCore u hu
  have hd : μ (B.endpointFibre flags K W) ≠ 0 := hF ▸ hpos
  rw [hF]
  exact V.fairFibre_terminalMoment_eq_labelled ω s core p r flags K W hd

end CutVolume
end LorentzMirror.Moments
