import LorentzMirror.Escape.Retention.PhysicalLineSpacing
import LorentzMirror.Homogenization.FiniteObservedGrid
import LorentzMirror.Moments.RetainedFibrePayoff
import LorentzMirror.Moments.MarkedEndpointMoment

namespace LorentzMirror.Moments.CutVolume

open MeasureTheory Retention Homogenization
open scoped Classical ENNReal

variable {d : ℕ} (V : CutVolume d)

/-- The exact common finite graph report selects the decorated fair
fibre used by the physical endpoint payoff. -/
theorem retainedFairReport_fibre (selectCore : BoxFlags V → BoxBits V → Finset (Site d))
    (u : FairProfile V.sites V.cuts) (hu : validMarkedProfile V u) :
    let ω := profileEnvironment V.sites u.1
    let s := V.pathSignsOfHalfSigns ω u.2
    let flags := fun i => (u.1 i).1
    let core := selectCore flags (observedActiveBits V u)
    let hblank : ∀ i : V.sites, flags i = false → ω i.val = Matching.straight d :=
      fun i hi => by simpa [ω,profileEnvironment,i.property] using hu i hi
    finiteObservedGrid V selectCore ⁻¹' {finiteObservedGrid V selectCore u} =
      (V.exposureBoxOrientation ω s).endpointFibre flags (V.exposureKnown ω core)
        (V.exposure_feasible ω s core flags hblank) := by
  intro ω s flags core hblank
  ext a
  change finiteObservedGrid V selectCore a = finiteObservedGrid V selectCore u ↔ _
  exact (finiteObservedGrid_fibre V selectCore u hu a).trans
    (((V.exposureBoxOrientation ω s).mem_compressedFairProfile_iff flags
      (V.exposureKnown ω core) (V.exposure_feasible ω s core flags hblank) a).symm)

/-- The actual frozen fair law gives valid blank profiles almost surely. -/
theorem validMarkedProfile_ae (p : ℝ) :
    ∀ᵐ u : FairProfile V.sites V.cuts ∂fairProfileLaw V.sites V.cuts p, validMarkedProfile V u := by
  let K : Set (MarkedProfile V.sites d) :=
    {w | ∀ i : V.sites, (w i).1 = false → (w i).2 = Matching.straight d}
  have hK : MeasurableSet K := K.toFinite.measurableSet
  have hf : Measurable (Sigma.fst : FairProfile V.sites V.cuts → MarkedProfile V.sites d) :=
    Measurable.of_discrete
  apply (ae_map_iff hf.aemeasurable hK).mp
  rw [fairProfileLaw_map_fst, ← markedEnvironmentLaw_map_profile p V.sites]
  apply (ae_map_iff (Finset.measurable_restrict V.sites).aemeasurable hK).mpr
  exact (markedEnvironment_blank_ae d p).mono (fun w hh i => hh i.val)

/-- Every positive graph report has a valid physical representative.
Invalid blank profiles are annulled by the frozen marked law. -/
theorem exists_valid_retainedFairReport (p : ℝ)
    (selectCore : BoxFlags V → BoxBits V → Finset (Site d))
    (r : Option (FiniteObservedGrid V))
    (hr : fairProfileLaw V.sites V.cuts p (finiteObservedGrid V selectCore ⁻¹' {r}) ≠ 0) :
    ∃ u, validMarkedProfile V u ∧ finiteObservedGrid V selectCore u = r := by
  have hvalid := V.validMarkedProfile_ae p
  obtain ⟨u,hur,hu⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hr (ae_restrict_of_ae hvalid)
  exact ⟨u,hu,hur⟩

end LorentzMirror.Moments.CutVolume
