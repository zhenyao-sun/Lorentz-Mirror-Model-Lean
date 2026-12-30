import LorentzMirror.Moments.FullBoxWitnessTransfer
import LorentzMirror.Escape.Retention.MarkedExposure

namespace LorentzMirror.Moments

open CutVolume LorentzMirror.Retention MeasureTheory
open scoped Classical ENNReal

variable {d B : ℕ} [NeZero B]

/-- The specified highest-bad event on the original marked field has
exactly its finite-box mass. The event is determined by its literal
restriction to the physical box. -/
theorem fullBoxWitnessBound_iff_originalLaw (anchor : Site d) (b top : ℕ) (p : ℝ)
    (L K M : ℕ) (h : ℝ) (r : ℝ≥0∞) :
    FullBoxWitnessBound anchor B b top p L K M h r ↔
      let sites := cellSites anchor (B*b^top)
      let base := uncutCellBase sites anchor B L K M h
      ∀ (n : ℕ) (x : Site d), n ≤ top → (tileParent b)^[top-n] x = 0 →
        ∀ i ∈ Finset.Icc 0 (top-n),
          markedEnvironmentLaw d p (sites.restrict ⁻¹'
            highestBadOnChain (b := b) (top := top) base n x i) ≤ r^(2^(n+i)) := by
  let sites := cellSites anchor (B*b^top)
  have hmass (E : Set (MarkedSample sites)) :
      markedEnvironmentLaw d p (sites.restrict ⁻¹' E) = markedBoxLaw sites p E := by
    change _ = markedProfileLaw sites d p E
    rw [← markedEnvironmentLaw_map_profile p sites,
      Measure.map_apply sites.measurable_restrict MeasurableSet.of_discrete]
  dsimp only [FullBoxWitnessBound]
  constructor
  · intro w n x hn hx i hi
    change markedEnvironmentLaw d p (sites.restrict ⁻¹' _) ≤ _
    rw [hmass]
    exact w n x hn hx i hi
  · intro w n x hn hx i hi
    change markedBoxLaw sites p _ ≤ _
    rw [← hmass]
    exact w n x hn hx i hi

end LorentzMirror.Moments
