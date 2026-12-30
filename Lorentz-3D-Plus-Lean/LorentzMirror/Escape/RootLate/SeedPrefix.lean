import LorentzMirror.Escape.RootLate.RoutedPrefix
import LorentzMirror.Escape.RootLate.TrialCylinder

open MeasureTheory
open scoped ENNReal Classical

namespace LorentzMirror.Escape.RootLate

open Coefficient Retention

variable {d : ℕ}

def DepartureCylinder.inter (C D : DepartureCylinder d) : DepartureCylinder d :=
  ⟨C.sites ∪ D.sites,fun z => C.localReport z ∩ D.localReport z⟩

theorem DepartureCylinder.inter_event (C D : DepartureCylinder d) :
    (C.inter D).event = C.event ∩ D.event := by
  ext η
  constructor
  · intro h
    exact ⟨fun z hz => by
      have ht := h z (Finset.mem_union_left _ hz)
      have hz' : z ∈ C.sites := hz
      have hlocal : η z ∈ C.localReport z := ht.1
      simpa [localReport,hz'] using hlocal,
      fun z hz => by
        have ht := h z (Finset.mem_union_right _ hz)
        have hz' : z ∈ D.sites := hz
        have hlocal : η z ∈ D.localReport z := ht.2
        simpa [localReport,hz'] using hlocal⟩
  · rintro ⟨hc,hd⟩ z _
    change η z ∈ C.localReport z ∩ D.localReport z
    constructor
    · by_cases hz : z ∈ C.sites
      · simpa [localReport,hz] using hc z hz
      · simp [localReport,hz]
    · by_cases hz : z ∈ D.sites
      · simpa [localReport,hz] using hd z hz
      · simp [localReport,hz]

variable (axis : Fin d ≃ Fin d) (x : Site d) (forward : Fin d → Bool)
  (incoming : Port d) (first : Fin d) (len : Fin d → ℕ) (h : ∀ j, 0 < len j)

/-- The new observation record is the actual successful length-vector
condition intersected with any preceding local record. -/
noncomputable def successfulSeedRecord (C : DepartureCylinder d) : DepartureCylinder d :=
  C.inter
    ((⟨trialMarkedSites axis x forward len h,turnConstraint axis x forward len h incoming first⟩ :
        DepartureCylinder d).inter
      ⟨flightBlanks axis x forward len h,fun _ => blank d⟩)

theorem successfulSeedRecord_event (C : DepartureCylinder d) :
    (successfulSeedRecord axis x forward incoming first len h C).event =
      C.event ∩ trialEvent axis x forward incoming first len h := by
  simp only [successfulSeedRecord,DepartureCylinder.inter_event]
  congr 1
  exact (trialEvent_eq_cylinders axis x forward len h incoming first).symm

/-- This is the exact joint event for a fixed successful seed vector
and one prescribed continuation in the same frozen environment. -/
theorem seedPrefix_event {ι : Type*} (site : ι → Site d) (L : ExteriorLinks ι d)
    (start y : ι × Port d) (C : DepartureCylinder d) (word : List (Port d))
    (η : MarkedEnvironment d) :
    ((η ∈ C.event ∧ η ∈ trialEvent axis x forward incoming first len h) ∧
      execute site L η start word = some y) ↔
      ∃ R, routedHistory site L start (successfulSeedRecord axis x forward incoming first len h C)
        word = some (y,R) ∧ η ∈ R.event := by
  rw [← Set.mem_inter_iff,← successfulSeedRecord_event]
  exact routedHistory_event site L start _ word y η

end LorentzMirror.Escape.RootLate
