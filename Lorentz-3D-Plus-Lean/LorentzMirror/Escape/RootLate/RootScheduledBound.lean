import LorentzMirror.Escape.RootLate.SeedToSchedule

open scoped Classical ENNReal

namespace LorentzMirror.Escape.RootLate

open Coefficient Retention

variable {d : ℕ} {region : Finset (Site d)}
  (L : ExteriorLinks ↥region d) (start : ↥region × Port d)

/-- This event contains a successful eligible seed in an uninterrupted
physical interior window ending at root closure, with the actual
predictable mark and opportunity caps. -/
def successfulInteriorRootWindow (hd : 3 ≤ d) (B M K : ℕ)
    (gate : ℕ → Set (MarkedEnvironment d)) : Set (MarkedEnvironment d) :=
  {η | ValidMarks η ∧
    (((Finset.range M).filter fun j => η ∈ gate j ∩ linkedCoincidence L start B j).card ≤ K) ∧
    ∃ (a : ↥region × Port d) (axis : Fin d ≃ Fin d) (forward : Fin d → Bool)
      (len : Fin d → ℕ) (hlen : ∀ j, 0 < len j) (seed finish : ℕ),
      let x := a.1.val
      let s : State d := (x,trialPort axis forward ⟨0,by omega⟩)
      let old := insert x (insert (0 : Site d) (linkedKnownMarks L start η seed))
      0 < finish ∧ seed+finish < M ∧
      η ∈ trialEvent axis x forward a.2.opposite ⟨0,by omega⟩ len hlen ∧
      (∀ z ∈ old, (∀ i ≠ axis ⟨0,by omega⟩, z i = x i) → z = x) ∧
      (∀ z ∈ old, z (axis ⟨0,by omega⟩) ≠ seedEndpoint x axis forward len (axis ⟨0,by omega⟩)) ∧
      (∀ t ≤ finish, ∃ y, linkedState L start η (seed+t) = some y ∧
        y.1.val = (walk s η t).1 ∧ (0 < t → y.2.1 = (walk s η (t-1)).2.1)) ∧
      (walk s η finish).1 = 0 ∧
      (∀ t ≤ finish, (linkedKnownMarks L start η (seed+t)).card ≤ B) ∧
      (∀ t ≤ finish, η ∈ gate (seed+t))}

/-- Uniform fixed-exterior mass for root closures with a successful
eligible seed in the last interior window. The event itself may be
handled by outer measure, through the scheduled-discovery inclusion. -/
theorem successfulInteriorRootWindow_le (hd : 3 ≤ d) (B M K : ℕ)
    (gate : ℕ → Set (MarkedEnvironment d))
    (hgate : ∀ n, linkedHistoryEvent L start n (gate n)) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    Coefficient.markedEnvironmentLaw d p (successfulInteriorRootWindow L start hd B M K gate) ≤
      (K : ℝ≥0∞)^2 * (ENNReal.ofReal p)^2 := by
  refine (MeasureTheory.measure_mono ?_).trans (linkedCoincidence_two_le L start B M K gate hgate hp)
  intro η hη
  obtain ⟨hv,hcap,a,axis,forward,len,hlen,seed,finish,ht,hM,htrial,hline,hcoord,hlink,hroot,hmark,hg⟩ :=
    hη
  apply seedToScheduledHits L start hd η hv a axis forward len hlen htrial
    seed finish B M K ht hM gate hline hcoord hlink hroot hmark hg
  convert hcap using 1

end LorentzMirror.Escape.RootLate
