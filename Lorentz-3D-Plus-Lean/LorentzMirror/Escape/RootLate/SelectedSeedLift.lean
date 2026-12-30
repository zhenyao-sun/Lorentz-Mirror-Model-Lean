import LorentzMirror.Escape.RootLate.LinkedSeedSuccess
import LorentzMirror.Escape.RootLate.RootAttemptBlock

open MeasureTheory
open scoped Classical ENNReal

namespace LorentzMirror.Escape.RootLate

open Retention Coefficient

variable {d : ℕ} {region : Finset (Site d)}

theorem linkedActualRecord_iff_history (L : ExteriorLinks ↥region d)
    (start : GridState region) (η ξ : MarkedEnvironment d) (N : ℕ) :
    ξ ∈ linkedRecord L start (linkedAnswer L start η) N ↔ linkedHistory L start ξ η N := by
  constructor
  · intro hx k hk
    have hr := linkedRecord_state_eq L start hx k hk.le
    have hr' := linkedRecord_state_eq L start (linkedAnswer_record L start η N) k hk.le
    have he := hr.trans hr'.symm
    unfold linkedAnswer
    rw [← he]
    cases ha : linkedState L start ξ k with
    | none => rfl
    | some a =>
      have hb := hx k hk a ha
      unfold linkedAnswer at hb
      rw [← he,ha] at hb
      exact hb
  · intro h
    intro k hk a ha
    simpa [linkedAnswer,ha] using h k hk

/-- Sum a uniform bound on flagged actual cylinders across any
predictably selected set of linked histories. The event on the right
of each conditional bound is the very same selected flag, represented
on one realized cylinder at a time. -/
theorem linkedFlaggedRecord_lift (L : ExteriorLinks ↥region d) (start : GridState region)
    (N : ℕ) (candidate failure : Set (MarkedEnvironment d))
    (hcandidate : linkedHistoryEvent L start N candidate)
    (p : ℝ) (q : ℝ≥0∞)
    (hbound : ∀ η ∈ candidate,
      let C := linkedRecord L start (linkedAnswer L start η) N ∩ linkedMarkAtNext L start N
      Coefficient.markedEnvironmentLaw d p (C ∩ failure) ≤ Coefficient.markedEnvironmentLaw d p C * q) :
    Coefficient.markedEnvironmentLaw d p ((candidate ∩ linkedMarkAtNext L start N) ∩ failure) ≤
      Coefficient.markedEnvironmentLaw d p (candidate ∩ linkedMarkAtNext L start N) * q := by
  let μ := Coefficient.markedEnvironmentLaw d p
  let vec := fun η : MarkedEnvironment d => fun k : Fin N => linkedAnswer L start η k.val
  let I := { v : Fin N → MarkedSite d // ∃ η ∈ candidate, vec η = v }
  let rep (v : I) := v.property.choose
  have hrep (v : I) := v.property.choose_spec
  let C := fun v : I => linkedRecord L start (linkedAnswer L start (rep v)) N ∩ linkedMarkAtNext L start N
  have hvec (v : I) (η : MarkedEnvironment d) (hη : η ∈ C v) : vec η = v.val := by
    have hh := (linkedActualRecord_iff_history L start (rep v) η N).mp hη.1
    rw [← (hrep v).2]
    funext k
    exact hh k.val k.isLt
  have hcover : candidate ∩ linkedMarkAtNext L start N = ⋃ v : I, C v := by
    ext η
    constructor
    · intro hη
      let v : I := ⟨vec η,η,hη.1,rfl⟩
      apply Set.mem_iUnion.mpr
      refine ⟨v,⟨?_,hη.2⟩⟩
      apply (linkedActualRecord_iff_history L start (rep v) η N).mpr
      intro k hk
      exact congrFun (hrep v).2.symm ⟨k,hk⟩
    · intro hη
      obtain ⟨v,hv⟩ := Set.mem_iUnion.mp hη
      exact ⟨(hcandidate ((linkedActualRecord_iff_history L start (rep v) η N).mp hv.1)).mpr
        (hrep v).1,hv.2⟩
  have hpair : Pairwise (fun i j : I => Disjoint (C i) (C j)) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun η hi hj => hij (Subtype.ext ((hvec i η hi).symm.trans (hvec j η hj)))
  have hmeas (v : I) : MeasurableSet (C v) :=
    (measurableSet_linkedRecord L start N _).inter (linkedMarkAtNext_history L start N).measurableSet
  rw [hcover,Set.iUnion_inter,measure_iUnion hpair hmeas]
  exact (measure_iUnion_le _).trans (by
    rw [← ENNReal.tsum_mul_right]
    exact ENNReal.tsum_le_tsum fun v => hbound (rep v) (hrep v).1)

end LorentzMirror.Escape.RootLate
