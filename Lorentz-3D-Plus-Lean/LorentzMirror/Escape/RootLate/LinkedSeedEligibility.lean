import LorentzMirror.Escape.RootLate.WindowSeedSearch
import LorentzMirror.Escape.RootLate.LinkedCoincidence
import LorentzMirror.Escape.RootLate.TapeReportInvariant
import LorentzMirror.Escape.RootLate.RootFlightTape

open scoped Classical BigOperators ENNReal
namespace LorentzMirror.Escape.RootLate

open Retention Coefficient

variable {d : ℕ} {region : Finset (Site d)}
  (L : ExteriorLinks ↥region d) (start : GridState region)

/-- The actual rows of both half-ports already traversed by linked
decisions. The root incoming row is included as a used bond. -/
noncomputable def linkedUsedRows (η : MarkedEnvironment d) (N : ℕ) : Finset (ProbeLine d) :=
  insert (incidenceLine start) ((Finset.range N).biUnion fun n =>
    match linkedState L start η n with
    | none => ∅
    | some a => {incidenceLine a,incidenceLine (a.1,(η a.1.val).2 a.2)})

theorem linkedUsedRows_history_eq {η ξ : MarkedEnvironment d} {N : ℕ}
    (h : linkedHistory L start η ξ N) :
    linkedUsedRows L start η N = linkedUsedRows L start ξ N := by
  unfold linkedUsedRows
  congr 1
  apply Finset.biUnion_congr rfl
  intro n hn
  have hn' := Finset.mem_range.mp hn
  have he := linkedState_history_eq L start h hn'.le
  rw [← he]
  cases hx : linkedState L start η n with
  | none => rfl
  | some a =>
    have hh := h n hn'
    unfold linkedAnswer at hh
    rw [← he,hx] at hh
    change η a.1.val = ξ a.1.val at hh
    change ({incidenceLine a,incidenceLine (a.1,(η a.1.val).2 a.2)} : Finset (ProbeLine d)) =
      {incidenceLine a,incidenceLine (a.1,(ξ a.1.val).2 a.2)}
    rw [hh]

/-- Before seeing the next flag, an eligible seed is a fresh nonzero
arrival with no used transverse line through its site and no old
marked point, including the virtual origin, on a transverse line
through the site. -/
noncomputable def linkedSeedEligible (n : ℕ) : Set (MarkedEnvironment d) :=
  {η | ∃ a, linkedState L start η n = some a ∧ a.1.val ≠ 0 ∧
    (∀ k < n, ∀ y, linkedState L start η k = some y → y.1.val ≠ a.1.val) ∧
    (∀ v ∈ linkedUsedRows L start η n, v.axis ≠ a.2.1 → ¬v.Contains a.1.val) ∧
    ∀ z ∈ insert (0 : Site d) (linkedKnownMarks L start η n),
      ∀ i, i ≠ a.2.1 → ¬(tapePortLine z i).Contains a.1.val}

theorem linkedSeedEligible_history (n : ℕ) :
    linkedHistoryEvent L start n (linkedSeedEligible L start n) := by
  intro η ξ h
  unfold linkedSeedEligible
  apply exists_congr
  intro a
  rw [linkedState_history_eq L start h le_rfl]
  rw [linkedUsedRows_history_eq L start h,linkedKnownMarks_history_eq L start h]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_left' ?_
  apply forall_congr'
  intro k
  apply forall_congr'
  intro hk
  rw [linkedState_history_eq L start h hk.le]

theorem linkedSeedEligible_fresh (n : ℕ) (η : MarkedEnvironment d)
    (h : η ∈ linkedSeedEligible L start n) : linkedFreshLive L start η n := by
  obtain ⟨a,ha,_,hf,_,_⟩ := h
  exact ⟨a,ha,hf⟩

/-- The initial search probability applies to the actual linked
eligibility rule and the exact prescribed search interval. -/
theorem root_seedSearch_failure_le
    (record : Set (MarkedEnvironment d)) (a length E : ℕ)
    (hrecord : linkedHistoryEvent L start a record) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    Coefficient.markedEnvironmentLaw d p
      {η | η ∈ record ∧ ((Finset.Ico a (a+length)).filter fun t =>
          η ∉ linkedSeedEligible L start t).card ≤ E ∧
        ∀ t, a ≤ t → t < a+length → η ∈ linkedSeedEligible L start t →
          η ∉ linkedMarkAtNext L start t} ≤
      Coefficient.markedEnvironmentLaw d p record * (1-ENNReal.ofReal p)^(length-E) :=
    window_noEligibleMark_le L start (linkedSeedEligible L start) record a length E hrecord
      (linkedSeedEligible_history L start) (linkedSeedEligible_fresh L start) hp

end LorentzMirror.Escape.RootLate
