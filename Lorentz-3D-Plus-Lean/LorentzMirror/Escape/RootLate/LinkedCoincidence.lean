import LorentzMirror.Escape.RootLate.LinkedSchedule
import LorentzMirror.Escape.RootLate.LineQueryBudget

open scoped ENNReal Classical

namespace LorentzMirror.Escape.RootLate

open Coefficient Retention

variable {d : ℕ} {region : Finset (Site d)}
  (L : ExteriorLinks ↥region d) (start : ↥region × Port d)

theorem linkedState_history_eq {η ξ : MarkedEnvironment d} {N k : ℕ}
    (h : linkedHistory L start η ξ N) (hk : k ≤ N) :
    linkedState L start η k = linkedState L start ξ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [linkedState,linkedState, ← ih (by omega)]
    cases he : linkedState L start η k with
    | none => rfl
    | some a =>
      have hh := h k (by omega)
      have he' := (ih (by omega : k ≤ N)).symm.trans he
      unfold linkedAnswer at hh
      rw [he,he'] at hh
      change η a.1.val = ξ a.1.val at hh
      exact congrArg (fun m : MarkedSite d => L.move (a.1,m.2 a.2)) hh

noncomputable def linkedKnownMarks (η : MarkedEnvironment d) (N : ℕ) : Finset (Site d) :=
  (Finset.range N).biUnion fun k =>
    (((linkedState L start η k).filter fun x => (η x.1.val).1 = true).map
      (fun x => x.1.val)).toFinset

theorem linkedKnownMarks_history_eq {η ξ : MarkedEnvironment d} {N : ℕ}
    (h : linkedHistory L start η ξ N) :
    linkedKnownMarks L start η N = linkedKnownMarks L start ξ N := by
  unfold linkedKnownMarks
  apply Finset.biUnion_congr rfl
  intro k hk
  have hk' := Finset.mem_range.mp hk
  have he := linkedState_history_eq L start h hk'.le
  rw [← he]
  cases hz : linkedState L start η k with
  | none => rfl
  | some a =>
    have hh := h k hk'
    unfold linkedAnswer at hh
    rw [hz,← he,hz] at hh
    change η a.1.val = ξ a.1.val at hh
    simp [Option.filter,hh]

/-- A root coincidence opportunity at the actual next interior arrival.
Only a fresh nonzero site and a previously known tagged coordinate are
eligible. The origin contributes its virtual zero coordinate, without
revealing the root's matching or flag. -/
noncomputable def linkedCoincidence (B N : ℕ) : Set (MarkedEnvironment d) :=
  {η | (linkedKnownMarks L start η N).card ≤ B ∧
    ∃ x, linkedState L start η N = some x ∧ x.1.val ≠ 0 ∧
      (∀ k < N, ∀ y, linkedState L start η k = some y → y.1.val ≠ x.1.val) ∧
      (x.1.val x.2.1 = 0 ∨ ∃ z ∈ linkedKnownMarks L start η N, z x.2.1 = x.1.val x.2.1)}

theorem linkedCoincidence_history (B N : ℕ) :
    linkedHistoryEvent L start N (linkedCoincidence L start B N) := by
  intro η ξ h
  have hm := linkedKnownMarks_history_eq L start h
  have hs (k : ℕ) (hk : k ≤ N) := linkedState_history_eq L start h hk
  change ((linkedKnownMarks L start η N).card ≤ B ∧ _) ↔
    ((linkedKnownMarks L start ξ N).card ≤ B ∧ _)
  rw [hm]
  apply and_congr_right
  intro _
  apply exists_congr
  intro x
  rw [hs N le_rfl]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  rw [← hm]
  refine and_congr ?_ Iff.rfl
  apply forall_congr'
  intro k
  apply forall_congr'
  intro hk
  simp only [hs k hk.le]

theorem linkedCoincidence_fresh (B N : ℕ) (η : MarkedEnvironment d)
    (h : η ∈ linkedCoincidence L start B N) : linkedFreshLive L start η N := by
  obtain ⟨_,x,hx,_,hf,_⟩ := h
  exact ⟨x,hx,hf⟩

/-- Any predictable root stop or other predictable selection can be
imposed before numbering the linked coincidence opportunities. -/
theorem linkedCoincidence_two_le (B M K : ℕ) (gate : ℕ → Set (MarkedEnvironment d))
    (hgate : ∀ n, linkedHistoryEvent L start n (gate n)) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    let eligible := fun n => gate n ∩ linkedCoincidence L start B n
    markedEnvironmentLaw d p {η | ∃ i j : Fin K, i < j ∧
      η ∈ linkedScheduledHit L start eligible M i ∧ η ∈ linkedScheduledHit L start eligible M j} ≤
      (K:ℝ≥0∞)^2*(ENNReal.ofReal p)^2 :=
  two_linkedScheduledHits_le L start _ (fun j => (hgate j).inter (linkedCoincidence_history L start B j))
    (fun j η h => linkedCoincidence_fresh L start B j η h.2) M K hp

end LorentzMirror.Escape.RootLate
