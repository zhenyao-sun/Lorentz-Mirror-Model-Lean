import LorentzMirror.Escape.Coefficient.Schedule
import LorentzMirror.Escape.Coefficient.PhysicalRuns
import LorentzMirror.Escape.Retention.Trail
import Mathlib.Data.Finset.Max

open MeasureTheory
open scoped ENNReal

namespace LorentzMirror.Escape.Coefficient

def walk (s : State d) (η : MarkedEnvironment d) := stateAt (matchingField η) s

theorem SameHistory.walk_eq {s : State d} {η ξ : MarkedEnvironment d} {j : ℕ}
    (h : SameHistory s j η ξ) (k : ℕ) (hk : k ≤ j) : walk s η k = walk s ξ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have he := ih (by omega)
    have hmark := congrArg Prod.snd (h (k+1) hk)
    unfold answers at hmark
    simp only [stateAt_succ, step, matchingField] at hmark
    rw [show stateAt (matchingField η) s k = stateAt (matchingField ξ) s k from he] at hmark
    unfold walk
    simp only [stateAt_succ, step, matchingField]
    rw [show stateAt (matchingField η) s k = stateAt (matchingField ξ) s k from he, hmark]

theorem SameHistory.nextSite_eq {s : State d} {η ξ : MarkedEnvironment d} {j : ℕ}
    (h : SameHistory s j η ξ) : nextSite s η j = nextSite s ξ j := by
  simp only [nextSite, stateAt_succ, step]
  rw [show stateAt (matchingField η) s j = stateAt (matchingField ξ) s j from h.walk_eq j le_rfl]

def knownMarks (s : State d) (η : MarkedEnvironment d) (j : ℕ) : Finset (Site d) :=
  ((Finset.range (j + 1)).filter fun k => (answers s η k).1 = true).image fun k => (walk s η k).1

theorem knownMarks_mono (s : State d) (η : MarkedEnvironment d) :
    Monotone (knownMarks s η) := by
  intro j k hjk
  exact Finset.image_subset_image (Finset.filter_subset_filter _ (Finset.range_mono (by omega)))

theorem SameHistory.knownMarks_eq {s : State d} {η ξ : MarkedEnvironment d} {j : ℕ}
    (h : SameHistory s j η ξ) : knownMarks s η j = knownMarks s ξ j := by
  unfold knownMarks
  have hr : (Finset.range (j + 1)).filter (fun k => (answers s η k).1 = true) =
      (Finset.range (j + 1)).filter (fun k => (answers s ξ k).1 = true) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    exact and_congr_right fun hk => by rw [h k (by omega)]
  rw [hr]
  exact Finset.image_congr fun k hk => congrArg Prod.fst (h.walk_eq k
    (Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)))

/-- Accept a coincidence opportunity only while the mark cap still holds
and no positive directed return has yet occurred. The current query itself
is not used for either stopping test. -/
noncomputable def cappedOpportunity (s : State d) (B : ℕ) (j : ℕ) : Set (MarkedEnvironment d) :=
  {η | IsFresh s η j ∧ (knownMarks s η j).card ≤ B ∧
    (∀ k, 0 < k → k ≤ j → walk s η k ≠ s) ∧
    ∃ v ∈ insert s.1 (knownMarks s η j),
      v (walk s η j).2.1 = nextSite s η j (walk s η j).2.1}

theorem cappedOpportunity_history (s : State d) (B j : ℕ) :
    HistoryEvent s j (cappedOpportunity s B j) := by
  intro η ξ h
  have hf : IsFresh s η j ↔ IsFresh s ξ j := by
    unfold IsFresh
    rw [h.nextSite_eq]
    exact forall_congr' fun k => forall_congr' fun hk => by
      rw [show stateAt (matchingField η) s k = stateAt (matchingField ξ) s k from h.walk_eq k hk]
  change (_ ∧ _ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _ ∧ _)
  unfold cappedOpportunity at *
  change (IsFresh s η j ∧ _ ∧ _ ∧ _) ↔ (IsFresh s ξ j ∧ _ ∧ _ ∧ _)
  rw [hf, h.knownMarks_eq, h.walk_eq j le_rfl, h.nextSite_eq]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply and_congr_left
  intro _
  exact forall_congr' fun k => forall_congr' fun _ => forall_congr' fun hk => by rw [h.walk_eq k hk]

theorem cappedOpportunity_fresh (s : State d) (B j : ℕ) (η : MarkedEnvironment d)
    (h : η ∈ cappedOpportunity s B j) : IsFresh s η j := h.1

/-- On every branch of the exploration the next two numbered coincidences
are controlled at the actual markedly adapted query times. -/
theorem cappedCoincidences_numbered_le (s : State d) (B M L : ℕ) {p : ℝ}
    (hp : p ∈ Set.Icc 0 1) :
    markedEnvironmentLaw d p {η | ∃ i l : Fin L, i < l ∧
      η ∈ scheduledHit s (cappedOpportunity s B) M i ∧
      η ∈ scheduledHit s (cappedOpportunity s B) M l} ≤
      (L : ℝ≥0∞)^2 * (ENNReal.ofReal p)^2 :=
  two_scheduledHits_le s (cappedOpportunity s B) (cappedOpportunity_history s B)
    (cappedOpportunity_fresh s B) M L hp

end LorentzMirror.Escape.Coefficient
