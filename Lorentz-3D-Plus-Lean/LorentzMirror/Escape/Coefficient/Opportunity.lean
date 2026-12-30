import LorentzMirror.Escape.Coefficient.Exploration
import LorentzMirror.Escape.Retention.Predictable

open MeasureTheory
open scoped ENNReal ProbabilityTheory

namespace LorentzMirror.Escape.Coefficient

/-- Actual observations, including the initial site and the latest arrival. -/
def answers (s : State d) (η : MarkedEnvironment d) (j : ℕ) : MarkedSite d :=
  η (stateAt (matchingField η) s j).1

def SameHistory (s : State d) (j : ℕ) (η ξ : MarkedEnvironment d) : Prop :=
  ∀ k ≤ j, answers s η k = answers s ξ k

/-- An event determined by the first `j+1` complete site answers. -/
def HistoryEvent (s : State d) (j : ℕ) (A : Set (MarkedEnvironment d)) : Prop :=
  ∀ ⦃η ξ⦄, SameHistory s j η ξ → (η ∈ A ↔ ξ ∈ A)

def nextSite (s : State d) (η : MarkedEnvironment d) (j : ℕ) : Site d :=
  (stateAt (matchingField η) s (j+1)).1

def IsFresh (s : State d) (η : MarkedEnvironment d) (j : ℕ) : Prop :=
  ∀ k ≤ j, (stateAt (matchingField η) s k).1 ≠ nextSite s η j

def markAtNext (s : State d) (j : ℕ) : Set (MarkedEnvironment d) :=
  {η | (η (nextSite s η j)).1 = true}

theorem replay_of_record {s : State d} {a : ℕ → MarkedSite d} {j : ℕ} {η : MarkedEnvironment d}
    (h : η ∈ recordEvent s a j) (k : ℕ) (hk : k ≤ j) :
    replay s a k = stateAt (matchingField η) s k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [replay, ih (by omega), stateAt_succ]
    have hq := h (k+1) hk
    rw [stateAt_succ] at hq
    simp only [step, matchingField] at hq ⊢
    rw [hq]

theorem nextSite_of_record {s : State d} {a : ℕ → MarkedSite d} {j : ℕ} {η : MarkedEnvironment d}
    (h : η ∈ recordEvent s a j) : nextSite s η j = nextQuery s a j := by
  unfold nextSite nextQuery
  rw [stateAt_succ, replay_of_record h j le_rfl]
  rfl

private def extendRecord {j : ℕ} (a : Fin (j + 1) → MarkedSite d) (k : ℕ) : MarkedSite d :=
  a ⟨min k j, Nat.lt_succ_of_le (min_le_right _ _)⟩

@[simp] private theorem extendRecord_le {j k : ℕ} (a : Fin (j + 1) → MarkedSite d) (hk : k ≤ j) :
    extendRecord a k = a ⟨k, Nat.lt_succ_of_le hk⟩ := by simp [extendRecord, min_eq_left hk]

private theorem record_disjoint (s : State d) (j : ℕ) :
    Pairwise (fun a b : Fin (j + 1) → MarkedSite d =>
      Disjoint (recordEvent s (extendRecord a) j) (recordEvent s (extendRecord b) j)) := by
  intro a b hab
  refine Set.disjoint_left.mpr fun η ha hb => hab ?_
  funext k
  simpa only [extendRecord_le _ (Nat.le_of_lt_succ k.isLt)] using
    (ha k (Nat.le_of_lt_succ k.isLt)).symm.trans (hb k (Nat.le_of_lt_succ k.isLt))

private theorem record_measurable (s : State d) (j : ℕ) (a : ℕ → MarkedSite d) :
    MeasurableSet (recordEvent s a j) := by
  rw [recordEvent_eq_pi]
  exact MeasurableSet.pi (recordSites s a j).countable_toSet
    (fun x _ => measurableSet_recordSiteConstraints s a j x)

private abbrev historyRecords (s : State d) (j : ℕ) (A : Set (MarkedEnvironment d)) :=
  {a : Fin (j + 1) → MarkedSite d // ∃ η ∈ A, η ∈ recordEvent s (extendRecord a) j}

private theorem history_eq_union {s : State d} {j : ℕ} {A : Set (MarkedEnvironment d)}
    (hA : HistoryEvent s j A) :
    A = ⋃ a : historyRecords s j A, recordEvent s (extendRecord a.val) j := by
  ext η
  constructor
  · intro hη
    let a : Fin (j + 1) → MarkedSite d := fun k => answers s η k
    have ha : η ∈ recordEvent s (extendRecord a) j :=
      fun k hk => (extendRecord_le a hk).symm
    exact Set.mem_iUnion.mpr ⟨⟨a, η, hη, ha⟩, ha⟩
  · intro hη
    obtain ⟨⟨a, ξ, hξ, ha⟩, hb⟩ := Set.mem_iUnion.mp hη
    exact (hA (fun k hk => (ha k hk).trans (hb k hk).symm)).mp hξ

theorem HistoryEvent.measurableSet {s : State d} {j : ℕ} {A : Set (MarkedEnvironment d)}
    (hA : HistoryEvent s j A) : MeasurableSet A := by
  rw [history_eq_union hA]
  exact MeasurableSet.iUnion fun a => record_measurable s j (extendRecord a.val)

/-- Freshness lets the actual next marked-site query factor from any event
determined by the observed history, without independence assumptions about
the path's stopping criteria. -/
theorem actual_fresh_mark {s : State d} {j : ℕ} {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    {A : Set (MarkedEnvironment d)} (hA : HistoryEvent s j A)
    (hf : ∀ η ∈ A, IsFresh s η j) :
    markedEnvironmentLaw d p (A ∩ markAtNext s j) =
      markedEnvironmentLaw d p A * ENNReal.ofReal p := by
  let ι := historyRecords s j A
  let R : ι → Set (MarkedEnvironment d) := fun a => recordEvent s (extendRecord a.val) j
  let H : ι → Set (MarkedEnvironment d) := fun a => {η | (η (nextQuery s (extendRecord a.val) j)).1 = true}
  have hEq : A ∩ markAtNext s j = ⋃ a : ι, R a ∩ H a := by
    ext η
    constructor
    · rintro ⟨ha,hb⟩
      obtain ⟨a, h⟩ := Set.mem_iUnion.mp (history_eq_union hA ▸ ha)
      exact Set.mem_iUnion.mpr ⟨a, h, by
        change (η (nextSite s η j)).1 = true at hb
        change (η (nextQuery s (extendRecord a.val) j)).1 = true
        simpa only [nextSite_of_record h] using hb⟩
    · intro h
      obtain ⟨a, h, hh⟩ := Set.mem_iUnion.mp h
      exact ⟨(history_eq_union hA).symm ▸ Set.mem_iUnion.mpr ⟨a,h⟩,
        by change (η (nextSite s η j)).1 = true; rw [nextSite_of_record h]; exact hh⟩
  have hR : Pairwise (fun a b : ι => Disjoint (R a) (R b)) := fun a b hab =>
    record_disjoint s j (fun h => hab (Subtype.ext h))
  have hM (a : ι) : MeasurableSet (H a) :=
    (measurable_fst.comp (measurable_pi_apply _)) (measurableSet_singleton true)
  have hF (a : ι) : nextQuery s (extendRecord a.val) j ∉ recordSites s (extendRecord a.val) j := by
    obtain ⟨η, hη, ha⟩ := a.property
    intro hm
    obtain ⟨k,hk,he⟩ := Finset.mem_image.mp hm
    have hk' := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    rw [replay_of_record ha k hk', ← nextSite_of_record ha] at he
    exact hf η hη k hk' he
  rw [hEq, measure_iUnion (fun a b hab => (hR hab).mono Set.inter_subset_left Set.inter_subset_left)
    (fun a => (record_measurable s j (extendRecord a.val)).inter (hM a)),
    history_eq_union hA, measure_iUnion hR (fun a => record_measurable s j (extendRecord a.val)),
    ← ENNReal.tsum_mul_right]
  exact tsum_congr fun a => record_fresh_mark s (extendRecord a.val) j hp (hF a)

end LorentzMirror.Escape.Coefficient
