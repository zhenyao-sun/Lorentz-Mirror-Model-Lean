import LorentzMirror.Escape.Coefficient.CappedExploration
import Mathlib.Data.Finset.Powerset

open MeasureTheory
open scoped ENNReal BigOperators

namespace LorentzMirror.Escape.Coefficient

noncomputable section
open Classical

theorem isFresh_history (s : State d) (j : ℕ) :
    HistoryEvent s j {η | IsFresh s η j} := by
  intro η ξ h
  change IsFresh s η j ↔ IsFresh s ξ j
  unfold IsFresh
  rw [h.nextSite_eq]
  exact forall_congr' fun k => forall_congr' fun hk => by
    rw [show stateAt (matchingField η) s k = stateAt (matchingField ξ) s k from h.walk_eq k hk]

def freshSuccess (s : State d) (j : ℕ) : Set (MarkedEnvironment d) :=
  {η | IsFresh s η j} ∩ markAtNext s j

theorem freshSuccess_history (s : State d) (j : ℕ) : HistoryEvent s (j+1) (freshSuccess s j) :=
  ((isFresh_history s j).mono_time (Nat.le_succ j)).inter (markAtNext_history s j)

def jointSuccess (s : State d) (T : Finset ℕ) : Set (MarkedEnvironment d) :=
  {η | ∀ j ∈ T, η ∈ freshSuccess s j}

theorem jointSuccess_history (s : State d) (T : Finset ℕ) (j : ℕ) (hT : ∀ k ∈ T, k < j) :
    HistoryEvent s j (jointSuccess s T) := by
  intro η ξ h
  change (∀ k ∈ T, η ∈ freshSuccess s k) ↔ _
  exact forall_congr' fun k => forall_congr' fun hk =>
    ((freshSuccess_history s k).mono_time (hT k hk)) h

/-- Joint success at any prescribed deterministic times costs at most one
factor of the density per fresh query. -/
theorem jointSuccess_le (s : State d) (T : Finset ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    markedEnvironmentLaw d p (jointSuccess s T) ≤ (ENNReal.ofReal p)^T.card := by
  induction T using Finset.induction_on_max with
  | empty =>
    rw [show jointSuccess s ∅ = Set.univ by ext η; simp [jointSuccess], measure_univ,
      Finset.card_empty, pow_zero]
  | insert j T hT ih =>
    have hj : j ∉ T := fun he => Nat.lt_irrefl j (hT j he)
    let A : Set (MarkedEnvironment d) := jointSuccess s T ∩ {η | IsFresh s η j}
    have hA : HistoryEvent s j A := (jointSuccess_history s T j hT).inter (isFresh_history s j)
    have he : jointSuccess s (insert j T) = A ∩ markAtNext s j := by
      ext η
      simp [jointSuccess, A, freshSuccess, and_assoc, and_left_comm, and_comm, Finset.forall_mem_insert]
    rw [he, actual_fresh_mark hp hA (fun η he => he.2), Finset.card_insert_of_notMem hj, pow_succ]
    exact mul_le_mul' ((measure_mono Set.inter_subset_left).trans ih) le_rfl

def freshSuccessTimes (s : State d) (η : MarkedEnvironment d) (M : ℕ) : Finset ℕ :=
  (Finset.range M).filter fun j => η ∈ freshSuccess s j

/-- The binomial union bound for the number of discoveries after time zero. -/
theorem freshSuccessTimes_tail (s : State d) (M k : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    markedEnvironmentLaw d p {η | k ≤ (freshSuccessTimes s η M).card} ≤
      ((M.choose k : ℕ) : ℝ≥0∞) * (ENNReal.ofReal p)^k := by
  let U := (Finset.range M).powersetCard k
  have he : {η | k ≤ (freshSuccessTimes s η M).card} =
      ⋃ T : U, jointSuccess s T.val := by
    ext η
    constructor
    · intro hη
      obtain ⟨T, hT, hc⟩ := Finset.exists_subset_card_eq hη
      refine Set.mem_iUnion.mpr ⟨⟨T,Finset.mem_powersetCard.mpr
        ⟨hT.trans (Finset.filter_subset _ _), hc⟩⟩, ?_⟩
      exact fun j hj => (Finset.mem_filter.mp (hT hj)).2
    · intro hη
      obtain ⟨⟨T,hT⟩,h⟩ := Set.mem_iUnion.mp hη
      obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hT
      rw [← hc]
      exact Finset.card_le_card (fun j hj => Finset.mem_filter.mpr ⟨hs hj,h j hj⟩)
  rw [he]
  calc
    _ ≤ ∑ T : U, markedEnvironmentLaw d p (jointSuccess s T.val) :=
      measure_iUnion_fintype_le _ _
    _ ≤ ∑ _ : U, (ENNReal.ofReal p)^k := Finset.sum_le_sum fun T _ => by
      have hT := jointSuccess_le s T.val hp
      rwa [(Finset.mem_powersetCard.mp T.property).2] at hT
    _ = _ := by simp [U, Finset.card_powersetCard, nsmul_eq_mul]

theorem knownMarks_succ (s : State d) (η : MarkedEnvironment d) (j : ℕ) :
    knownMarks s η (j+1) = if (η (nextSite s η j)).1 = true then
        insert (nextSite s η j) (knownMarks s η j) else knownMarks s η j := by
  unfold knownMarks nextSite answers walk
  rw [Finset.range_add_one (n := j+1), Finset.filter_insert]
  split <;> simp

theorem knownMarks_card_le (s : State d) (η : MarkedEnvironment d) (M : ℕ) :
    (knownMarks s η M).card ≤ (freshSuccessTimes s η M).card + 1 := by
  induction M with
  | zero =>
    unfold knownMarks
    have h := Finset.card_image_le (s := (Finset.range 1).filter
      fun k => (answers s η k).1 = true) (f := fun k => (walk s η k).1)
    exact h.trans (by simpa [freshSuccessTimes] using
      Finset.card_le_card (Finset.filter_subset (fun k => (answers s η k).1 = true) (Finset.range 1)))
  | succ j ih =>
    rw [knownMarks_succ]
    have hs : freshSuccessTimes s η (j+1) =
        if η ∈ freshSuccess s j then insert j (freshSuccessTimes s η j)
        else freshSuccessTimes s η j := by
      unfold freshSuccessTimes
      rw [Finset.range_add_one (n := j), Finset.filter_insert]
    rw [hs]
    by_cases hf : IsFresh s η j <;> by_cases hm : (η (nextSite s η j)).1 = true
    · have h : η ∈ freshSuccess s j := ⟨hf,hm⟩
      rw [ite_eq_left hm, ite_eq_left h, Finset.card_insert_of_notMem (show j ∉ freshSuccessTimes s η j from fun hj => (Nat.lt_irrefl j) (Finset.mem_range.mp (Finset.mem_filter.mp hj).1))]
      have hb := Finset.card_insert_le (nextSite s η j) (knownMarks s η j)
      omega
    · have h : η ∉ freshSuccess s j := fun h => hm h.2
      rwa [ite_eq_right hm, ite_eq_right h]
    · have h : η ∉ freshSuccess s j := fun h => hf h.1
      rw [ite_eq_left hm, ite_eq_right h, Finset.insert_eq_of_mem]
      · exact ih
      · simp only [IsFresh, not_forall, not_not] at hf
        obtain ⟨k,hk,he⟩ := hf
        exact Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk), by
            change (η (stateAt (matchingField η) s k).1).1 = true
            rw [he]; exact hm⟩, he⟩
    · have h : η ∉ freshSuccess s j := fun h => hm h.2
      rwa [ite_eq_right hm, ite_eq_right h]

theorem knownMarks_tail (s : State d) (M k : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    markedEnvironmentLaw d p {η | k+1 ≤ (knownMarks s η M).card} ≤
      ((M.choose k : ℕ) : ℝ≥0∞) * (ENNReal.ofReal p)^k := by
  apply (measure_mono (t := {η | k ≤ (freshSuccessTimes s η M).card}) ?_).trans
    (freshSuccessTimes_tail s M k hp)
  intro η hη
  have h := knownMarks_card_le s η M
  change k+1 ≤ (knownMarks s η M).card at hη
  change k ≤ (freshSuccessTimes s η M).card
  omega

end

end LorentzMirror.Escape.Coefficient
