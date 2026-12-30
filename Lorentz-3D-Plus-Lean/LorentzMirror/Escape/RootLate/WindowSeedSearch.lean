import LorentzMirror.Escape.RootLate.RootBlockSchedules

open MeasureTheory
open scoped ENNReal Classical

namespace LorentzMirror.Escape.RootLate

open Coefficient

variable {d : ℕ} {region : Finset (Site d)}
  (L : Retention.ExteriorLinks ↥region d) (start : GridState region)

noncomputable def windowEligible (eligible : ℕ → Set (MarkedEnvironment d))
    (record : Set (MarkedEnvironment d)) (a b : ℕ) (n : ℕ) :
    Set (MarkedEnvironment d) :=
  if a ≤ n ∧ n < b then record ∩ eligible n else ∅

theorem windowEligible_history (eligible : ℕ → Set (MarkedEnvironment d))
    (record : Set (MarkedEnvironment d)) (a b : ℕ)
    (hrecord : linkedHistoryEvent L start a record)
    (hel : ∀ n, linkedHistoryEvent L start n (eligible n)) (n : ℕ) :
    linkedHistoryEvent L start n (windowEligible eligible record a b n) := by
  unfold windowEligible
  split
  · rename_i hn
    exact (hrecord.mono_time hn.1).inter (hel n)
  · intro η ξ _
    simp

theorem windowEligible_count (eligible : ℕ → Set (MarkedEnvironment d))
    (record : Set (MarkedEnvironment d)) {a b : ℕ}
    (η : MarkedEnvironment d) (hη : η ∈ record) (hab : a ≤ b) :
    opportunityRank (windowEligible eligible record a b) η b =
      (b-a)-((Finset.Ico a b).filter fun t => η ∉ eligible t).card := by
  classical
  have he : (Finset.range b).filter (fun t => η ∈ windowEligible eligible record a b t) =
      (Finset.Ico a b).filter (fun t => η ∈ eligible t) := by
    ext t
    rw [Finset.mem_filter,Finset.mem_filter,Finset.mem_Ico,Finset.mem_range]
    by_cases h : a ≤ t ∧ t < b
    · simp [windowEligible,h,h.2,hη]
    · simp [windowEligible,h]
  unfold opportunityRank
  rw [he]
  let A := (Finset.Ico a b).filter (fun t => η ∈ eligible t)
  let D := (Finset.Ico a b).filter (fun t => η ∉ eligible t)
  have hd : Disjoint A D := by
    rw [Finset.disjoint_left]
    exact fun t hA hD => (Finset.mem_filter.mp hD).2 ((Finset.mem_filter.mp hA).2)
  have hU : A ∪ D = Finset.Ico a b := by
    ext t
    simp only [A,D,Finset.mem_union,Finset.mem_filter]
    tauto
  have hsum : A.card+D.card = b-a := by
    rw [← Finset.card_union_of_disjoint hd,hU,Nat.card_Ico]
  change A.card = b-a-D.card
  omega

/-- For an actual linked clock block, condition only on its starting
record. A trajectory with at most E ineligible decisions and no
marked eligible arrival costs at most (1-p)^(length-E) times that
record's original mass. -/
theorem window_noEligibleMark_le (eligible : ℕ → Set (MarkedEnvironment d))
    (record : Set (MarkedEnvironment d)) (a length E : ℕ)
    (hrecord : linkedHistoryEvent L start a record)
    (hel : ∀ n, linkedHistoryEvent L start n (eligible n))
    (hf : ∀ n η, η ∈ eligible n → linkedFreshLive L start η n)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    markedEnvironmentLaw d p
      {η | η ∈ record ∧ ((Finset.Ico a (a+length)).filter fun t => η ∉ eligible t).card ≤ E ∧
        ∀ t, a ≤ t → t < a+length → η ∈ eligible t → η ∉ linkedMarkAtNext L start t} ≤
      markedEnvironmentLaw d p record * (1-ENNReal.ofReal p)^(length-E) := by
  let el := windowEligible eligible record a (a+length)
  have hh := cleanBefore_many_eligible_record_le L start el
    (windowEligible_history L start eligible record a (a+length) hrecord hel)
    (fun n η hn => by
      unfold el windowEligible at hn
      split at hn
      · exact hf n η hn.2
      · exact False.elim hn) hp (a+length) (length-E) record
    (fun n η hn => by
      unfold el windowEligible at hn
      split at hn
      · exact hn.1
      · exact False.elim hn)
  refine (measure_mono ?_).trans hh
  intro η h
  obtain ⟨hη,hbad,hblank⟩ := h
  refine ⟨hη,?_,?_⟩
  · intro n hn hne
    unfold el windowEligible at hne
    split at hne
    · rename_i ha
      exact hblank n ha.1 hn hne.2
    · exact False.elim hne
  · rw [windowEligible_count eligible record η hη (Nat.le_add_right _ _)]
    omega

end LorentzMirror.Escape.RootLate
