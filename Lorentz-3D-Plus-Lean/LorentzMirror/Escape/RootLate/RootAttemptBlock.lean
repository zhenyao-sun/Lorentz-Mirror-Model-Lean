import LorentzMirror.Escape.RootLate.WindowSeedSearch

open MeasureTheory
open scoped ENNReal Classical

namespace LorentzMirror.Escape.RootLate

open Coefficient

variable {d : ℕ} {region : Finset (Site d)}
  (L : Retention.ExteriorLinks ↥region d) (start : GridState region)

/-- Deterministic replay selects the first marked eligible arrival. -/
noncomputable def firstEligibleMark (eligible : ℕ → Set (MarkedEnvironment d)) (j : ℕ) :
    Set (MarkedEnvironment d) :=
  (cleanBefore L start eligible j ∩ eligible j) ∩ linkedMarkAtNext L start j

theorem firstEligibleMark_disjoint (eligible : ℕ → Set (MarkedEnvironment d)) :
    Pairwise (fun i j => Disjoint (firstEligibleMark L start eligible i)
      (firstEligibleMark L start eligible j)) := by
  intro i j hne
  refine Set.disjoint_left.mpr fun η hi hj => ?_
  rcases lt_or_gt_of_ne hne with h | h
  · exact hj.1.1 i h hi.1.2 hi.2
  · exact hi.1.1 j h hj.1.2 hj.2

theorem firstEligibleMark_measurable (eligible : ℕ → Set (MarkedEnvironment d))
    (hel : ∀ n, linkedHistoryEvent L start n (eligible n)) (j : ℕ) :
    MeasurableSet (firstEligibleMark L start eligible j) :=
  (((cleanBefore_history L start eligible hel j).inter (hel j)).measurableSet).inter
    (linkedMarkAtNext_history L start j).measurableSet

/-- In any finite window with a marked eligible arrival there is an
actual first attempt, regardless of how eligibility depends on past
observations. -/
theorem firstEligibleMark_exists (eligible : ℕ → Set (MarkedEnvironment d))
    {η : MarkedEnvironment d} (M : ℕ)
    (h : ∃ j < M, η ∈ eligible j ∩ linkedMarkAtNext L start j) :
    ∃ j < M, η ∈ firstEligibleMark L start eligible j := by
  classical
  let hE : ∃ j, j < M ∧ η ∈ eligible j ∩ linkedMarkAtNext L start j := h
  obtain ⟨hM,hj⟩ := Nat.find_spec hE
  refine ⟨Nat.find hE,hM,⟨⟨?_,hj.1⟩,hj.2⟩⟩
  intro i hi he hm
  exact Nat.find_min hE hi ⟨hi.trans hM,he,hm⟩

/-- A seed search block fails either before it finds a mark or on
its first selected trial. The conditional trial bound is summed on
disjoint first-attempt records, without conditioning on a later stop. -/
theorem rootAttemptBlock_failure_le (eligible : ℕ → Set (MarkedEnvironment d))
    (record : Set (MarkedEnvironment d)) (a length E : ℕ)
    (hrecord : linkedHistoryEvent L start a record)
    (hel : ∀ n, linkedHistoryEvent L start n (eligible n))
    (hf : ∀ n η, η ∈ eligible n → linkedFreshLive L start η n)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) (trialFailure : ℕ → Set (MarkedEnvironment d))
    (q : ℝ≥0∞)
    (htrial : ∀ j < a+length,
      markedEnvironmentLaw d p
        (firstEligibleMark L start (windowEligible eligible record a (a+length)) j ∩ trialFailure j) ≤
        markedEnvironmentLaw d p (firstEligibleMark L start
          (windowEligible eligible record a (a+length)) j)*q) :
    let el := windowEligible eligible record a (a+length)
    let bad := {η | η ∈ record ∧
      ((Finset.Ico a (a+length)).filter fun t => η ∉ eligible t).card ≤ E ∧
      ∀ t, a ≤ t → t < a+length → η ∈ eligible t → η ∉ linkedMarkAtNext L start t}
    markedEnvironmentLaw d p
      (bad ∪ ⋃ j : Fin (a+length), firstEligibleMark L start el j ∩ trialFailure j) ≤
        markedEnvironmentLaw d p record * ((1-ENNReal.ofReal p)^(length-E)+q) := by
  intro el bad
  let μ := markedEnvironmentLaw d p
  have hbad : μ bad ≤ μ record * (1-ENNReal.ofReal p)^(length-E) :=
    window_noEligibleMark_le L start eligible record a length E hrecord hel hf hp
  have hpair : Pairwise (fun i j : Fin (a+length) =>
      Disjoint (firstEligibleMark L start el i) (firstEligibleMark L start el j)) := by
    intro i j hij
    exact firstEligibleMark_disjoint L start el (fun he => hij (Fin.ext he))
  have hmes (j : Fin (a+length)) : MeasurableSet (firstEligibleMark L start el j) :=
    firstEligibleMark_measurable L start el (windowEligible_history L start eligible record a
      (a+length) hrecord hel) j
  have hcover : (⋃ j : Fin (a+length), firstEligibleMark L start el j) ⊆ record := by
    intro η hη
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hη
    have hh := hj.1.2
    unfold el windowEligible at hh
    split at hh
    · exact hh.1
    · exact False.elim hh
  have hsum : (∑' j : Fin (a+length), μ (firstEligibleMark L start el j)) ≤ μ record := by
    rw [← measure_iUnion hpair hmes]
    exact measure_mono hcover
  have hrest : μ (⋃ j : Fin (a+length), firstEligibleMark L start el j ∩ trialFailure j) ≤
      μ record*q := by
    calc
      _ ≤ ∑' j : Fin (a+length), μ (firstEligibleMark L start el j ∩ trialFailure j) :=
        measure_iUnion_le _
      _ ≤ ∑' j : Fin (a+length), μ (firstEligibleMark L start el j)*q :=
        ENNReal.tsum_le_tsum fun j => htrial j j.isLt
      _ ≤ _ := by rw [ENNReal.tsum_mul_right]; exact mul_le_mul' hsum le_rfl
  rw [mul_add]
  exact (measure_union_le _ _).trans (add_le_add hbad hrest)

end LorentzMirror.Escape.RootLate
