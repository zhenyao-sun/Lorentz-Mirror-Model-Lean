import LorentzMirror.Escape.RootLate.LinkedPredictable
import LorentzMirror.Escape.Coefficient.Schedule

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace LorentzMirror.Escape.RootLate

open Coefficient Retention

variable {d : ℕ} {region : Finset (Site d)}
  (L : ExteriorLinks ↥region d) (start : ↥region × Port d)

theorem linkedScheduled_history (eligible : ℕ → Set (MarkedEnvironment d))
    (h : ∀ j, linkedHistoryEvent L start j (eligible j)) (i j : ℕ) :
    linkedHistoryEvent L start j (scheduled eligible i j) := by
  classical
  intro η ξ he
  change (η ∈ eligible j ∧ opportunityRank eligible η j = i) ↔
    (ξ ∈ eligible j ∧ opportunityRank eligible ξ j = i)
  have hr : opportunityRank eligible η j = opportunityRank eligible ξ j := by
    unfold opportunityRank
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    exact and_congr_right fun hk => (h k).mono_time hk.le he
  rw [hr, h j he]

private theorem scheduled_time_order
    (eligible : ℕ → Set (MarkedEnvironment d)) {η : MarkedEnvironment d}
    {i l j k : ℕ} (hi : η ∈ scheduled eligible i j) (hl : η ∈ scheduled eligible l k)
    (hil : i < l) : j < k := by
  rcases lt_trichotomy j k with h | rfl | h
  · exact h
  · have he := (show opportunityRank eligible η j = i from hi.2).symm.trans hl.2
    omega
  · have hh := rank_lt_of_eligible eligible hl.1 h
    rw [hi.2, hl.2] at hh
    omega

private theorem scheduled_disjoint (eligible : ℕ → Set (MarkedEnvironment d)) (i : ℕ) :
    Pairwise (fun j k : ℕ => Disjoint (scheduled eligible i j) (scheduled eligible i k)) := by
  intro j k hne
  refine Set.disjoint_left.mpr fun η hj hk => ?_
  rcases lt_or_gt_of_ne hne with h | h
  · have hh := rank_lt_of_eligible eligible hj.1 h
    rw [hj.2, hk.2] at hh
    omega
  · have hh := rank_lt_of_eligible eligible hk.1 h
    rw [hj.2, hk.2] at hh
    omega

noncomputable def linkedScheduledHit (eligible : ℕ → Set (MarkedEnvironment d))
    (M i : ℕ) : Set (MarkedEnvironment d) :=
  ⋃ j : Fin M, scheduled eligible i j ∩ linkedMarkAtNext L start j

theorem linkedScheduledHit_measurable (eligible : ℕ → Set (MarkedEnvironment d))
    (h : ∀ j, linkedHistoryEvent L start j (eligible j)) (M i : ℕ) :
    MeasurableSet (linkedScheduledHit L start eligible M i) :=
  MeasurableSet.iUnion fun j : Fin M =>
    (((linkedScheduled_history L start eligible h i j).mono_time (Nat.le_succ j.val)).inter
      (linkedMarkAtNext_history L start j)).measurableSet

theorem linkedScheduledHit_le (eligible : ℕ → Set (MarkedEnvironment d))
    (h : ∀ j, linkedHistoryEvent L start j (eligible j))
    (hf : ∀ j η, η ∈ eligible j → linkedFreshLive L start η j)
    (M i : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    markedEnvironmentLaw d p (linkedScheduledHit L start eligible M i) ≤ ENNReal.ofReal p := by
  let μ := markedEnvironmentLaw d p
  have hD : Pairwise (fun j k : Fin M => Disjoint (scheduled eligible i j) (scheduled eligible i k)) :=
    fun j k he => scheduled_disjoint eligible i (fun h' => he (Fin.ext h'))
  rw [linkedScheduledHit, measure_iUnion
    (fun j k he => (hD he).mono Set.inter_subset_left Set.inter_subset_left)
    (fun j => (((linkedScheduled_history L start eligible h i j).mono_time (Nat.le_succ j.val)).inter
      (linkedMarkAtNext_history L start j)).measurableSet)]
  simp_rw [linked_predictable_mark L start hp (linkedScheduled_history L start eligible h i _)
    (fun η hη => hf _ η hη.1), ENNReal.tsum_mul_right]
  rw [← measure_iUnion hD (fun j => (linkedScheduled_history L start eligible h i j).measurableSet)]
  apply mul_le_of_le_one_left'
  exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ

private theorem linkedHistory_truncatedHit (eligible : ℕ → Set (MarkedEnvironment d))
    (h : ∀ j, linkedHistoryEvent L start j (eligible j)) (k i : ℕ) :
    linkedHistoryEvent L start k (linkedScheduledHit L start eligible k i) := by
  intro η ξ he
  simp only [linkedScheduledHit, Set.mem_iUnion]
  exact exists_congr fun j : Fin k =>
    ((((linkedScheduled_history L start eligible h i j).mono_time (Nat.le_succ j.val)).inter
      (linkedMarkAtNext_history L start j)).mono_time j.isLt) he

/-- Earlier successes do not change the upper bound for the probability of
the later numbered query, even though the later query time is adaptive. -/
theorem linkedScheduledHit_inter_le (eligible : ℕ → Set (MarkedEnvironment d))
    (h : ∀ j, linkedHistoryEvent L start j (eligible j))
    (hf : ∀ j η, η ∈ eligible j → linkedFreshLive L start η j)
    (M i l : ℕ) (hil : i < l) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    markedEnvironmentLaw d p (linkedScheduledHit L start eligible M i ∩ linkedScheduledHit L start eligible M l) ≤
      markedEnvironmentLaw d p (linkedScheduledHit L start eligible M i) * ENNReal.ofReal p := by
  let A (k : Fin M) := scheduled eligible l k ∩ linkedScheduledHit L start eligible k i
  have hA (k : Fin M) : linkedHistoryEvent L start k (A k) :=
    (linkedScheduled_history L start eligible h l k).inter (linkedHistory_truncatedHit L start eligible h k i)
  have hfA (k : Fin M) (η : MarkedEnvironment d) (he : η ∈ A k) : linkedFreshLive L start η k :=
    hf k η he.1.1
  have hdis : Pairwise (fun j k : Fin M => Disjoint (A j) (A k)) :=
    fun j k he => (scheduled_disjoint eligible l (fun h' => he (Fin.ext h'))).mono
      Set.inter_subset_left Set.inter_subset_left
  have hE : linkedScheduledHit L start eligible M i ∩ linkedScheduledHit L start eligible M l =
      ⋃ k : Fin M, A k ∩ linkedMarkAtNext L start k := by
    ext η
    constructor
    · rintro ⟨hi, hl⟩
      obtain ⟨j,hj,hjm⟩ := Set.mem_iUnion.mp hi
      obtain ⟨k,hk,hkm⟩ := Set.mem_iUnion.mp hl
      have hjk := scheduled_time_order eligible hj hk hil
      exact Set.mem_iUnion.mpr ⟨k, ⟨hk, Set.mem_iUnion.mpr ⟨⟨j,hjk⟩,hj,hjm⟩⟩, hkm⟩
    · intro he
      obtain ⟨k,⟨hk,hi⟩,hm⟩ := Set.mem_iUnion.mp he
      obtain ⟨j,hj,hjm⟩ := Set.mem_iUnion.mp hi
      exact ⟨Set.mem_iUnion.mpr ⟨⟨j,j.isLt.trans k.isLt⟩,hj,hjm⟩, Set.mem_iUnion.mpr ⟨k,hk,hm⟩⟩
  rw [hE, measure_iUnion (fun j k he => (hdis he).mono Set.inter_subset_left Set.inter_subset_left)
    (fun k => (((hA k).mono_time (Nat.le_succ k.val)).inter (linkedMarkAtNext_history L start k)).measurableSet)]
  simp_rw [linked_predictable_mark L start hp (hA _) (hfA _), ENNReal.tsum_mul_right]
  rw [← measure_iUnion hdis fun k => (hA k).measurableSet]
  refine mul_le_mul' (measure_mono ?_) le_rfl
  intro η hη
  obtain ⟨k,_,hi⟩ := Set.mem_iUnion.mp hη
  obtain ⟨j,hj,hm⟩ := Set.mem_iUnion.mp hi
  exact Set.mem_iUnion.mpr ⟨⟨j,j.isLt.trans k.isLt⟩,hj,hm⟩

/-- Any two successes among a bounded number of predictable fresh queries
have total probability at most the square of the bound times (p^2). -/
theorem two_linkedScheduledHits_le (eligible : ℕ → Set (MarkedEnvironment d))
    (h : ∀ j, linkedHistoryEvent L start j (eligible j))
    (hf : ∀ j η, η ∈ eligible j → linkedFreshLive L start η j)
    (M B : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    markedEnvironmentLaw d p {η | ∃ i l : Fin B, i < l ∧
      η ∈ linkedScheduledHit L start eligible M i ∧ η ∈ linkedScheduledHit L start eligible M l} ≤
      (B : ℝ≥0∞)^2 * (ENNReal.ofReal p)^2 := by
  let μ := markedEnvironmentLaw d p
  apply LorentzMirror.Retention.measure_two_successes_le μ B (ENNReal.ofReal p)
    (fun i => linkedScheduledHit L start eligible M i)
    (fun i => linkedScheduledHit_measurable L start eligible h M i)
    (fun i => linkedScheduledHit_le L start eligible h hf M i hp)
  intro i l hil
  have hpair := linkedScheduledHit_inter_le L start eligible h hf M i l hil hp
  let R := linkedScheduledHit L start eligible M i
  let S := linkedScheduledHit L start eligible M l
  change μ (R ∩ S) ≤ μ R * ENNReal.ofReal p at hpair
  change μ[S | R] ≤ ENNReal.ofReal p
  by_cases hR : μ R = 0
  · have hz : μ.restrict R = 0 := Measure.restrict_eq_zero.mpr hR
    simp [ProbabilityTheory.cond, hz]
  · have he := cond_mul_eq_inter (μ := μ) (linkedScheduledHit_measurable L start eligible h M i) S
    change μ[S | R] * μ R = μ (R ∩ S) at he
    rw [← he, mul_comm (μ R)] at hpair
    exact (ENNReal.mul_le_mul_iff_left hR (measure_ne_top μ R)).mp hpair

end LorentzMirror.Escape.RootLate
