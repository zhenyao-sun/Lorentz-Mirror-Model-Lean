import LorentzMirror.Escape.RootLate.LinkedSchedule
import LorentzMirror.Escape.RootLate.PhysicalRouting

open MeasureTheory
open scoped ENNReal Classical

namespace LorentzMirror.Escape.RootLate

open Coefficient

variable {d : ℕ} {region : Finset (Site d)}
  (L : Retention.ExteriorLinks ↥region d) (start : GridState region)

theorem opportunityRank_succ (eligible : ℕ → Set (MarkedEnvironment d))
    (η : MarkedEnvironment d) (n : ℕ) :
    opportunityRank eligible η (n+1) =
      opportunityRank eligible η n + (if η ∈ eligible n then 1 else 0) := by
  unfold opportunityRank
  rw [Finset.range_add_one,Finset.filter_insert]
  by_cases h : η ∈ eligible n
  · rw [ite_eq_left h,ite_eq_left h,Finset.card_insert_of_notMem]
    simp
  · rw [ite_eq_right h,ite_eq_right h,Nat.add_zero]

theorem opportunityRank_attained (eligible : ℕ → Set (MarkedEnvironment d))
    (η : MarkedEnvironment d) (n k : ℕ) (h : k < opportunityRank eligible η n) :
    ∃ j < n, η ∈ eligible j ∧ opportunityRank eligible η j = k := by
  induction n with
  | zero => simp [opportunityRank] at h
  | succ n ih =>
    by_cases hprev : k < opportunityRank eligible η n
    · obtain ⟨j,hj,he,hr⟩ := ih hprev
      exact ⟨j,hj.step,he,hr⟩
    · rw [opportunityRank_succ] at h
      by_cases he : η ∈ eligible n
      · exact ⟨n,Nat.lt_succ_self _,he,by simp [he] at h; omega⟩
      · simp [he] at h
        exact False.elim (hprev h)

def cleanBefore (eligible : ℕ → Set (MarkedEnvironment d)) (n : ℕ) :
    Set (MarkedEnvironment d) :=
  {η | ∀ j < n, η ∈ eligible j → η ∉ linkedMarkAtNext L start j}

theorem cleanBefore_history (eligible : ℕ → Set (MarkedEnvironment d))
    (hE : ∀ n, linkedHistoryEvent L start n (eligible n)) (n : ℕ) :
    linkedHistoryEvent L start n (cleanBefore L start eligible n) := by
  intro η ξ hh
  constructor
  · intro h j hj hξ hmark
    exact h j hj (((hE j).mono_time hj.le hh).mpr hξ)
      (((linkedMarkAtNext_history L start j).mono_time hj hh).mpr hmark)
  · intro h j hj hη hmark
    exact h j hj (((hE j).mono_time hj.le hh).mp hη)
      (((linkedMarkAtNext_history L start j).mono_time hj hh).mp hmark)

private noncomputable def cleanOpportunity (eligible : ℕ → Set (MarkedEnvironment d))
    (k j : ℕ) : Set (MarkedEnvironment d) :=
  cleanBefore L start eligible j ∩ scheduled eligible k j

private theorem rank_history_eq (eligible : ℕ → Set (MarkedEnvironment d))
    (hE : ∀ n, linkedHistoryEvent L start n (eligible n)) (j : ℕ)
    {η ξ : MarkedEnvironment d} (h : linkedHistory L start η ξ j) :
    opportunityRank eligible η j = opportunityRank eligible ξ j := by
  unfold opportunityRank
  congr 1
  ext k
  simp only [Finset.mem_filter,Finset.mem_range]
  exact and_congr_right fun hk => ((hE k).mono_time hk.le) h

private theorem cleanOpportunity_history (eligible : ℕ → Set (MarkedEnvironment d))
    (hE : ∀ n, linkedHistoryEvent L start n (eligible n)) (k j : ℕ) :
    linkedHistoryEvent L start j (cleanOpportunity L start eligible k j) := by
  intro η ξ h
  change (_ ∧ (η ∈ eligible j ∧ opportunityRank eligible η j = k)) ↔
    (_ ∧ (ξ ∈ eligible j ∧ opportunityRank eligible ξ j = k))
  rw [cleanBefore_history L start eligible hE j h,hE j h,rank_history_eq L start eligible hE j h]

theorem linked_predictable_blank {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (N : ℕ) (A : Set (MarkedEnvironment d))
    (hA : linkedHistoryEvent L start N A) (hf : ∀ η ∈ A, linkedFreshLive L start η N) :
    markedEnvironmentLaw d p (A \ linkedMarkAtNext L start N) =
      markedEnvironmentLaw d p A * (1-ENNReal.ofReal p) := by
  let μ := markedEnvironmentLaw d p
  let D := linkedMarkAtNext L start N
  have hP := linked_predictable_mark L start hp hA hf
  have hD := (linkedMarkAtNext_history L start N).measurableSet
  have he : A \ D = A \ (A ∩ D) := by ext η; simp [D]
  change μ (A \ D) = _
  rw [he,measure_sdiff Set.inter_subset_left ((hA.measurableSet).inter hD).nullMeasurableSet
    (measure_ne_top _ _),hP,ENNReal.mul_sub]
  · simp only [mul_one] <;> rfl
  · exact fun _ _ => measure_ne_top _ _

private noncomputable def blankStage (eligible : ℕ → Set (MarkedEnvironment d))
    (M k : ℕ) : Set (MarkedEnvironment d) :=
  ⋃ j : Fin M, cleanOpportunity L start eligible k j \ linkedMarkAtNext L start j

private theorem cleanOpportunity_disjoint (eligible : ℕ → Set (MarkedEnvironment d))
    (k : ℕ) : Pairwise (fun j t : ℕ => Disjoint (cleanOpportunity L start eligible k j)
      (cleanOpportunity L start eligible k t)) := by
  intro j t hne
  refine Set.disjoint_left.mpr fun η hj ht => ?_
  rcases lt_or_gt_of_ne hne with h | h
  · have hh := rank_lt_of_eligible eligible hj.2.1 h
    exact (not_lt_of_ge (ht.2.2.trans hj.2.2.symm).le) hh
  · have hh := rank_lt_of_eligible eligible ht.2.1 h
    exact (not_lt_of_ge (hj.2.2.trans ht.2.2.symm).le) hh

private theorem blankStage_factor (eligible : ℕ → Set (MarkedEnvironment d))
    (hE : ∀ n, linkedHistoryEvent L start n (eligible n))
    (hf : ∀ n η, η ∈ eligible n → linkedFreshLive L start η n)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) (M k : ℕ) :
    markedEnvironmentLaw d p (blankStage L start eligible M k) =
      markedEnvironmentLaw d p (⋃ j : Fin M, cleanOpportunity L start eligible k j) *
        (1-ENNReal.ofReal p) := by
  have hpair : Pairwise (fun j t : Fin M => Disjoint (cleanOpportunity L start eligible k j)
      (cleanOpportunity L start eligible k t)) := by
    intro j t h
    exact cleanOpportunity_disjoint L start eligible k (fun e => h (Fin.ext e))
  have hmes (j : Fin M) := (cleanOpportunity_history L start eligible hE k j).measurableSet
  unfold blankStage
  rw [measure_iUnion (fun j t h => (hpair h).mono Set.sdiff_subset Set.sdiff_subset)
    (fun j => (hmes j).diff ((linkedMarkAtNext_history L start j).measurableSet)),
    measure_iUnion hpair hmes,← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro j
  exact linked_predictable_blank L start hp j _ (cleanOpportunity_history L start eligible hE k j)
    (fun η h => hf j η h.2.1)

/-- Every fresh eligible decision in an adaptive window has the same
blank probability, including decisions selected by the previous
linked history. This is a stopped geometric failure bound. -/
theorem cleanBefore_many_eligible_le (eligible : ℕ → Set (MarkedEnvironment d))
    (hE : ∀ n, linkedHistoryEvent L start n (eligible n))
    (hf : ∀ n η, η ∈ eligible n → linkedFreshLive L start η n)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) (M k : ℕ) :
    markedEnvironmentLaw d p
      {η | η ∈ cleanBefore L start eligible M ∧ k ≤ opportunityRank eligible η M} ≤
      (1-ENNReal.ofReal p)^k := by
  have hstage (j : ℕ) :
      markedEnvironmentLaw d p (blankStage L start eligible M j) ≤ (1-ENNReal.ofReal p)^(j+1) := by
    induction j with
    | zero =>
      rw [blankStage_factor L start eligible hE hf hp]
      simpa using mul_le_mul' (prob_le_one (μ := markedEnvironmentLaw d p) (s := _))
        (show (1-ENNReal.ofReal p) ≤ _ from le_rfl)
    | succ j ih =>
      rw [blankStage_factor L start eligible hE hf hp,pow_succ]
      apply mul_le_mul' _ le_rfl
      refine (measure_mono ?_).trans ih
      intro η hη
      obtain ⟨t,ht⟩ := Set.mem_iUnion.mp hη
      have hlt : j < opportunityRank eligible η t := by
        have hh := ht.2.2
        omega
      obtain ⟨r,hrt,hr,hrank⟩ := opportunityRank_attained eligible η t j hlt
      exact Set.mem_iUnion.mpr ⟨⟨r,hrt.trans t.isLt⟩,
        ⟨⟨fun i hi => ht.1 i (hi.trans hrt),hr,hrank⟩,ht.1 r hrt hr⟩⟩
  cases k with
  | zero => simpa using prob_le_one (μ := markedEnvironmentLaw d p) (s := _)
  | succ j =>
    refine (measure_mono ?_).trans (hstage j)
    rintro η ⟨hclean,hcount⟩
    obtain ⟨r,hrM,hr,hrank⟩ := opportunityRank_attained eligible η M j (by omega)
    exact Set.mem_iUnion.mpr ⟨⟨r,hrM⟩,
      ⟨⟨fun i hi => hclean i (hi.trans hrM),hr,hrank⟩,hclean r hrM hr⟩⟩


/-- Finite geometric failure under an arbitrary earlier record. The
opportunity predicate must already enforce that same record. -/
theorem cleanBefore_many_eligible_record_le (eligible : ℕ → Set (MarkedEnvironment d))
    (hE : ∀ n, linkedHistoryEvent L start n (eligible n))
    (hf : ∀ n η, η ∈ eligible n → linkedFreshLive L start η n)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) (M k : ℕ)
    (record : Set (MarkedEnvironment d)) (hrecord : ∀ n, eligible n ⊆ record) :
    markedEnvironmentLaw d p (record ∩
      {η | η ∈ cleanBefore L start eligible M ∧ k ≤ opportunityRank eligible η M}) ≤
      markedEnvironmentLaw d p record * (1-ENNReal.ofReal p)^k := by
  let μ := markedEnvironmentLaw d p
  have hstage (j : ℕ) :
      μ (blankStage L start eligible M j) ≤ μ record * (1-ENNReal.ofReal p)^(j+1) := by
    induction j with
    | zero =>
      change markedEnvironmentLaw d p _ ≤ _
      rw [blankStage_factor L start eligible hE hf hp,pow_one]
      apply mul_le_mul' _ le_rfl
      apply measure_mono
      intro η hη
      obtain ⟨t,ht⟩ := Set.mem_iUnion.mp hη
      exact hrecord t ht.2.1
    | succ j ih =>
      change markedEnvironmentLaw d p _ ≤ _
      rw [blankStage_factor L start eligible hE hf hp,pow_succ,← mul_assoc]
      apply mul_le_mul' _ le_rfl
      refine (measure_mono ?_).trans ih
      intro η hη
      obtain ⟨t,ht⟩ := Set.mem_iUnion.mp hη
      have hlt : j < opportunityRank eligible η t := by
        have hh := ht.2.2
        omega
      obtain ⟨r,hrt,hr,hrank⟩ := opportunityRank_attained eligible η t j hlt
      exact Set.mem_iUnion.mpr ⟨⟨r,hrt.trans t.isLt⟩,
        ⟨⟨fun i hi => ht.1 i (hi.trans hrt),hr,hrank⟩,ht.1 r hrt hr⟩⟩
  cases k with
  | zero =>
    rw [pow_zero,mul_one]
    exact measure_mono Set.inter_subset_left
  | succ j =>
    refine (measure_mono ?_).trans (hstage j)
    rintro η ⟨_,hclean,hcount⟩
    obtain ⟨r,hrM,hr,hrank⟩ := opportunityRank_attained eligible η M j (by omega)
    exact Set.mem_iUnion.mpr ⟨⟨r,hrM⟩,
      ⟨⟨fun i hi => hclean i (hi.trans hrM),hr,hrank⟩,hclean r hrM hr⟩⟩

end LorentzMirror.Escape.RootLate
