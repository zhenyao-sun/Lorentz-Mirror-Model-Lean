import LorentzMirror.Escape.Coefficient.Opportunity

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace LorentzMirror.Escape.Coefficient

theorem HistoryEvent.mono_time {s : State d} {i j : ℕ} (hij : i ≤ j)
    {A : Set (MarkedEnvironment d)} (hA : HistoryEvent s i A) : HistoryEvent s j A :=
  fun {_ _} h => hA (fun k hk => h k (hk.trans hij))

theorem HistoryEvent.inter {s : State d} {j : ℕ} {A B : Set (MarkedEnvironment d)}
    (hA : HistoryEvent s j A) (hB : HistoryEvent s j B) : HistoryEvent s j (A ∩ B) :=
  fun {_ _} h => and_congr (hA h) (hB h)

theorem markAtNext_history (s : State d) (j : ℕ) : HistoryEvent s (j + 1) (markAtNext s j) := by
  intro η ξ h
  change (answers s η (j+1)).1 = true ↔ (answers s ξ (j+1)).1 = true
  rw [h _ le_rfl]

/-- Number earlier accepted queries in temporal order. A proposed query is
accepted using only the recorded history and must consult a fresh site. -/
noncomputable def opportunityRank (eligible : ℕ → Set (MarkedEnvironment d))
    (η : MarkedEnvironment d) (j : ℕ) : ℕ := by
  classical exact ((Finset.range j).filter fun k => η ∈ eligible k).card

noncomputable def scheduled (eligible : ℕ → Set (MarkedEnvironment d)) (i j : ℕ) :
    Set (MarkedEnvironment d) := {η | η ∈ eligible j ∧ opportunityRank eligible η j = i}

theorem scheduled_history (s : State d) (eligible : ℕ → Set (MarkedEnvironment d))
    (h : ∀ j, HistoryEvent s j (eligible j)) (i j : ℕ) :
    HistoryEvent s j (scheduled eligible i j) := by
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

theorem rank_lt_of_eligible
    (eligible : ℕ → Set (MarkedEnvironment d)) {η : MarkedEnvironment d}
    {j k : ℕ} (hj : η ∈ eligible j) (hjk : j < k) :
    opportunityRank eligible η j < opportunityRank eligible η k := by
  classical
  unfold opportunityRank
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨hr, hel⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Finset.mem_range.mp hr).trans hjk), hel⟩
  · intro he
    have hmem : j ∈ (Finset.range k).filter (fun x => η ∈ eligible x) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjk, hj⟩
    rw [← he] at hmem
    exact (Nat.lt_irrefl j) (Finset.mem_range.mp (Finset.mem_filter.mp hmem).1)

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

noncomputable def scheduledHit (s : State d) (eligible : ℕ → Set (MarkedEnvironment d))
    (M i : ℕ) : Set (MarkedEnvironment d) :=
  ⋃ j : Fin M, scheduled eligible i j ∩ markAtNext s j

theorem scheduledHit_measurable (s : State d) (eligible : ℕ → Set (MarkedEnvironment d))
    (h : ∀ j, HistoryEvent s j (eligible j)) (M i : ℕ) :
    MeasurableSet (scheduledHit s eligible M i) :=
  MeasurableSet.iUnion fun j : Fin M =>
    (((scheduled_history s eligible h i j).mono_time (Nat.le_succ j.val)).inter
      (markAtNext_history s j)).measurableSet

theorem scheduledHit_le (s : State d) (eligible : ℕ → Set (MarkedEnvironment d))
    (h : ∀ j, HistoryEvent s j (eligible j))
    (hf : ∀ j η, η ∈ eligible j → IsFresh s η j)
    (M i : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    markedEnvironmentLaw d p (scheduledHit s eligible M i) ≤ ENNReal.ofReal p := by
  let μ := markedEnvironmentLaw d p
  have hD : Pairwise (fun j k : Fin M => Disjoint (scheduled eligible i j) (scheduled eligible i k)) :=
    fun j k he => scheduled_disjoint eligible i (fun h' => he (Fin.ext h'))
  rw [scheduledHit, measure_iUnion
    (fun j k he => (hD he).mono Set.inter_subset_left Set.inter_subset_left)
    (fun j => (((scheduled_history s eligible h i j).mono_time (Nat.le_succ j.val)).inter
      (markAtNext_history s j)).measurableSet)]
  simp_rw [actual_fresh_mark hp (scheduled_history s eligible h i _)
    (fun η hη => hf _ η hη.1), ENNReal.tsum_mul_right]
  rw [← measure_iUnion hD (fun j => (scheduled_history s eligible h i j).measurableSet)]
  apply mul_le_of_le_one_left'
  exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ

private theorem history_truncatedHit (s : State d) (eligible : ℕ → Set (MarkedEnvironment d))
    (h : ∀ j, HistoryEvent s j (eligible j)) (k i : ℕ) :
    HistoryEvent s k (scheduledHit s eligible k i) := by
  intro η ξ he
  simp only [scheduledHit, Set.mem_iUnion]
  exact exists_congr fun j : Fin k =>
    ((((scheduled_history s eligible h i j).mono_time (Nat.le_succ j.val)).inter
      (markAtNext_history s j)).mono_time j.isLt) he

/-- Earlier successes do not change the upper bound for the probability of
the later numbered query, even though the later query time is adaptive. -/
theorem scheduledHit_inter_le (s : State d) (eligible : ℕ → Set (MarkedEnvironment d))
    (h : ∀ j, HistoryEvent s j (eligible j))
    (hf : ∀ j η, η ∈ eligible j → IsFresh s η j)
    (M i l : ℕ) (hil : i < l) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    markedEnvironmentLaw d p (scheduledHit s eligible M i ∩ scheduledHit s eligible M l) ≤
      markedEnvironmentLaw d p (scheduledHit s eligible M i) * ENNReal.ofReal p := by
  let A (k : Fin M) := scheduled eligible l k ∩ scheduledHit s eligible k i
  have hA (k : Fin M) : HistoryEvent s k (A k) :=
    (scheduled_history s eligible h l k).inter (history_truncatedHit s eligible h k i)
  have hfA (k : Fin M) (η : MarkedEnvironment d) (he : η ∈ A k) : IsFresh s η k :=
    hf k η he.1.1
  have hdis : Pairwise (fun j k : Fin M => Disjoint (A j) (A k)) :=
    fun j k he => (scheduled_disjoint eligible l (fun h' => he (Fin.ext h'))).mono
      Set.inter_subset_left Set.inter_subset_left
  have hE : scheduledHit s eligible M i ∩ scheduledHit s eligible M l =
      ⋃ k : Fin M, A k ∩ markAtNext s k := by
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
    (fun k => (((hA k).mono_time (Nat.le_succ k.val)).inter (markAtNext_history s k)).measurableSet)]
  simp_rw [actual_fresh_mark hp (hA _) (hfA _), ENNReal.tsum_mul_right]
  rw [← measure_iUnion hdis fun k => (hA k).measurableSet]
  refine mul_le_mul' (measure_mono ?_) le_rfl
  intro η hη
  obtain ⟨k,_,hi⟩ := Set.mem_iUnion.mp hη
  obtain ⟨j,hj,hm⟩ := Set.mem_iUnion.mp hi
  exact Set.mem_iUnion.mpr ⟨⟨j,j.isLt.trans k.isLt⟩,hj,hm⟩

/-- Any two successes among a bounded number of predictable fresh queries
have total probability at most the square of the bound times (p^2). -/
theorem two_scheduledHits_le (s : State d) (eligible : ℕ → Set (MarkedEnvironment d))
    (h : ∀ j, HistoryEvent s j (eligible j))
    (hf : ∀ j η, η ∈ eligible j → IsFresh s η j)
    (M B : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    markedEnvironmentLaw d p {η | ∃ i l : Fin B, i < l ∧
      η ∈ scheduledHit s eligible M i ∧ η ∈ scheduledHit s eligible M l} ≤
      (B : ℝ≥0∞)^2 * (ENNReal.ofReal p)^2 := by
  let μ := markedEnvironmentLaw d p
  apply LorentzMirror.Retention.measure_two_successes_le μ B (ENNReal.ofReal p)
    (fun i => scheduledHit s eligible M i)
    (fun i => scheduledHit_measurable s eligible h M i)
    (fun i => scheduledHit_le s eligible h hf M i hp)
  intro i l hil
  have hpair := scheduledHit_inter_le s eligible h hf M i l hil hp
  let R := scheduledHit s eligible M i
  let S := scheduledHit s eligible M l
  change μ (R ∩ S) ≤ μ R * ENNReal.ofReal p at hpair
  change μ[S | R] ≤ ENNReal.ofReal p
  by_cases hR : μ R = 0
  · have hz : μ.restrict R = 0 := Measure.restrict_eq_zero.mpr hR
    simp [ProbabilityTheory.cond, hz]
  · have he := cond_mul_eq_inter (μ := μ) (scheduledHit_measurable s eligible h M i) S
    change μ[S | R] * μ R = μ (R ∩ S) at he
    rw [← he, mul_comm (μ R)] at hpair
    exact (ENNReal.mul_le_mul_iff_left hR (measure_ne_top μ R)).mp hpair

end LorentzMirror.Escape.Coefficient
