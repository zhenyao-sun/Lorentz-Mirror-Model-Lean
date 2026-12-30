import LorentzMirror.Escape.Retention.PhysicalTrailDecisionWord

namespace LorentzMirror.Retention

open LorentzMirror.Escape.Coefficient MeasureTheory
open scoped Classical ENNReal

variable {d A K : ℕ}

private theorem trailWord_marks_subset_step (word : Fin A → Port d)
    (η : MarkedEnvironment d) (s : TrailWordState d) :
    s.marks ⊆ (((trailWordOracle word).step η) s).marks := by
  by_cases h : (η (reverseState s.bond).1).1 = true <;>
    simp [ProbeOracle.step,trailWordOracle,h,Finset.subset_insert]

private theorem trailWord_marks_subset_iterate (word : Fin A → Port d)
    (η : MarkedEnvironment d) (s : State d) {m n : ℕ} (hmn : m ≤ n) :
    ((((trailWordOracle word).step η)^[m]) (trailWordStart s)).marks ⊆
      ((((trailWordOracle word).step η)^[n]) (trailWordStart s)).marks := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (trailWord_marks_subset_step word η _)

theorem trailWord_mark_count_le (word : Fin A → Port d) (s : State d)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) (N k : ℕ) :
    markedEnvironmentLaw d p {η | k ≤
      (((trailWordOracle word).step η)^[N] (trailWordStart s)).marks.card} ≤
      ENNReal.ofReal ((N.choose k : ℝ)*p^k) := by
  let o := trailWordOracle word
  have he (η : MarkedEnvironment d) :
      ((o.step η)^[N] (trailWordStart s)).marks ⊆ adaptiveDisclosedMarks (o.selector (trailWordStart s)) η N := by
    apply o.marks_subset_disclosed (marks := TrailWordState.marks) _ rfl
    intro x a
    by_cases h : a.1 = true <;> simp [o,trailWordOracle,h]
  refine (measure_mono (t := {η | k ≤
    (adaptiveDisclosedMarks (o.selector (trailWordStart s)) η N).card}) ?_).trans ?_
  · intro η hη
    exact hη.trans (Finset.card_le_card (he η))
  · simp_rw [adaptiveDisclosedMarks_card]
    exact adaptiveMark_count_binomial_le _ N k hp

/-- The actual original-mass bound for short bond-simple trails making
exactly k distinct marked arrivals. The trail may have any length up to
N and may choose its departures freely at marked sites. -/
theorem measure_exists_linkedBondTrail_exact_marks_le
    (starts : Finset (State d)) {p : ℝ} (hp : p ∈ Set.Icc 0 1) (N k : ℕ) :
    markedEnvironmentLaw d p {η | ∃ m ≤ N, ∃ trail : LinkedBondTrail d m,
      trail.state 0 ∈ starts ∧ (trail.distinctMarks η m).card = k ∧
        ∀ t : Fin m, (η (trail.state t.succ).1).1 = false →
          (trail.state t.succ).2 = (trail.state t.castSucc).2} ≤
      (starts.card : ℝ≥0∞) * ((2*d : ℕ) : ℝ≥0∞)^(d*k) *
        ENNReal.ofReal ((N.choose k : ℝ)*p^k) := by
  let E (s : starts) (w : Fin (d*k) → Port d) :=
    {η | k ≤ (((trailWordOracle w).step η)^[N] (trailWordStart s.val)).marks.card}
  calc
    _ ≤ markedEnvironmentLaw d p (⋃ s : starts, ⋃ w : Fin (d*k) → Port d, E s w) := by
      apply measure_mono
      rintro η ⟨m,hm,trail,hs,hk,hblank⟩
      obtain ⟨word,hw⟩ := trail.exists_word_replay η (d*k) (by rw [hk]) hblank
      refine Set.mem_iUnion.mpr ⟨⟨trail.state 0,hs⟩,Set.mem_iUnion.mpr ⟨word,?_⟩⟩
      have hsub := trailWord_marks_subset_iterate word η (trail.state 0) hm
      rw [hw m le_rfl] at hsub
      exact hk.ge.trans (Finset.card_le_card hsub)
    _ ≤ ∑ s : starts, ∑ w : Fin (d*k) → Port d, markedEnvironmentLaw d p (E s w) := by
      exact (measure_iUnion_fintype_le _ _).trans
        (Finset.sum_le_sum fun _ _ => measure_iUnion_fintype_le _ _)
    _ ≤ ∑ _ : starts, ∑ _ : Fin (d*k) → Port d,
        ENNReal.ofReal ((N.choose k : ℝ)*p^k) :=
      Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun w _ =>
        trailWord_mark_count_le w s.val hp N k
    _ = _ := by
      simp [Fintype.card_fun,Port,Finset.sum_const,nsmul_eq_mul,mul_assoc,
        mul_comm (d:ℝ≥0∞) 2]


/-- A bounded exploration exceeding k distinct marks has a first prefix
with exactly k. The same fixed-size word union therefore bounds the
actual threshold event. -/
theorem measure_exists_linkedBondTrail_marks_le
    (starts : Finset (State d)) {p : ℝ} (hp : p ∈ Set.Icc 0 1) (N k : ℕ) :
    markedEnvironmentLaw d p {η | ∃ m ≤ N, ∃ trail : LinkedBondTrail d m,
      trail.state 0 ∈ starts ∧ k ≤ (trail.distinctMarks η m).card ∧
        ∀ t : Fin m, (η (trail.state t.succ).1).1 = false →
          (trail.state t.succ).2 = (trail.state t.castSucc).2} ≤
      (starts.card : ℝ≥0∞) * ((2*d : ℕ) : ℝ≥0∞)^(d*k) *
        ENNReal.ofReal ((N.choose k : ℝ)*p^k) := by
  refine (measure_mono ?_).trans (measure_exists_linkedBondTrail_exact_marks_le starts hp N k)
  rintro η ⟨m,hm,trail,hs,hk,hblank⟩
  obtain ⟨n,hn,he⟩ := trail.exists_take_exact_marks η k hk
  exact ⟨n,hn.trans hm,trail.take n hn,hs,he,fun t => hblank (Fin.castLE hn t)⟩

end LorentzMirror.Retention
