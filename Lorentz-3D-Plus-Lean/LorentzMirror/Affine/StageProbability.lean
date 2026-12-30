import LorentzMirror.Affine.AdaptiveQueries

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators unitInterval

namespace LorentzMirror.Affine.Adaptive

variable {S : Type*} [DecidableEq S]

/-- A report at the first visit to a designated stage. This includes a
search stage started at a random time determined by old flag answers. -/
def FirstStage (score : List Bool → ℕ) (k : ℕ) (h : List Bool) : Prop :=
  score h = k ∧ ∀ j < h.length, score (h.take j) ≠ k

theorem disjoint_firstStage_reports (query : Query S) (score : List Bool → ℕ) (k : ℕ) :
    Pairwise (fun h j : {h // FirstStage score k h} =>
      Disjoint (report query h.val) (report query j.val)) := by
  intro h j hne
  rw [Set.disjoint_left]
  intro F hh hj
  have hh' : history query F h.val.length = h.val := hh
  have hj' : history query F j.val.length = j.val := hj
  apply hne
  apply Subtype.ext
  rcases lt_trichotomy h.val.length j.val.length with hlt | he | hgt
  · have ht := history_take query F hlt.le
    rw [hh', hj'] at ht
    exact (j.prop.2 _ hlt (ht.symm ▸ h.prop.1)).elim
  · exact hh'.symm.trans (he ▸ hj')
  · have ht := history_take query F hgt.le
    rw [hh', hj'] at ht
    exact (h.prop.2 _ hgt (ht.symm ▸ j.prop.1)).elim

/-- A search beginning at the first report of a stage hits one of its
history-dependent forbidden offsets with probability at most M p.
The offset is counted from the first physical site of that search,
and the proof does not charge the number of fresh steps. -/
theorem stage_forbidden_hit_le (query : Query S) (score : List Bool → ℕ) (k M : ℕ)
    (bad : List Bool → Finset ℕ) (hbad : ∀ h, (bad h).card ≤ M) (p : I) :
    let μ := Measure.infinitePi (fun _ : S ⊕ ℕ => Ber(true, false, p))
    μ (⋃ h : {h // FirstStage score k h}, ⋃ n ∈ bad h.val,
      report query (h.val ++ List.replicate n false ++ [true])) ≤
      (M : ℝ≥0∞) * ENNReal.ofReal (p : ℝ) := by
  classical
  let H := {h // FirstStage score k h}
  let μ := Measure.infinitePi (fun _ : S ⊕ ℕ => Ber(true, false, p))
  let q := (↑(unitInterval.toNNReal (σ p)) : ℝ≥0∞)
  have hq : q ≤ 1 := by
    change (↑(unitInterval.toNNReal (σ p)) : ℝ≥0∞) ≤ ↑(1 : ℝ≥0)
    exact ENNReal.coe_le_coe.2 (NNReal.coe_le_coe.1 (σ p).property.2)
  have hm (h : H) : MeasurableSet (report query h.val) := report_measurable query _
  change μ (⋃ h : H, ⋃ n ∈ bad h.val,
      report query (h.val ++ List.replicate n false ++ [true])) ≤ _
  calc
    _ ≤ ∑' h : H, μ (⋃ n ∈ bad h.val,
        report query (h.val ++ List.replicate n false ++ [true])) := measure_iUnion_le _
    _ ≤ ∑' h : H, μ (report query h.val) * ((M : ℝ≥0∞) * ENNReal.ofReal (p : ℝ)) := by
      apply ENNReal.tsum_le_tsum
      intro h
      calc
        _ ≤ ∑ n ∈ bad h.val, μ (report query (h.val ++ List.replicate n false ++ [true])) :=
          measure_biUnion_finset_le _ _
        _ ≤ ∑ _n ∈ bad h.val, μ (report query h.val) * ENNReal.ofReal (p : ℝ) := by
          apply Finset.sum_le_sum
          intro n _
          rw [ideal_first_mark_atom query h.val n p]
          change μ (report query h.val) * q ^ n * ENNReal.ofReal (p : ℝ) ≤ _
          exact mul_le_mul' (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) hq)) le_rfl
        _ ≤ _ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hc : ((bad h.val).card : ℝ≥0∞) ≤ M := by exact_mod_cast hbad h.val
          calc
            _ ≤ (M : ℝ≥0∞) * (μ (report query h.val) * ENNReal.ofReal (p : ℝ)) :=
              mul_le_mul' hc le_rfl
            _ = _ := by rw [mul_left_comm]
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_right, ← measure_iUnion (disjoint_firstStage_reports query score k) hm]
      exact mul_le_of_le_one_left (by positivity) (by simpa only [measure_univ] using measure_mono (μ := μ) (Set.subset_univ _))

/-- A per-stage timeout after L successive blanks has its geometric tail
even when the starting report and starting time are selected adaptively. -/
theorem stage_timeout_le (query : Query S) (score : List Bool → ℕ) (k L : ℕ) (p : I) :
    let μ := Measure.infinitePi (fun _ : S ⊕ ℕ => Ber(true, false, p))
    μ (⋃ h : {h // FirstStage score k h}, report query (h.val ++ List.replicate L false)) ≤
      (↑(unitInterval.toNNReal (σ p)) : ℝ≥0∞) ^ L := by
  classical
  let H := {h // FirstStage score k h}
  let μ := Measure.infinitePi (fun _ : S ⊕ ℕ => Ber(true, false, p))
  let q := (↑(unitInterval.toNNReal (σ p)) : ℝ≥0∞)
  have hf : Ber(true, false, p) {false} = q := by
    unfold q
    rw [bernoulliMeasure_apply_of_notMem_of_mem p (measurableSet_singleton false)
      (by decide : true ∉ ({false} : Set Bool)) (Set.mem_singleton false)]
  have hx (h : H) :
      μ (report query (h.val ++ List.replicate L false)) = μ (report query h.val) * q ^ L := by
    unfold μ
    rw [history_probability, history_probability]
    simp [hf]
  calc
    _ ≤ ∑' h : H, μ (report query (h.val ++ List.replicate L false)) := measure_iUnion_le _
    _ = (∑' h : H, μ (report query h.val)) * q ^ L := by simp only [hx, ENNReal.tsum_mul_right]
    _ ≤ _ := by
      rw [← measure_iUnion (disjoint_firstStage_reports query score k) (fun h =>
        report_measurable query h.val)]
      exact mul_le_of_le_one_left (by positivity) (by simpa only [measure_univ] using measure_mono (μ := μ) (Set.subset_univ _))

end LorentzMirror.Affine.Adaptive
