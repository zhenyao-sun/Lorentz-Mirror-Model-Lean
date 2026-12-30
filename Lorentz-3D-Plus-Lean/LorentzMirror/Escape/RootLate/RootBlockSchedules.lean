import LorentzMirror.Escape.RootLate.EligibleBlankProduct

open MeasureTheory
open scoped Classical ENNReal

namespace LorentzMirror.Escape.RootLate

/-- Consecutive blocks of a fixed grid that fit strictly inside a
traversed decision window. The first aligned block starts after the
left end, and the last ends before the stopping decision. -/
theorem interior_aligned_blocks (start length width count : ℕ) (hw : 0 < width)
    (hsize : (count+1)*width < length) :
    let k := start/width+1
    start < k*width ∧ (k+count)*width < start+length := by
  intro k
  have hmod := Nat.mod_lt start hw
  have hdiv := Nat.mod_add_div start width
  rw [Nat.mul_comm width (start/width)] at hdiv
  have hk : k*width = start-start%width+width := by
    dsimp [k]
    rw [Nat.add_mul,Nat.one_mul]
    omega
  constructor
  · rw [hk]
    omega
  · rw [Nat.add_mul,hk]
    rw [Nat.add_mul,Nat.one_mul] at hsize
    omega

variable {Ω : Type*} [MeasurableSpace Ω]

/-- All blocks in this consecutive interval fail. -/
def allBlocksFail (failure : ℕ → Set Ω) (start count : ℕ) : Set Ω :=
  {ω | ∀ j < count, ω ∈ failure (start+j)}

theorem allBlocksFail_succ (failure : ℕ → Set Ω) (start n : ℕ) :
    allBlocksFail failure start (n+1) = allBlocksFail failure start n ∩ failure (start+n) := by
  ext ω
  constructor
  · intro h
    exact ⟨fun j hj => h j (by omega),h n (Nat.lt_succ_self _)⟩
  · intro h j hj
    by_cases he : j = n
    · simpa [he] using h.2
    · exact h.1 j (by omega)

/-- Iterate the actual, unnormalized conditional failure estimate.
The loss in each block is charged on the event of earlier failures. -/
theorem allBlocksFail_mul (μ : Measure Ω) (failure : ℕ → Set Ω) (start count : ℕ)
    (q : ℝ≥0∞)
    (hstep : ∀ n < count, μ (allBlocksFail failure start n ∩ failure (start+n)) ≤
      μ (allBlocksFail failure start n)*q) :
    μ (allBlocksFail failure start count) ≤ μ Set.univ * q^count := by
  induction count with
  | zero =>
    have h : allBlocksFail failure start 0 = Set.univ := by ext ω; simp [allBlocksFail]
    simp [h]
  | succ n ih =>
    rw [allBlocksFail_succ,pow_succ,← mul_assoc]
    exact (hstep n (Nat.lt_succ_self _)).trans
      (mul_le_mul' (ih fun k hk => hstep k (Nat.lt_succ_of_lt hk)) le_rfl)

/-- An upper bound on the probability of one missing successful
interior block sequence in any of the physical clock windows. -/
theorem anyInteriorWindowFail_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (failure : ℕ → Set Ω) (horizon width count : ℕ) (q : ℝ≥0∞)
    (hstep : ∀ start < horizon, ∀ n < count,
      μ (allBlocksFail failure (start/width+1) n ∩ failure (start/width+1+n)) ≤
        μ (allBlocksFail failure (start/width+1) n)*q) :
    μ (⋃ start ∈ Finset.range horizon, allBlocksFail failure (start/width+1) count) ≤
      (horizon : ℝ≥0∞)*q^count := by
  refine (measure_biUnion_finset_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ Finset.range horizon, q^count := by
      apply Finset.sum_le_sum
      intro start hs
      simpa using allBlocksFail_mul μ failure (start/width+1) count q
        (hstep start (Finset.mem_range.mp hs))
    _ = _ := by simp [Finset.sum_const,nsmul_eq_mul]

end LorentzMirror.Escape.RootLate
