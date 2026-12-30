import LorentzMirror.Escape.Coefficient.RegularEnvelope

open Filter MeasureTheory Set
open scoped Topology

namespace LorentzMirror.Escape.Coefficient

noncomputable section

def retainedRegularProbability {d : ℕ} (hd : 0 < d) (p : ℝ) (n : ℕ) : ℝ :=
  if 2*(n+2) ≤ shortMarkCap p then regularProbability hd p n else 0

theorem regularSum_split_at_cap {d : ℕ} (hd : 0 < d) (p : ℝ) :
    (∑' n, regularProbability hd p n) =
      (environmentLaw d p (overTurnCapEvent hd p)).toReal +
        ∑' n, retainedRegularProbability hd p n := by
  classical
  let μ := environmentLaw d p
  let R := fun n => regularReturnEvent hd (cutoff p) n
  let over := fun n : ℕ => if shortMarkCap p < 2*(n+2) then R n else ∅
  have ho : overTurnCapEvent hd p = ⋃ n, over n := by
    unfold overTurnCapEvent
    apply iUnion_congr
    intro n
    unfold over
    split <;> simp_all [R]
  have hov (n : ℕ) : over n ⊆ R n := by unfold over; split <;> simp
  have hm (n : ℕ) : MeasurableSet (over n) := by
    unfold over
    split
    · exact measurableSet_regularReturnEvent hd _ _
    · exact MeasurableSet.empty
  have hdj : Pairwise (Function.onFun Disjoint over) :=
    fun i j h => (disjoint_regularReturnEvents hd _ h).mono (hov i) (hov j)
  have hμ : μ (overTurnCapEvent hd p) = ∑' n, μ (over n) := by
    rw [ho,measure_iUnion hdj hm]
  have hs : Summable (regularProbability hd p) := by
    apply ENNReal.summable_toReal
    rw [← measure_iUnion (disjoint_regularReturnEvents hd _) (measurableSet_regularReturnEvent hd _)]
    exact measure_ne_top _ _
  let f := fun n => (μ (over n)).toReal
  let g := retainedRegularProbability hd p
  have hfr (n : ℕ) : f n ≤ regularProbability hd p n :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (hov n))
  have hg₀ (n : ℕ) : 0 ≤ g n := by
    unfold g retainedRegularProbability regularProbability
    split <;> positivity
  have hgr (n : ℕ) : g n ≤ regularProbability hd p n := by
    unfold g retainedRegularProbability
    split
    · exact le_rfl
    · exact ENNReal.toReal_nonneg
  have hf : Summable f := Summable.of_nonneg_of_le (fun _ => ENNReal.toReal_nonneg) hfr hs
  have hg : Summable g := Summable.of_nonneg_of_le hg₀ hgr hs
  rw [hμ,ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _)]
  change _ = (∑' n, f n) + ∑' n, g n
  rw [← hf.tsum_add hg]
  apply tsum_congr
  intro n
  by_cases h : 2*(n+2) ≤ shortMarkCap p
  · simp [f,g,over,h,retainedRegularProbability,regularProbability,μ,R,not_lt.mpr h]
  · simp [f,g,over,h,retainedRegularProbability,regularProbability,μ,R,lt_of_not_ge h]

theorem eventually_turnCap (n : ℕ) : ∀ᶠ p : ℝ in 𝓝[>] 0, 2*(n+2) ≤ shortMarkCap p := by
  have hlog := Real.tendsto_log_nhdsGT_zero.eventually
    (eventually_le_atBot (-(2*((n : ℝ)+2))))
  filter_upwards [hlog,self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with p hp hp₀
  have h₁ := (shortMarkCap_bounds (show 0 < p from hp₀)).1
  have h₂ := (cutoff_mul_bounds (show 0 < p from hp₀)).1
  rw [one_div,Real.log_inv,neg_sq] at h₂
  have h₃ : (2*((n:ℝ)+2)) ≤ (shortMarkCap p : ℝ) := by
    have h₄ : (↑(shortMarkCap p-1) : ℝ) ≤ shortMarkCap p := by exact_mod_cast Nat.sub_le _ _
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  exact_mod_cast h₃

/-- Capped summation keeps the physical correction uniform. The irregular
mass and the discarded turn classes are both handled before summing. -/
theorem shortReturn_limit_of_fixedClass {d : ℕ} (hd : 3 ≤ d) (h₀ : 0 < d)
    (hfixed : ∀ n, Tendsto (fun p => regularProbability h₀ p n / p) (𝓝[>] 0)
      (𝓝 (regularCoefficient d n))) :
    Tendsto (fun p => shortReturnProbability h₀ p / p) (𝓝[>] 0) (𝓝 (closureConstant d)) := by
  have hc (n : ℕ) : Tendsto (fun p => retainedRegularProbability h₀ p n / p) (𝓝[>] 0)
      (𝓝 (regularCoefficient d n)) :=
    (hfixed n).congr' ((eventually_turnCap n).mono fun p h => by simp [retainedRegularProbability,h])
  have hb : ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ n, ‖retainedRegularProbability h₀ p n / p‖ ≤ (1/4:ℝ)^n := by
    filter_upwards [eventually_capped_regularProbability_le hd h₀,
      self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with p hp hpos
    intro n
    unfold retainedRegularProbability
    split
    · rename_i h
      rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (show 0 ≤ regularProbability h₀ p n from ENNReal.toReal_nonneg) (show 0 < p from hpos).le)]
      exact hp n h
    · simp
  have hs := tendsto_tsum_of_dominated_convergence
    (summable_geometric_of_norm_lt_one (by norm_num : ‖(1/4:ℝ)‖ < 1)) hc hb
  rw [sum_regularCoefficient hd] at hs
  have hi := irregularProbability_rate h₀
  have ho := overTurnCapEvent_rate h₀
  have hl := (hi.add ho).add hs
  simp only [zero_add] at hl
  apply hl.congr
  intro p
  rw [shortReturn_decomposition h₀ p,regularSum_split_at_cap h₀ p,tsum_div_const]
  ring

end

end LorentzMirror.Escape.Coefficient
