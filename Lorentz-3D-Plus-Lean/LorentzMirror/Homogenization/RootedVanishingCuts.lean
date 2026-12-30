import LorentzMirror.Moments.CutClock
import Mathlib.MeasureTheory.Constructions.UnitInterval

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal unitInterval Topology

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments

/-- One independent uniform threshold per original physical bond. -/
noncomputable def latticeThresholdLaw (d : ℕ) : Measure (PhysicalBond d → I) :=
  Measure.infinitePi fun _ => volume

instance (d : ℕ) : IsProbabilityMeasure (latticeThresholdLaw d) := by
  unfold latticeThresholdLaw
  infer_instance

noncomputable def thresholdCuts {d : ℕ} (rate : I) (u : PhysicalBond d → I) : PhysicalBond d → Bool :=
  fun e => decide (u e ≤ rate)

private theorem measurable_threshold (rate : I) : Measurable (fun u : I => decide (u ≤ rate)) := by
  classical
  have h : (fun u : I => decide (u ≤ rate)) =
      (fun u => if u ∈ Iic rate then true else false) := by
    funext u
    by_cases hu : u ≤ rate <;> simp [hu]
  rw [h]
  exact measurable_const.ite measurableSet_Iic measurable_const

private theorem threshold_map (rate : I) :
    (volume : Measure I).map (fun u => decide (u ≤ rate)) = bernoulliMeasure true false rate := by
  apply Measure.ext_of_singleton
  intro c
  rw [Measure.map_apply (measurable_threshold rate) (measurableSet_singleton c)]
  cases c
  · rw [show (fun u : I => decide (u ≤ rate)) ⁻¹' {false} = Ioi rate by
      ext u
      simp [not_le]]
    rw [unitInterval.volume_Ioi,bernoulliMeasure_apply_of_notMem_of_mem rate
      (measurableSet_singleton false) (by decide) (by simp)]
    change ENNReal.ofReal ((unitInterval.toNNReal (unitInterval.symm rate) : NNReal) : ℝ) = _
    exact ENNReal.ofReal_coe_nnreal
  · rw [show (fun u : I => decide (u ≤ rate)) ⁻¹' {true} = Iic rate by
      ext u
      simp]
    rw [unitInterval.volume_Iic,bernoulliMeasure_apply_of_mem_of_notMem rate
      (measurableSet_singleton true) (by simp) (by decide)]
    change ENNReal.ofReal ((unitInterval.toNNReal rate : NNReal) : ℝ) = _
    exact ENNReal.ofReal_coe_nnreal

theorem thresholdCuts_preserves (d : ℕ) (rate : I) :
    MeasurePreserving (thresholdCuts (d := d) rate) (latticeThresholdLaw d) (latticeCutLaw d rate) := by
  refine ⟨measurable_pi_iff.mpr (fun e =>
    (measurable_threshold rate).comp (measurable_pi_apply e)),?_⟩
  unfold latticeThresholdLaw thresholdCuts latticeCutLaw
  rw [Measure.infinitePi_map_pi _ (fun _ => measurable_threshold rate)]
  simp only [threshold_map]

/-- Along every deterministic sequence of rates tending to zero, all
named cut flags eventually vanish pointwise in the same original
threshold sample. -/
theorem ae_thresholdCuts_eventually_false (d : ℕ) (rates : ℕ → I)
    (hrates : Tendsto (fun n => (rates n : ℝ)) atTop (𝓝 0)) :
    ∀ᵐ u ∂latticeThresholdLaw d, ∀ e, ∀ᶠ n in atTop, thresholdCuts (rates n) u e = false := by
  rw [ae_all_iff]
  intro e
  have he : MeasurePreserving (fun u : PhysicalBond d → I => u e)
      (latticeThresholdLaw d) volume :=
    ⟨measurable_pi_apply e, Measure.infinitePi_map_eval _ e⟩
  have hzero : ∀ᵐ v : I ∂volume, v ∉ ({0} : Set I) := by
    rw [ae_iff]
    simpa only [Set.ofPred_mem_eq,not_not] using (measure_singleton (μ := (volume : Measure I)) 0)
  filter_upwards [he.quasiMeasurePreserving.ae hzero] with u hu
  have hp : 0 < (u e : ℝ) := by
    refine lt_of_le_of_ne (unitInterval.nonneg _) ?_
    exact fun h => hu (Set.mem_singleton_iff.mpr (Subtype.ext h.symm))
  filter_upwards [hrates.eventually_lt_const hp] with n hn
  exact decide_eq_false (not_le.mpr hn)

end LorentzMirror.Homogenization
