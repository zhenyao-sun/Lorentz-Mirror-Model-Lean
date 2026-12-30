import LorentzMirror.Foundation.Path
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.UniformSpace.UniformApproximation

open MeasureTheory Filter Set
open scoped Topology NNReal

namespace LorentzMirror

section ContinuousVersions

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {μ : Measure Ω}

/-- A process with measurable evaluations and almost surely continuous paths can be
realized by a measurable random continuous path on the same probability space. -/
theorem exists_pathVersion (X : ℝ≥0 → Ω → E) (hm : ∀ t, Measurable (X t))
    (hc : ∀ᵐ ω ∂μ, Continuous fun t => X t ω) :
    ∃ Y : Ω → C(ℝ≥0, E), Measurable Y ∧
      ∀ᵐ ω ∂μ, ∀ t, Y ω t = X t ω := by
  classical
  obtain ⟨bad, hsub, hbad, hzero⟩ := exists_measurable_superset_of_null (ae_iff.1 hc)
  let Y (ω : Ω) : C(ℝ≥0, E) :=
    if h : ω ∈ badᶜ then
      ⟨fun t => X t ω, by
        by_contra hn
        exact h (hsub hn)⟩
    else 0
  refine ⟨Y, ContinuousMap.measurable_iff_eval.2 fun t => ?_, ?_⟩
  · have he : (fun ω => Y ω t) = badᶜ.piecewise (X t) (fun _ => 0) := by
      funext ω
      by_cases h : ω ∈ badᶜ
      · simp only [Y, dite_eq_left h, ContinuousMap.coe_mk, Set.piecewise_eq_of_mem _ _ _ h]
      · simp only [Y, dite_eq_right h, ContinuousMap.zero_apply, Set.piecewise_eq_of_notMem _ _ _ h]
    rw [he]
    exact (hm t).piecewise hbad.compl measurable_const
  · have hae : ∀ᵐ ω ∂μ, ω ∈ badᶜ := by simp [ae_iff, hzero]
    filter_upwards [hae] with ω hω t
    simp only [Y, dite_eq_left hω, ContinuousMap.coe_mk]

end ContinuousVersions

section LocalLimits

variable {E : Type*} [MetricSpace E] [CompleteSpace E]

/-- A summable bound on successive polygonal approximations, locally in time, gives a
continuous limit with locally uniform convergence on bounded intervals. -/
theorem exists_continuous_limit_of_local_summable
    (f : ℕ → ℝ≥0 → E) (hf : ∀ n, Continuous (f n))
    (h : ∀ k : ℕ, ∃ d : ℕ → ℝ, Summable d ∧
      ∀ n t, t ≤ (k : ℝ≥0) → dist (f n t) (f (n + 1) t) ≤ d n) :
    ∃ g : C(ℝ≥0, E), ∀ k : ℕ, TendstoUniformlyOn f g atTop (Iic (k : ℝ≥0)) := by
  classical
  have hlim (t : ℝ≥0) : ∃ y, Tendsto (fun n => f n t) atTop (𝓝 y) := by
    obtain ⟨k, hk⟩ := exists_nat_gt t
    obtain ⟨d, hd, hb⟩ := h k
    exact cauchySeq_tendsto_of_complete
      (cauchySeq_of_dist_le_of_summable d (fun n => hb n t hk.le) hd)
  choose g hg using hlim
  have hu (k : ℕ) : TendstoUniformlyOn f g atTop (Iic (k : ℝ≥0)) := by
    obtain ⟨d, hd, hb⟩ := h k
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have ht := _root_.tendsto_sum_nat_add d
    filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn t ht
    have hl := dist_le_tsum_of_dist_le_of_tendsto d (fun j => hb j t ht) hd (hg t) n
    rw [dist_comm]
    exact hl.trans_lt (by simpa only [add_comm] using hn)
  have hcont : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro t
    obtain ⟨k, hk⟩ := exists_nat_gt t
    exact ((hu k).continuousOn (Frequently.of_forall fun n =>
      (hf n).continuousOn)).continuousAt (Iic_mem_nhds hk)
  exact ⟨⟨g, hcont⟩, hu⟩

end LocalLimits

end LorentzMirror
