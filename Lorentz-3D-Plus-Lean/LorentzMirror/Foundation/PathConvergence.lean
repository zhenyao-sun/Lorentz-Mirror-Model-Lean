import LorentzMirror.Foundation.Path
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.Topology.UniformSpace.CompactConvergence

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace LorentzMirror

/-- The bounded time intervals with natural endpoints suffice for testing
convergence in the full compact-open path space. -/
theorem tendsto_path_iff_forall_Iic {ι E : Type*} [UniformSpace E] {l : Filter ι}
    {f : ι → C(ℝ≥0, E)} {g : C(ℝ≥0, E)} :
    Tendsto f l (𝓝 g) ↔ ∀ k : ℕ,
      TendstoUniformlyOn (fun n t => f n t) g l (Iic (k : ℝ≥0)) := by
  rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
  refine ⟨fun h k => h _ ?_, ?_⟩
  · have he : Iic (k : ℝ≥0) = Icc (0 : ℝ≥0) (k : ℝ≥0) := by
      ext t
      simp
    rw [he]
    exact isCompact_Icc
  · intro h K hK
    obtain ⟨b, hb⟩ := hK.bddAbove
    obtain ⟨k, hk⟩ := exists_nat_gt b
    exact (h k).mono fun _ ht => (hb ht).trans hk.le

/-- A locally uniformly convergent coupling yields weak convergence on the entire
path space when both random paths are measured on the coupling space. -/
theorem tendstoInDistribution_of_ae_locallyUniformly {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
    {X : ℕ → Ω → Path d} {Y : Ω → Path d}
    (hX : ∀ n, AEMeasurable (X n) μ) (hY : AEMeasurable Y μ)
    (h : ∀ᵐ ω ∂μ, ∀ k : ℕ, TendstoUniformlyOn
      (fun n t => X n ω t) (Y ω) atTop (Iic (k : ℝ≥0))) :
    TendstoInDistribution X atTop Y (fun _ => μ) μ :=
  tendstoInDistribution_of_ae_tendsto hX hY
    (h.mono fun _ hw => tendsto_path_iff_forall_Iic.2 hw)

/-- Joint weak convergence of continuous clocks and paths passes through evaluation
of the path along its clock, in the same compact-open topology. -/
theorem tendstoInDistribution_comp_clock {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {d : ℕ} {ι : Type*} {l : Filter ι}
    {μ : ι → Measure Ω} {ν : Measure Ω'} [∀ i, IsProbabilityMeasure (μ i)]
    [IsProbabilityMeasure ν]
    {clock : ι → Ω → C(ℝ≥0, ℝ≥0)} {path : ι → Ω → Path d}
    {clockLimit : Ω' → C(ℝ≥0, ℝ≥0)} {pathLimit : Ω' → Path d}
    (h : TendstoInDistribution (fun n ω => (clock n ω, path n ω)) l
      (fun ω => (clockLimit ω, pathLimit ω)) μ ν) :
    TendstoInDistribution (fun n ω => (path n ω).comp (clock n ω)) l
      (fun ω => (pathLimit ω).comp (clockLimit ω)) μ ν :=
  h.continuous_comp ContinuousMap.continuous_comp'

end LorentzMirror
