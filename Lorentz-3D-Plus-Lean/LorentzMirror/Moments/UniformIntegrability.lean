import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace LorentzMirror.Moments

variable {Ω ι E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Uniform bounds in any finite exponent above one imply uniform
integrability on a probability space. -/
theorem uniformIntegrable_one_of_eLpNorm_bound {f : ι → Ω → ℝ} {q : ℝ}
    (hq : 1 < q) (hf : ∀ i, AEStronglyMeasurable (f i) μ)
    {C : ℝ≥0} (hb : ∀ i, eLpNorm (f i) (ENNReal.ofReal q) μ ≤ C) :
    UniformIntegrable f 1 μ := by
  have hq0 : 0 ≤ q := by linarith
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hq.le
  have ht : 0 < 1 - 1 / q := by
    exact sub_pos.mpr ((div_lt_iff₀ (by positivity : 0 < q)).mpr (by simpa using hq))
  have hlocal (i : ι) (s : Set Ω) :
      eLpNorm (f i) 1 (μ.restrict s) ≤ (C : ℝ≥0∞) * μ s ^ (1 - 1 / q) := by
    calc
      _ ≤ eLpNorm (f i) (ENNReal.ofReal q) (μ.restrict s) *
            μ s ^ (1 - 1 / q) := by
        simpa only [ENNReal.toReal_one, div_one, ENNReal.toReal_ofReal hq0,
          Measure.restrict_apply_univ] using
          eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq1 (hf i).restrict
      _ ≤ _ := by
        gcongr
        exact (eLpNorm_restrict_le _ _ _ _).trans (hb i)
  refine ⟨?_, ⟨C, fun i => ?_⟩⟩
  · unfold UnifIntegrable
    have hlim := ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos (c := (C : ℝ≥0∞))
      ENNReal.coe_ne_top ht
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    · exact fun _ => bot_le
    · intro ε
      refine iSup_le fun i => iSup_le fun s => iSup_le fun hs => (hlocal i s).trans ?_
      change (C : ℝ≥0∞) * μ s ^ (1 - 1 / q) ≤ (C : ℝ≥0∞) * ε ^ (1 - 1 / q)
      gcongr
  · simpa using hlocal i Set.univ

/-- The superquadratic endpoint bound used in the cut argument suffices for
uniform integrability of squared norms. -/
theorem uniformIntegrable_sq_of_eLpNorm_bound {f : ι → Ω → E} {r : ℝ} (hr : 2 < r)
    (hf : ∀ i, AEStronglyMeasurable (f i) μ)
    {C : ℝ≥0} (hb : ∀ i, eLpNorm (f i) (ENNReal.ofReal r) μ ≤ C) :
    UniformIntegrable (fun i x => ‖f i x‖ ^ 2) 1 μ := by
  let q := r / 2
  have hq : 1 < q := by dsimp [q]; linarith
  have he : ENNReal.ofReal q * ENNReal.ofReal (2 : ℝ) = ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_mul (by linarith : 0 ≤ q)]
    congr 1
    dsimp [q]
    ring
  refine uniformIntegrable_one_of_eLpNorm_bound hq
    (fun i => (hf i).norm.pow 2) (C := C ^ 2) (fun i => ?_)
  have hnorm := eLpNorm_norm_rpow (p := ENNReal.ofReal q) (f i) (hf i)
    (by norm_num : (0 : ℝ) < 2)
  rw [he] at hnorm
  have hnorm' : eLpNorm (fun x => ‖f i x‖ ^ (2 : ℕ)) (ENNReal.ofReal q) μ =
      eLpNorm (f i) (ENNReal.ofReal r) μ ^ (2 : ℝ) := by
    simpa only [Real.rpow_two] using hnorm
  rw [hnorm']
  simpa using ENNReal.rpow_le_rpow (hb i) (by norm_num : (0 : ℝ) ≤ 2)

end LorentzMirror.Moments
