import LorentzMirror.Homogenization.RareRoot.RootedProjection
import LorentzMirror.Homogenization.RareRoot.WeightedCutCount

open Filter MeasureTheory ProbabilityTheory
open scoped Classical BigOperators ENNReal unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments

variable {b d : ℕ} [NeZero b]

/-- The cut marginal on the actual marked and signed experiment is
the original independent Bernoulli field. -/
theorem rootedSigned_cut_preserves (p : ℝ) (rate : I) :
    MeasurePreserving (fun z : RootedSignedSample b d => sampleCut z.1)
      (rootedSignedLaw b d p rate) (latticeCutLaw d rate) := by
  letI : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  letI : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  letI : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  exact (measurePreserving_snd (μ := markedEnvironmentLaw d p) (ν := latticeCutLaw d rate)).comp
    ((measurePreserving_snd (μ := gridDigitLaw b d) (ν := markedCutSampleLaw d p rate)).comp
      (measurePreserving_fst (ν := commonSignLaw d)))

/-- Exact second moment of the physical cut count on the same rooted
measure as the random amplitude discrepancy. -/
theorem rootedSigned_cutCount_secondMoment (p : ℝ) (rate : I) (W : Finset (PhysicalBond d)) :
    (∫ z : RootedSignedSample b d, (weightedCutCount W (fun _ => 1) (sampleCut z.1))^2
        ∂rootedSignedLaw b d p rate) =
      (W.card : ℝ)*(rate : ℝ)*(1-(rate : ℝ)) + ((W.card : ℝ)*(rate : ℝ))^2 := by
  let G := weightedCutCount W (fun _ => 1)
  have hG : MemLp G 2 (latticeCutLaw d rate) := by
    have he : G = ∑ a ∈ W, (fun z => (1 : ℝ)*cutBit a z) := by
      funext z
      simp only [G,weightedCutCount,Finset.sum_apply]
    rw [he]
    exact memLp_finsetSum' W fun a _ => (cutBit_memLp a rate).const_mul 1
  have hmG : Measurable G := Finset.measurable_sum W fun a _ => (measurable_cutBit a).const_mul 1
  have hp := rootedSigned_cut_preserves (b := b) (d := d) p rate
  have h := integral_map (μ := rootedSignedLaw b d p rate) hp.measurable.aemeasurable (hmG.pow_const 2).aestronglyMeasurable
  rw [hp.map_eq] at h
  change (∫ z, (G z)^2 ∂latticeCutLaw d rate) =
    (∫ z : RootedSignedSample b d, (G (sampleCut z.1))^2 ∂rootedSignedLaw b d p rate) at h
  rw [← h]
  have hv := weightedCutCount_variance W (fun _ => 1) rate
  have hm := weightedCutCount_mean W (fun _ => 1) rate
  change Var[G; latticeCutLaw d rate] = _ at hv
  change (∫ z, G z ∂latticeCutLaw d rate) = _ at hm
  rw [variance_eq_sub hG,hm] at hv
  simp only [one_pow,Finset.sum_const,nsmul_eq_mul,mul_one,Pi.pow_apply] at hv
  nlinarith


/-- Cauchy--Schwarz compares a nonnegative amplitude discrepancy
with the actual count of all original cuts, on their joint law.
A source-gate count is dominated by this physical Bernoulli count. -/
theorem rootedSigned_amplitude_cutCount_le (p : ℝ) (rate : I) (W : Finset (PhysicalBond d))
    (G : RootedSignedSample b d → ℝ) (hG : MemLp G 2 (rootedSignedLaw b d p rate))
    (hG₀ : ∀ z, 0 ≤ G z) :
    (∫ z, G z * weightedCutCount W (fun _ => 1) (sampleCut z.1) ∂rootedSignedLaw b d p rate) ≤
      Real.sqrt (∫ z, (G z)^2 ∂rootedSignedLaw b d p rate) *
        Real.sqrt ((W.card : ℝ)*(rate : ℝ)*(1-(rate : ℝ)) + ((W.card : ℝ)*(rate : ℝ))^2) := by
  let μ := rootedSignedLaw b d p rate
  let Y (z : RootedSignedSample b d) := weightedCutCount W (fun _ => 1) (sampleCut z.1)
  have hy : MemLp (weightedCutCount W (fun _ => 1)) 2 (latticeCutLaw d rate) := by
    have he : weightedCutCount W (fun _ => (1 : ℝ)) = ∑ a ∈ W, (fun z => (1 : ℝ)*cutBit a z) := by
      funext z
      simp only [weightedCutCount,Finset.sum_apply]
    rw [he]
    exact memLp_finsetSum' W fun a _ => (cutBit_memLp a rate).const_mul 1
  have hY : MemLp Y 2 μ := hy.comp_measurePreserving (rootedSigned_cut_preserves p rate)
  have hf : ∀ z, 0 ≤ Y z := fun z => Finset.sum_nonneg fun a _ => mul_nonneg zero_le_one (by
    simp only [cutBit]; split <;> norm_num)
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall hG₀) (Eventually.of_forall hf)
    (by simpa using hG) (by simpa using hY)
  have h' : (∫ z, G z*Y z ∂μ) ≤ Real.sqrt (∫ z, (G z)^2 ∂μ) * Real.sqrt (∫ z, (Y z)^2 ∂μ) := by
    simpa only [Real.rpow_two,Real.sqrt_eq_rpow] using h
  exact h'.trans_eq (by rw [rootedSigned_cutCount_secondMoment p rate W])

end LorentzMirror.Homogenization
