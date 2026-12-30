import LorentzMirror.Affine.FaceAveragedComparison
import Mathlib.Analysis.Convex.Jensen

open MeasureTheory ProbabilityTheory Set
open scoped Classical BigOperators ENNReal unitInterval

namespace LorentzMirror.Affine.Raw

open Moments Retention

noncomputable section

variable {d B : ℕ} [NeZero B] {sites : Finset (Site d)} {R : Type*}
variable [Fintype R] [Nonempty R] [MeasurableSpace R] [MeasurableSingletonClass R]
variable (corners : MarkedSample sites × CutSample sites → Finset (Site d))
variable (inside : ∀ w c, c ∈ corners w → CutVolume.cellSites c B ⊆ (sampleVolume sites w.2).sites)

/-- Jensen's bound uses every actual bond under the same signed law,
regardless of the dependence between distinct bond scores. -/
theorem physicalCenteredFace_fourth (root : R → sites)
    (embed : ∀ c : CutSample sites, (sampleVolume sites c).Dart ↪ ℕ)
    (axis normal : Fin d) (p rate : I) (k : ℕ) :
    let ν := facePhysicalCoinsLaw sites p rate
    let U := physicalCenteredFace corners inside root embed axis normal p k
    let X := physicalCenteredBond corners inside root embed axis normal p k
    MemLp U 4 ν ∧ (∫ z, (U z)^4 ∂ν) ≤ (∑ r : R, ∫ z, (X r z)^4 ∂ν) / Fintype.card R := by
  intro ν U X
  have hX (r : R) : Measurable (X r) :=
    (physicalFaceScore_payoff corners inside embed axis normal p rate k (root r) (root r)
      (fun z => z.1 - idealFaceMean p axis normal k)).1
  have hX₄ (r : R) : Integrable (fun z => (X r z)^4) ν :=
    (physicalFaceScore_payoff corners inside embed axis normal p rate k (root r) (root r)
      (fun z => (z.1 - idealFaceMean p axis normal k)^4)).2
  let N : ℝ := Fintype.card R
  have hN : 0 < N := by dsimp [N]; positivity
  have hW : (∑ _ : R, N⁻¹) = 1 := by
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact mul_inv_cancel₀ hN.ne'
  have hJu z : U z ^ 4 ≤ N⁻¹ * ∑ r, (X r z)^4 := by
    have hcv : ConvexOn ℝ Set.univ (fun x : ℝ => x ^ (4 : ℕ)) :=
      Even.convexOn_pow (by decide : Even 4)
    have h := hcv.map_sum_le (t := (Finset.univ : Finset R)) (w := fun _ => N⁻¹)
      (p := fun r => X r z) (fun _ _ => inv_nonneg.mpr hN.le) hW (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul, ← Finset.mul_sum] at h
    change ((∑ r : R, X r z) / N)^4 ≤ _
    rwa [← inv_mul_eq_div]
  have hUm : Measurable U := (Finset.measurable_sum _ (fun r _ => hX r)).div measurable_const
  have hJuInt : Integrable (fun z => N⁻¹ * ∑ r, (X r z)^4) ν :=
    (integrable_finsetSum _ (fun r _ => hX₄ r)).const_mul _
  have hUint : Integrable (fun z => (U z)^4) ν :=
    hJuInt.mono' (hUm.pow_const 4).aestronglyMeasurable
      (ae_of_all _ fun z => by simpa only [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ U z ^ 4)] using hJu z)
  refine ⟨memLp_four_of_integrable_power hUm hUint, ?_⟩
  calc
    _ ≤ ∫ z, N⁻¹ * ∑ r, (X r z)^4 ∂ν := integral_mono hUint hJuInt hJu
    _ = _ := by rw [integral_const_mul,integral_finsetSum _ (fun r _ => hX₄ r),inv_mul_eq_div]

/-- The grounded route weight is sampled on the original mark and cut
table. It can depend arbitrarily on the same unsigned data that
determines the two-crossing score. -/
theorem physicalCenteredFace_weighted_le (hd : 0 < d) (p rate : I) (hp : 0 < (p : ℝ))
    (cells : Finset (Site d)) (root : R → sites) (normal axis : Fin d) (cutoff n K k : ℕ)
    (hc : 1 < cutoff) (hn : cutoff * (4 * searchBudget d K) ≤ n) (hk : k ≤ K) (hK : 0 < K)
    (hcover : ∀ x ∈ faceInspectionRegion (fun j => (root j).val) ((K+1)*cutoff+1),
      ∃ c ∈ cells, x ∈ CutVolume.cellSites c B)
    (rank : ∀ rt : R × R, StagePort (initial (root rt.1).val (root rt.2).val normal K) ↪ ℕ)
    (embed : ∀ c : CutSample sites, (sampleVolume sites c).Dart ↪ ℕ)
    (W : MarkedSample sites × CutSample sites → ℝ) (hW : ∀ w, 0 ≤ W w) :
    let ν := facePhysicalCoinsLaw sites p rate
    let U := physicalCenteredFace corners inside root embed axis normal p k
    let X := physicalCenteredBond corners inside root embed axis normal p k
    let δ := ((faceExperimentLaw sites p rate).prod (uniformOn (Set.univ : Set (R × R)))).real
      (faceReplayFailure corners inside cells root normal cutoff K hc)
    let J := (∑ r : R, ∫ z, (X r z)^4 ∂ν) / (Fintype.card R : ℝ)
    let C := 32 * (4 : ℝ)^4 * ((k : ℝ)^4+1)*5^5
    (∫ z, W z.1 * (U z)^2 ∂ν) ≤
      √(√(∫ w, (W w)^4 ∂markedFiniteLaw sites p rate) * √J) *
      √(√δ * √(2*(J+C))) := by
  intro ν U X δ J C
  let μ := markedFiniteLaw sites p rate
  have : IsProbabilityMeasure μ := by unfold μ markedFiniteLaw; infer_instance
  have hπ : MeasurePreserving (Prod.fst : FacePhysicalCoins sites → _) ν μ := measurePreserving_fst
  have hWm : Measurable W := measurable_of_countable _
  have hWp₀ := memLp_four_of_integrable_power hWm (Integrable.of_finite : Integrable (fun w => (W w)^4) μ)
  have hWp : MemLp (fun z : FacePhysicalCoins sites => W z.1) 4 ν :=
    hWp₀.comp_measurePreserving hπ
  have hW₄ : ∫ z, (W z.1)^4 ∂ν = ∫ w, (W w)^4 ∂μ := by
    rw [← hπ.map_eq,integral_map hπ.measurable.aemeasurable (hWm.pow_const 4).aestronglyMeasurable]
  have hu : MemLp U 4 ν ∧ (∫ z, (U z)^4 ∂ν) ≤ J :=
    physicalCenteredFace_fourth corners inside root embed axis normal p rate k
  obtain ⟨hU₄,hfour⟩ := hu
  letI : ENNReal.HolderTriple 4 4 2 := holder_four_four_two
  have hW₂ : MemLp (fun z : FacePhysicalCoins sites => (W z.1)^2) 2 ν := by
    simpa only [pow_two] using hWp.fun_mul hWp
  have hU₂ : MemLp (fun z => (U z)^2) 2 ν := by
    simpa only [pow_two] using hU₄.fun_mul hU₄
  have hWU : MemLp (fun z => W z.1 * |U z|) 2 ν := by
    simpa only [Real.norm_eq_abs] using hWp.fun_mul hU₄.norm
  have h := annealed_weighted_face_error (fun z : FacePhysicalCoins sites => W z.1) U
    (ae_of_all _ (fun z => hW z.1)) hW₂ (hU₄.mono_exponent (by norm_num)) hU₂ hWU
  rw [hW₄] at h
  refine h.trans (mul_le_mul ?_ (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  · exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hfour) (Real.sqrt_nonneg _))
  · exact physicalCenteredFace_squared_le corners inside hd p rate hp cells root normal axis cutoff n K k
      hc hn hk hK hcover rank embed

end
end LorentzMirror.Affine.Raw
