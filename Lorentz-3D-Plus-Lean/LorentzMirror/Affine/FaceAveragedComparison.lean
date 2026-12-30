import LorentzMirror.Affine.FaceSectionComparison
import Mathlib.Analysis.Convex.Integral

open MeasureTheory ProbabilityTheory Set
open scoped Classical BigOperators ENNReal unitInterval

namespace LorentzMirror.Affine.Raw

open Moments Retention

noncomputable section

variable {d B : ℕ} [NeZero B] {sites : Finset (Site d)} {R : Type*}
variable [Fintype R] [Nonempty R] [MeasurableSpace R] [MeasurableSingletonClass R]

private theorem average_section_measure (ν : Measure (FaceExperiment sites)) [IsFiniteMeasure ν]
    (H : Set (FaceExperiment sites × (R × R))) (hm : MeasurableSet H) :
    (∑ rt : R × R, ν.real ((fun z => (z,rt)) ⁻¹' H)) / (Fintype.card (R × R) : ℝ) =
      (ν.prod (uniformOn (Set.univ : Set (R × R)))).real H := by
  let F (rt : R × R) := (fun z => (z,rt)) ⁻¹' H
  have hF (rt : R × R) : MeasurableSet (F rt) := (measurable_id.prodMk measurable_const) hm
  have he : H = {z : FaceExperiment sites × (R × R) | z.1 ∈ F z.2} := rfl
  conv_rhs => rw [he,Measure.real,product_uniform_sections_eq_sum ν F hF]
  simp [Measure.real,F,ENNReal.toReal_div,ENNReal.toReal_sum,measure_ne_top]

variable (corners : MarkedSample sites × CutSample sites → Finset (Site d))
variable (inside : ∀ w c, c ∈ corners w → CutVolume.cellSites c B ⊆ (sampleVolume sites w.2).sites)

def physicalCenteredBond (root : R → sites) (embed : ∀ c : CutSample sites, (sampleVolume sites c).Dart ↪ ℕ)
    (axis normal : Fin d) (p : I) (k : ℕ) (r : R) (z : FacePhysicalCoins sites) : ℝ :=
  physicalFaceScore corners inside embed axis normal (p : ℝ) k (root r) z - idealFaceMean p axis normal k

/-- Original normalized face flux minus the ideal mean, with every
geometric face label retained even if its physical path contributes zero. -/
def physicalCenteredFace (root : R → sites) (embed : ∀ c : CutSample sites, (sampleVolume sites c).Dart ↪ ℕ)
    (axis normal : Fin d) (p : I) (k : ℕ) (z : FacePhysicalCoins sites) : ℝ :=
  (∑ r : R, physicalCenteredBond corners inside root embed axis normal p k r z) / Fintype.card R

/-- The exact annealed face variance bound on the original signed
experiment. The jointly centered ideal pair has zero expectation,
and only the original four-gate failure mass enters the bound. -/
theorem physicalCenteredFace_squared_le (hd : 0 < d) (p rate : I) (hp : 0 < (p : ℝ))
    (cells : Finset (Site d)) (root : R → sites) (normal axis : Fin d) (cutoff n K k : ℕ)
    (hc : 1 < cutoff) (hn : cutoff * (4 * searchBudget d K) ≤ n) (hk : k ≤ K) (hK : 0 < K)
    (hcover : ∀ x ∈ faceInspectionRegion (fun j => (root j).val) ((K+1)*cutoff+1),
      ∃ c ∈ cells, x ∈ CutVolume.cellSites c B)
    (rank : ∀ rt : R × R, StagePort (initial (root rt.1).val (root rt.2).val normal K) ↪ ℕ)
    (embed : ∀ c : CutSample sites, (sampleVolume sites c).Dart ↪ ℕ) :
    let ν := facePhysicalCoinsLaw sites p rate
    let U := physicalCenteredFace corners inside root embed axis normal p k
    let X := physicalCenteredBond corners inside root embed axis normal p k
    let δ := ((faceExperimentLaw sites p rate).prod (uniformOn (Set.univ : Set (R × R)))).real
      (faceReplayFailure corners inside cells root normal cutoff K hc)
    let J := (∑ r : R, ∫ z, (X r z)^4 ∂ν) / (Fintype.card R : ℝ)
    let C := 32 * (4 : ℝ)^4 * ((k : ℝ)^4+1)*5^5
    (∫ z, (U z)^2 ∂ν) ≤ √δ * √(2*(J+C)) := by
  intro ν U X δ J C
  let ν₀ := faceExperimentLaw sites p rate
  let μ := ν₀.prod (uniformOn (Set.univ : Set (R × R)))
  let fail := faceReplayFailure corners inside cells root normal cutoff K hc
  let bad := toMeasurable μ fail
  let η (rt : R × R) := ν₀.real ((fun z => (z,rt)) ⁻¹' bad)
  let M (r : R) := ∫ z, (X r z)^4 ∂ν
  let Q (rt : R × R) := M rt.1 + M rt.2 + 2*C
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hm (r : R) : 0 ≤ M r := integral_nonneg fun _ => by positivity
  have hQ (rt : R × R) : 0 ≤ Q rt := add_nonneg (add_nonneg (hm _) (hm _)) (by positivity)
  have hFour : (∑ rt : R × R, η rt) / (Fintype.card (R × R) : ℝ) = δ := by
    rw [average_section_measure ν₀ bad (measurableSet_toMeasurable _ _),Measure.real,measure_toMeasurable]
    rfl
  have hl (rt : R × R) : |∫ z, X rt.1 z * X rt.2 z ∂ν| ≤ √(η rt)*√(Q rt) :=
    physicalFace_pair_section_error hd p rate hp corners inside cells root normal axis cutoff n K k hc
      hn hk hK rt hcover (rank rt) embed bad (measurableSet_toMeasurable _ _) (subset_toMeasurable _ _)
  have hPt (rt : R × R) : Integrable (fun z => X rt.1 z * X rt.2 z) ν :=
    (physicalFaceScore_payoff corners inside embed axis normal p rate k (root rt.1) (root rt.2)
      (fun z => (z.1-idealFaceMean p axis normal k)*(z.2-idealFaceMean p axis normal k))).2
  have ha (z) : (U z)^2 = (∑ rt : R × R, X rt.1 z * X rt.2 z) / (Fintype.card (R × R) : ℝ) := by
    change ((∑ r : R, X r z) / Fintype.card R)^2 = _
    rw [Fintype.card_prod,Nat.cast_mul,div_pow,pow_two,pow_two,Fintype.sum_prod_type,Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl (fun r _ => Finset.mul_sum ..)
  simp_rw [ha]
  rw [integral_div,integral_finsetSum _ (fun rt _ => hPt rt)]
  have hcard : 0 < (Fintype.card R : ℝ) := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card R)
  have hmeanQ : (∑ rt : R × R, Q rt) / (Fintype.card (R × R) : ℝ) = 2*(J+C) := by
    have h1 : (∑ rt : R × R, M rt.1) = (Fintype.card R : ℝ) * ∑ r : R, M r := by
      simp only [Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Finset.mul_sum]
    have h2 : (∑ rt : R × R, M rt.2) = (Fintype.card R : ℝ) * ∑ r : R, M r := by
      simp only [Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    simp only [Q,Finset.sum_add_distrib,h1,h2,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      Fintype.card_prod,Nat.cast_mul,J,M]
    field_simp [hcard.ne']
    ring
  calc
    _ ≤ (∑ rt : R × R, √(η rt)*√(Q rt)) / (Fintype.card (R × R) : ℝ) := by
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun rt _ =>
        (le_abs_self _).trans (hl rt))) (by positivity)
    _ ≤ _ := by
      have h := finite_mean_cauchy η Q (fun _ => ENNReal.toReal_nonneg) hQ
      rwa [hFour,hmeanQ] at h

end
end LorentzMirror.Affine.Raw
