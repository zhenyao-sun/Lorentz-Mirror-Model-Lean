import LorentzMirror.Homogenization.SpatialAnchorValue
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

open MeasureTheory Set
open scoped BigOperators ENNReal NNReal

namespace LorentzMirror.Homogenization

/-- The literal floor-indexed physical cell in the weak anchor pairing
has Lebesgue volume equal to mesh width to the dimension. -/
theorem spatialAnchorCell_volume {d : ℕ} (σ : ℝ) (hσ : 0 < σ) (q : Site d) :
    volume {x : Space d | (fun i => ⌊x i / σ⌋) = q} = ENNReal.ofReal (σ ^ d) := by
  let lo (i : Fin d) : ℝ := (q i : ℝ) * σ
  let hi (i : Fin d) : ℝ := ((q i : ℝ) + 1) * σ
  let box := pi univ (fun i => Ico (lo i) (hi i))
  let f : Space d → (Fin d → ℝ) := WithLp.ofLp
  have hf : MeasurePreserving f := PiLp.volume_preserving_ofLp (Fin d)
  have hm : MeasurableSet box :=
    (measurableSet_pi (finite_univ.countable)).mpr (Or.inl fun _ _ => measurableSet_Ico)
  have he : {x : Space d | (fun i => ⌊x i / σ⌋) = q} = f ⁻¹' box := by
    ext x
    simp only [mem_ofPred_eq,funext_iff,mem_preimage,box,mem_pi,mem_univ,true_implies,mem_Ico]
    exact forall_congr' fun i => by
      rw [Int.floor_eq_iff,le_div_iff₀ hσ,div_lt_iff₀ hσ]
  have hside (i : Fin d) : hi i - lo i = σ := by
    dsimp only [hi,lo]
    ring
  rw [he, ← Measure.map_apply hf.measurable hm, hf.map_eq, Real.volume_pi_Ico,
    ENNReal.ofReal_pow hσ.le]
  simp [hside]

theorem spatialAnchorCell_volume_real {d : ℕ} (σ : ℝ) (hσ : 0 < σ) (q : Site d) :
    (volume {x : Space d | (fun i => ⌊x i / σ⌋) = q}).toReal = σ ^ d := by
  rw [spatialAnchorCell_volume σ hσ q, ENNReal.toReal_ofReal (pow_nonneg hσ.le d)]

/-- The lower corner is at most one mesh width away in each
physical coordinate. -/
theorem spatialAnchorCell_dist_corner {d : ℕ} (σ : ℝ) (hσ : 0 < σ) (q : Site d)
    (x : Space d) (hx : (fun i => ⌊x i / σ⌋) = q) :
    dist x (WithLp.toLp 2 (fun i => (q i : ℝ) * σ) : Space d) ≤ Real.sqrt d * σ := by
  have hs : Real.sqrt ((d : ℝ) * σ^2) = Real.sqrt d * σ := by
    rw [Real.sqrt_mul (by positivity : 0 ≤ (d : ℝ)), Real.sqrt_sq hσ.le]
  rw [dist_eq_norm, PiLp.norm_eq_of_L2, ← hs]
  apply Real.sqrt_le_sqrt
  have hc (i : Fin d) : ‖x i - (q i : ℝ) * σ‖ ≤ σ := by
    have hi := Int.floor_eq_iff.mp (congrFun hx i)
    have hlo := (le_div_iff₀ hσ).mp hi.1
    have hup := (div_lt_iff₀ hσ).mp hi.2
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hlo)]
    nlinarith only [hup]
  calc
    _ ≤ ∑ _ : Fin d, σ^2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hc i) 2
    _ = _ := by simp [nsmul_eq_mul]

/-- Freezing a Lipschitz spatial test at the lower physical cell corner
costs at most its mesh-scale variation times the exact cell volume. -/
theorem spatialAnchorCell_integral_error {d : ℕ} (σ : ℝ) (hσ : 0 < σ) (q : Site d)
    (g : Space d → ℂ) {C : ℝ≥0} (hg : LipschitzWith C g) :
    let cell := {x : Space d | (fun i => ⌊x i / σ⌋) = q}
    let corner : Space d := WithLp.toLp 2 (fun i => (q i : ℝ) * σ)
    ‖(∫ x in cell, g x) - (σ ^ d : ℝ) • g corner‖ ≤ (C : ℝ) * (Real.sqrt d * σ) * σ ^ d := by
  intro cell corner
  let ν : Measure (Space d) := volume.restrict cell
  have hvol : volume cell = ENNReal.ofReal (σ ^ d) := spatialAnchorCell_volume σ hσ q
  have hv : ν.real univ = σ ^ d := by
    rw [show ν = volume.restrict cell from rfl, measureReal_restrict_apply_univ]
    exact spatialAnchorCell_volume_real σ hσ q
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (by
    rw [hvol]
    exact ENNReal.ofReal_ne_top)
  have hm : MeasurableSet cell :=
    (measurable_pi_iff.mpr fun i => Int.measurable_floor.comp
      (((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 (Fin d → ℝ))).div_const σ))
      (measurableSet_singleton q)
  have hdiff : ∀ᵐ x ∂ν, ‖g x - g corner‖ ≤ (C : ℝ) * (Real.sqrt d * σ) := by
    filter_upwards [ae_restrict_mem (μ := volume) hm] with x hx
    exact (dist_eq_norm (g x) (g corner)) ▸
      hg.dist_le_mul_of_le (spatialAnchorCell_dist_corner σ hσ q x hx)
  have hI : Integrable (fun x => g x - g corner) ν :=
    Integrable.of_bound (hg.continuous.measurable.sub measurable_const).aestronglyMeasurable _ hdiff
  have hgI : Integrable g ν := by
    convert hI.add (integrable_const (g corner)) using 1
    funext x
    exact (sub_add_cancel (g x) (g corner)).symm
  have hconst : (∫ _x : Space d, g corner ∂ν) = (σ ^ d : ℝ) • g corner := by
    rw [integral_const,hv]
  change ‖(∫ x, g x ∂ν) - _‖ ≤ _
  rw [← hconst, ← integral_sub hgI (integrable_const _), ← hv]
  exact norm_integral_le_of_norm_le_const hdiff

end LorentzMirror.Homogenization
