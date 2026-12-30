import LorentzMirror.Homogenization.SpatialDepartureShift
import LorentzMirror.Homogenization.SpatialMeshTest

open MeasureTheory Set
open scoped Classical unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

/-- Exact summation by parts for the spatial step functions of the
neighbor comparison. The shift is one physical mesh step and the
normalization of the difference is the kinetic scale (ε). -/
theorem spatialAnchorDifference_integral_eq_backwardTest {d : ℕ}
    (ε : ℝ) (t : Space d) (u ψ : Space d → ℂ) (hu : Measurable u)
    (hψ : Integrable ψ) (M : ℝ) (hM : ∀ x, ‖u x‖ ≤ M) :
    (∫ x, ψ x * ((u (x+t) - u x) / (ε : ℂ))) =
      ∫ x, ((ψ (x-t) - ψ x) / (ε : ℂ)) * u x := by
  have hi : Integrable (fun x => ψ x * u (x+t)) :=
    hψ.mul_bdd (c := M) (hu.comp (measurable_id.add_const t)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => hM (x+t))
  have hj : Integrable (fun x => ψ x * u x) :=
    hψ.mul_bdd (c := M) hu.aestronglyMeasurable (Filter.Eventually.of_forall hM)
  have hk : Integrable (fun x => ψ (x-t) * u x) :=
    (hψ.comp_sub_right t).mul_bdd (c := M) hu.aestronglyMeasurable (Filter.Eventually.of_forall hM)
  have he : (∫ x, ψ x * u (x+t)) = ∫ x, ψ (x-t) * u x := by
    rw [← integral_add_right_eq_self (fun x => ψ (x-t) * u x) t (μ := volume)]
    simp only [add_sub_cancel_right]
  have hleft : (∫ x, ψ x * ((u (x+t) - u x) / (ε : ℂ))) =
      (∫ x, ψ x * u (x+t) - ψ x * u x) / (ε : ℂ) := by
    rw [← integral_div]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by ring
  have hright : (∫ x, ((ψ (x-t) - ψ x) / (ε : ℂ)) * u x) =
      (∫ x, ψ (x-t) * u x - ψ x * u x) / (ε : ℂ) := by
    rw [← integral_div]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by ring
  rw [hleft,hright,integral_sub hi hj,integral_sub hk hj,he]


variable {d b B : ℕ} [NeZero b] [NeZero B]

/-- At the actual mesh, the normalized neighbor-anchor difference
under the original whole-sample multiplier is the exact backward
test on the mixed anchor expectation. -/
theorem spatialAnchorExpectation_neighbor_integral_eq
    (L M K slope : ℝ) (rank : State d → ℕ)
    (μ : Measure (RootedSignedSample b d)) [IsProbabilityMeasure μ]
    (f : State d → ℂ) (hf : ∀ a, ‖f a‖ ≤ 1) (port : Port d) (i : Fin d)
    (ε : ℝ) (hε : 0 < ε) (Z : RootedSignedSample b d → ℂ)
    (hZ : Measurable Z) (hZb : ∀ z, ‖Z z‖ ≤ 1) (ψ : Space d → ℂ) (hψ : Integrable ψ) :
    let mesh := ε * (B : ℝ)
    let step := Port.displacement (i,true)
    let t := mesh • realSite step
    let cell (x : Space d) : Site d := fun i => ⌊x i / mesh⌋
    let U := spatialAnchorExpectation (B := B) L M K slope rank μ f port mesh Z
    let val q z := spatialAnchorValue (B := B) L M K slope rank f port q z
    (∫ x, ψ x * (∫ z, Z z * ((val (cell x + step) z - val (cell x) z) / (ε : ℂ)) ∂μ)) =
      ∫ x, ((ψ (x-t) - ψ x) / (ε : ℂ)) * U x := by
  intro mesh step t cell U val
  have hmesh : 0 < mesh := mul_pos hε (by exact_mod_cast NeZero.pos B)
  have hpoints (q : Site d) : Integrable (fun z => Z z * val q z) μ := by
    refine Integrable.of_bound (hZ.mul (measurable_spatialAnchorValue (B := B)
      L M K slope rank f port q)).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun z => ?_)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hZb z)).trans
      (norm_spatialAnchorValue_le (B := B) L M K slope rank f port q hf z)
  have hshift (x : Space d) : cell (x+t) = cell x + step :=
    spatialFloorCell_add_offset x step mesh hmesh
  calc
    _ = ∫ x, ψ x * ((U (x+t) - U x) / (ε : ℂ)) := by
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun x => congrArg (fun z => ψ x * z) ?_
      change (∫ z, Z z * ((val (cell x + step) z - val (cell x) z) / (ε : ℂ)) ∂μ) =
        ((∫ z, Z z * val (cell (x+t)) z ∂μ) - ∫ z, Z z * val (cell x) z ∂μ) / (ε : ℂ)
      simp_rw [← mul_div_assoc,mul_sub]
      rw [integral_div,integral_sub (hpoints _) (hpoints _),hshift]
    _ = _ := spatialAnchorDifference_integral_eq_backwardTest ε t U ψ
      (measurable_spatialAnchorExpectation (B := B) L M K slope rank μ f port mesh Z)
      hψ 1 (norm_spatialAnchorExpectation_le (B := B) L M K slope rank μ f port mesh Z hZb hf)

end LorentzMirror.Homogenization
