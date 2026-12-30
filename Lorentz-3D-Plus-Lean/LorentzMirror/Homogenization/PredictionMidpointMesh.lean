import LorentzMirror.Moments.PhysicalStoppedFourier
import LorentzMirror.Moments.FixedDirectionTightness
import LorentzMirror.Homogenization.PredictionPhysicalExit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

open scoped RealInnerProductSpace NNReal

namespace LorentzMirror.Homogenization
open Moments
noncomputable section
variable {d : ℕ}

/-- A global phase comparison, applicable uniformly over all clock values. -/
theorem norm_spatialPhase_sub_le (ξ x y : Space d) :
    ‖spatialPhase ξ x - spatialPhase ξ y‖ ≤ ‖ξ‖ * ‖x-y‖ := by
  have hadd : spatialPhase ξ x = spatialPhase ξ y * spatialPhase ξ (x-y) := by
    unfold spatialPhase
    rw [← Complex.exp_add,inner_sub_right]
    push_cast
    congr 1
    ring
  rw [hadd,← mul_sub_one, norm_mul, norm_spatialPhase, one_mul]
  refine le_trans ?_ (abs_real_inner_le_norm _ _)
  unfold spatialPhase
  rw [mul_comm]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- The two midpoint endpoints and the two vertex endpoints differ in
their increments by at most one scaled lattice unit. The estimate
holds uniformly over the starting direction and the clock times. -/
theorem norm_predictionMidpointPhase_sub_centeredMesh_le (p : ℝ)
    (N : ℕ) (hN : N ≠ 0) (z : CenteredState d) (ξ : Space d) (j k : ℕ) :
    let scaling := Real.sqrt (p / (N : ℝ))
    let w := centeredInterpolatedPath p N z
    let q n := stateAt z.1 (0,z.2) n
    ‖predictionMidpointPhase (scaling • ξ) (q j) (q (j+k)) -
      spatialPhase ξ (w ((↑(j+k) : ℝ≥0) / ↑N) - w ((↑j : ℝ≥0) / ↑N))‖ ≤
      ‖ξ‖ * scaling := by
  intro scaling w q
  have hp : predictionMidpointPhase (scaling • ξ) (q j) (q (j+k)) =
      spatialPhase ξ (scaling • (bondMidpoint (q (j+k)) - bondMidpoint (q j))) := by
    unfold predictionMidpointPhase spatialPhase
    rw [real_inner_smul_left,real_inner_smul_right]
  have hmesh (n : ℕ) : w ((n : ℝ≥0)/N) = scaling • realSite (q n).1 := by
    change scaling • linearAt (stationaryVertex z) ((N : ℝ≥0)*((n:ℝ≥0)/N)) = _
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN),linearAt_natCast]
    rfl
  rw [hp,hmesh,hmesh,← smul_sub]
  refine (norm_spatialPhase_sub_le _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),← mul_one scaling]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  rw [norm_sub_rev]
  have he : (realSite (q (j+k)).1 - realSite (q j).1) -
      (bondMidpoint (q (j+k)) - bondMidpoint (q j)) =
      (bondMidpoint (q j) - realSite (q j).1) -
      (bondMidpoint (q (j+k)) - realSite (q (j+k)).1) := by abel
  rw [he]
  exact (norm_sub_le _ _).trans (by rw [norm_bondMidpoint_sub_site, norm_bondMidpoint_sub_site]; norm_num)

/-- The same estimate holds on the exact fixed-initial-direction path
law used in the diffusion target. -/
theorem norm_predictionMidpointPhase_sub_mesh_le (p : ℝ) (hd : 0 < d)
    (N : ℕ) (hN : N ≠ 0) (ω : Environment d) (ξ : Space d) (j k : ℕ) :
    let scaling := Real.sqrt (p / (N : ℝ))
    let w := interpolatedPath p hd N ω
    let q n := stateAt ω (root hd) n
    ‖predictionMidpointPhase (scaling • ξ) (q j) (q (j+k)) -
      spatialPhase ξ (w ((↑(j+k) : ℝ≥0) / ↑N) - w ((↑j : ℝ≥0) / ↑N))‖ ≤
      ‖ξ‖ * scaling :=
  norm_predictionMidpointPhase_sub_centeredMesh_le p N hN (fixedRootEmbedding hd ω) ξ j k

end
end LorentzMirror.Homogenization
