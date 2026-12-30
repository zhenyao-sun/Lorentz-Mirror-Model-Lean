import LorentzMirror.Homogenization.PredictionMidpointMesh
import LorentzMirror.Moments.StationaryMidpoint
import LorentzMirror.Homogenization.ZeroOrbitCellTranslation

open scoped Classical NNReal

namespace LorentzMirror.Homogenization

open Moments
noncomputable section
variable {d : ℕ}

/-- Rerooting transports every absolute signed time of the same
trajectory, including the directions at earlier grid points. -/
theorem shiftedCenteredState_time (z : CenteredState d) (j : ℕ) (i : ℤ) :
    let y := centeredStep^[j] z
    let q := stateAt z.1 (0,z.2) j
    shiftState q.1 (stateAtInt y.1 (0,y.2) i) =
      stateAtInt z.1 (0,z.2) ((j : ℤ)+i) := by
  intro y q
  have hy : y = (translate q.1 z.1,q.2) := centeredStep_iterate_stateAt z j
  have hq : shiftState q.1 (0,q.2) = q := by simp [shiftState]
  rw [hy]
  have h := stateAtInt_shiftState z.1 q.1 (0,q.2) i
  rw [hq] at h
  change _ = stateAtInt z.1 (stateAtInt z.1 (0,z.2) (j:ℤ)) i at h
  rw [stateAtInt_add] at h
  simpa only [add_comm] using h

/-- The continuous stationary path at a real time differs from its
left mesh endpoint by one scaled lattice unit. -/
theorem norm_centeredPath_sub_floor_le (p : ℝ) (N : ℕ) (z : CenteredState d) (t : ℝ≥0) :
    ‖centeredInterpolatedPath p N z t -
      Real.sqrt (p/(N:ℝ)) • stationaryVertex z ⌊(N:ℝ)*(t:ℝ)⌋₊‖ ≤ Real.sqrt (p/(N:ℝ)) := by
  let scaling := Real.sqrt (p/(N:ℝ))
  let T := (N : ℝ≥0)*t
  change ‖scaling • linearAt (stationaryVertex z) T -
      scaling • stationaryVertex z ⌊(T:ℝ)⌋₊‖ ≤ scaling
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),← mul_one scaling]
  exact mul_le_mul_of_nonneg_left
    (norm_linearAt_sub_floor_le _ (fun j => (stationaryVertex_singleStep z j).le) T) (Real.sqrt_nonneg _)

/-- Shifting a time by integer clock steps preserves the fractional
mesh coordinate. The error at the shifted endpoint is uniform in
the number of clock steps. -/
theorem norm_centeredPath_shift_sub_mesh_le (p : ℝ) (N : ℕ) (hN : N ≠ 0)
    (z : CenteredState d) (t : ℝ≥0) (k : ℕ) :
    ‖centeredInterpolatedPath p N z (t+(k:ℝ≥0)/N) -
      Real.sqrt (p/(N:ℝ)) • stationaryVertex z (⌊(N:ℝ)*(t:ℝ)⌋₊+k)‖ ≤
      Real.sqrt (p/(N:ℝ)) := by
  have hmul : (N:ℝ≥0)*(t+(k:ℝ≥0)/N) = (N:ℝ≥0)*t+k := by
    rw [mul_add,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN)]
  have hm : (N:ℝ)*((t+(k:ℝ≥0)/N : ℝ≥0):ℝ) = (N:ℝ)*(t:ℝ)+k := by exact_mod_cast hmul
  have hfloor : ⌊(N:ℝ)*((t+(k:ℝ≥0)/N : ℝ≥0):ℝ)⌋₊ = ⌊(N:ℝ)*(t:ℝ)⌋₊+k := by
    rw [hm,Nat.floor_add_natCast (by positivity)]
  simpa only [hfloor] using norm_centeredPath_sub_floor_le p N z (t+(k:ℝ≥0)/N)

end
end LorentzMirror.Homogenization
