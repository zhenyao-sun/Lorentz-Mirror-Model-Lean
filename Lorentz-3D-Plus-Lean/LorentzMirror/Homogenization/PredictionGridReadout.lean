import LorentzMirror.Homogenization.PredictionHistoryMesh
import LorentzMirror.Homogenization.PredictionAbsoluteMixed
import LorentzMirror.Homogenization.PredictionClockReroot

open MeasureTheory ProbabilityTheory Set
open scoped Classical NNReal BigOperators

namespace LorentzMirror.Homogenization

open Moments
noncomputable section
variable {d m : ℕ}

def gridClock (N : ℕ) (t : Fin (m+1) → ℝ≥0) (i : Fin (m+1)) : ℕ :=
  ⌊(N:ℝ)*(t i:ℝ)⌋₊

theorem gridClock_le_last (N : ℕ) (t : Fin (m+1) → ℝ≥0) (ht : Monotone t) (i : Fin (m+1)) :
    gridClock N t i ≤ gridClock N t (Fin.last m) :=
  Nat.floor_mono (mul_le_mul_of_nonneg_left (ht (Fin.le_last i)) (Nat.cast_nonneg N))

def gridPastIndex (N : ℕ) (t : Fin (m+1) → ℝ≥0) (i : Fin (m+1)) :
    Fin (⌊(t (Fin.last m):ℝ)*(N:ℝ)⌋₊+1) :=
  ⟨gridClock N t (Fin.last m)-gridClock N t i, by
    rw [mul_comm]
    exact Nat.lt_succ_of_le (Nat.sub_le _ _)⟩

def gridHistoryTest (p : ℝ) (N : ℕ) (t : Fin (m+1) → ℝ≥0)
    (ξ : Fin m → Space d) (v : Port d)
    (x : Fin (⌊(t (Fin.last m):ℝ)*(N:ℝ)⌋₊+1) → State d) : ℂ :=
  if (x (gridPastIndex N t 0)).2 = v then
    ∏ i : Fin m, spatialPhase (ξ i) (Real.sqrt (p/(N:ℝ)) •
      (realSite (x (gridPastIndex N t i.succ)).1 - realSite (x (gridPastIndex N t i.castSucc)).1))
  else 0

theorem norm_gridHistoryTest_le (p : ℝ) (N : ℕ) (t : Fin (m+1) → ℝ≥0)
    (ξ : Fin m → Space d) (v : Port d)
    (x : Fin (⌊(t (Fin.last m):ℝ)*(N:ℝ)⌋₊+1) → State d) : ‖gridHistoryTest p N t ξ v x‖ ≤ 1 := by
  unfold gridHistoryTest
  split
  · rw [norm_prod]
    simp
  · simp

def discreteGridHistoryPhase (p : ℝ) (N : ℕ) (t : Fin (m+1) → ℝ≥0)
    (ξ : Fin m → Space d) (z : CenteredState d) : ℂ :=
  ∏ i : Fin m, spatialPhase (ξ i) (Real.sqrt (p/(N:ℝ)) •
    (stationaryVertex z (gridClock N t i.succ) - stationaryVertex z (gridClock N t i.castSucc)))

theorem gridHistoryTest_eq_recentered (p : ℝ) (N : ℕ) (t : Fin (m+1) → ℝ≥0)
    (ht : Monotone t) (hzero : t 0 = 0) (ξ : Fin m → Space d) (v : Port d) (z : CenteredState d) :
    let j := gridClock N t (Fin.last m)
    let y := centeredStep^[j] z
    gridHistoryTest p N t ξ v (physicalPastPrefix (0,y.2) ⌊(t (Fin.last m):ℝ)*(N:ℝ)⌋₊ y.1) =
      if z.2 = v then discreteGridHistoryPhase p N t ξ z else 0 := by
  intro j y
  let q := stateAt z.1 (0,z.2) j
  let x := physicalPastPrefix (0,y.2) ⌊(t (Fin.last m):ℝ)*(N:ℝ)⌋₊ y.1
  have h (i : Fin (m+1)) : shiftState q.1 (x (gridPastIndex N t i)) =
      stateAt z.1 (0,z.2) (gridClock N t i) := by
    have hi := gridClock_le_last N t ht i
    have he : (j : ℤ) - ((j-gridClock N t i : ℕ) : ℤ) = (gridClock N t i : ℤ) := by
      change gridClock N t (Fin.last m) ≥ gridClock N t i at hi
      omega
    have hread := shiftedCenteredState_time z j (-((j-gridClock N t i : ℕ) : ℤ))
    change shiftState q.1 (x (gridPastIndex N t i)) =
      stateAtInt z.1 (0,z.2) ((j:ℤ) - ((j-gridClock N t i : ℕ) : ℤ)) at hread
    rw [he] at hread
    exact hread
  have h₀ : gridClock N t 0 = 0 := by simp [gridClock,hzero]
  have hv : (x (gridPastIndex N t 0)).2 = z.2 := by
    simpa [shiftState,h₀,stateAt] using congrArg Prod.snd (h 0)
  change gridHistoryTest p N t ξ v x = _
  unfold gridHistoryTest
  rw [hv]
  split
  · unfold discreteGridHistoryPhase
    apply Finset.prod_congr rfl
    intro i _
    have hpos (k : Fin (m+1)) :
        realSite q.1 + realSite (x (gridPastIndex N t k)).1 =
          stationaryVertex z (gridClock N t k) := by
      simpa [shiftState,realSite_add,stationaryVertex] using congrArg (fun q : State d => realSite q.1) (h k)
    rw [← hpos i.succ,← hpos i.castSucc,add_sub_add_left_eq_sub]
  · rfl

/-- The bounded stationary test after rerooting reads the future
midpoint increment from exactly the last discrete grid point. -/
theorem midpointDisplacement_centeredStep (z : CenteredState d) (j k : ℕ) :
    midpointDisplacement k (centeredStep^[j] z) =
      bondMidpoint (stateAt z.1 (0,z.2) (j+k)) - bondMidpoint (stateAt z.1 (0,z.2) j) := by
  have h := midpointDisplacement_add z j k
  have he : midpointDisplacement k (centeredStep^[j] z) =
      midpointDisplacement (j+k) z - midpointDisplacement j z := by rw [h,add_sub_cancel_left]
  rw [he]
  unfold midpointDisplacement
  abel

end
end LorentzMirror.Homogenization
