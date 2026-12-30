import LorentzMirror.Homogenization.PredictionPhysicalExit
import LorentzMirror.Homogenization.ZeroOrbitCellTranslation
import LorentzMirror.Moments.StationaryMidpoint

open MeasureTheory
open scoped RealInnerProductSpace

namespace LorentzMirror.Homogenization

open Moments
noncomputable section
variable {d : ℕ}

def predictionTwoClockDisplacement (j k : ℕ) (z : CenteredState d) : Space d :=
  bondMidpoint (stateAt z.1 (0,z.2) k) -
    bondMidpoint (stateAtInt z.1 (0,z.2) (-(j : ℤ)))

/-- Rerooting at the earlier clock identifies the two-stop difference
with a single forward displacement over the sum of the clock lengths. -/
theorem predictionTwoClockDisplacement_reroot (j k : ℕ) (z : CenteredState d) :
    predictionTwoClockDisplacement j k (centeredStep^[j] z) = midpointDisplacement (j+k) z := by
  let a := stateAt z.1 (0,z.2) j
  have hz : centeredStep^[j] z = (translate a.1 z.1,a.2) :=
    centeredStep_iterate_stateAt z j
  have hroot : shiftState a.1 (0,a.2) = a := by simp [shiftState]
  have hn := stateAtInt_shiftState z.1 a.1 (0,a.2) (-(j : ℤ))
  rw [hroot] at hn
  change shiftState a.1 (stateAtInt (translate a.1 z.1) (0,a.2) (-(j : ℤ))) =
    stateAtInt z.1 (stateAtInt z.1 (0,z.2) (j : ℤ)) (-(j : ℤ)) at hn
  rw [stateAtInt_add,neg_add_cancel,stateAtInt_zero] at hn
  have hp := stateAt_shiftState z.1 a.1 (0,a.2) k
  rw [hroot] at hp
  have ht : stateAt z.1 a k = stateAt z.1 (0,z.2) (j+k) := by
    unfold a stateAt
    rw [Nat.add_comm, Function.iterate_add_apply]
  rw [ht] at hp
  rw [hz]
  unfold predictionTwoClockDisplacement midpointDisplacement
  change bondMidpoint (stateAt (translate a.1 z.1) (0,a.2) k) -
    bondMidpoint (stateAtInt (translate a.1 z.1) (0,a.2) (-(j:ℤ))) =
      bondMidpoint (stateAt z.1 (0,z.2) (j+k)) - bondMidpoint (0,z.2)
  have hf := (congrArg bondMidpoint hp).symm
  have hb := (congrArg bondMidpoint hn).symm
  rw [hf,hb,bondMidpoint_shiftState,bondMidpoint_shiftState,add_sub_add_left_eq_sub]

theorem measurable_predictionTwoClockDisplacement (j k : ℕ) :
    Measurable (predictionTwoClockDisplacement (d := d) j k) := by
  apply measurable_from_prod_countable_left
  intro v
  change Measurable fun ω : Environment d => bondMidpoint (stateAt ω (0,v) k) -
    bondMidpoint (stateAtInt ω (0,v) (-(j : ℤ)))
  exact ((measurable_of_countable bondMidpoint).comp (measurable_stateAt (0,v) k)).sub
    ((measurable_of_countable bondMidpoint).comp (measurable_stateAtInt (0,v) (-(j : ℤ))))

/-- Recenter inside the same escape-conditioned stationary law.
Neither increment independence nor equality of their individual laws
under fixed initial direction is used. -/
theorem predictionTwoClockDisplacement_map (p : ℝ) (hd : 0 < d) (j k : ℕ) :
    (stationaryEscapeLaw d p).map (predictionTwoClockDisplacement j k) =
      (stationaryEscapeLaw d p).map (midpointDisplacement (j+k)) := by
  have hs := (centeredStep_preserves_escape p hd).iterate j
  nth_rw 1 [← hs.map_eq,
    Measure.map_map (measurable_predictionTwoClockDisplacement j k) hs.measurable]
  congr 1
  funext z
  exact predictionTwoClockDisplacement_reroot j k z

/-- The two exit phases in the score depend on the difference of the
stopped bond midpoints, with the past phase conjugated. -/
theorem predictionMidpointPhase_mul_conj (ξ : Space d) (a l r : State d) :
    predictionMidpointPhase ξ a r * star (predictionMidpointPhase ξ a l) =
      Complex.exp (↑(⟪ξ, bondMidpoint r - bondMidpoint l⟫) * Complex.I) := by
  unfold predictionMidpointPhase
  rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    ← Complex.exp_add]
  congr 1
  simp only [inner_sub_right, Complex.ofReal_sub]
  ring

/-- Average the exact physical rerooting over any law of the split.
In particular the checked geometric product gives a forward
displacement observed at the sum of its two positive clocks. -/
theorem predictionTwoClockDisplacement_map_avg
    (p : ℝ) (hd : 0 < d) (η : Measure (ℕ × ℕ)) [IsFiniteMeasure η] :
    ((stationaryEscapeLaw d p).prod η).map
      (fun z => predictionTwoClockDisplacement z.2.1 z.2.2 z.1) =
    ((stationaryEscapeLaw d p).prod η).map
      (fun z => midpointDisplacement (z.2.1+z.2.2) z.1) := by
  let μ := stationaryEscapeLaw d p
  let P (z : CenteredState d × (ℕ × ℕ)) := predictionTwoClockDisplacement z.2.1 z.2.2 z.1
  let Q (z : CenteredState d × (ℕ × ℕ)) := midpointDisplacement (z.2.1+z.2.2) z.1
  haveI : IsFiniteMeasure μ := by unfold μ stationaryEscapeLaw; infer_instance
  have hP : Measurable P := measurable_from_prod_countable_left
    (fun t => measurable_predictionTwoClockDisplacement t.1 t.2)
  have hQ : Measurable Q := measurable_from_prod_countable_left
    (fun t => measurable_midpointDisplacement (t.1+t.2))
  apply Measure.ext
  intro S hS
  change ((μ.prod η).map P) S = ((μ.prod η).map Q) S
  rw [Measure.map_apply hP hS,Measure.map_apply hQ hS,Measure.prod_apply_symm (hP hS),
    Measure.prod_apply_symm (hQ hS)]
  apply lintegral_congr
  intro t
  have ht := congrArg (fun m : Measure (Space d) => m S)
    (predictionTwoClockDisplacement_map p hd t.1 t.2)
  rw [Measure.map_apply (measurable_predictionTwoClockDisplacement _ _) hS,
    Measure.map_apply (measurable_midpointDisplacement _) hS] at ht
  exact ht

end
end LorentzMirror.Homogenization
