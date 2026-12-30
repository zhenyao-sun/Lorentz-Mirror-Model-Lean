import LorentzMirror.Affine.IdealPortLaw
import LorentzMirror.Affine.IdealLength

open MeasureTheory ProbabilityTheory Set
open scoped Classical BigOperators unitInterval

namespace LorentzMirror.Affine

variable {d : ℕ}

/-- Conditional transition kernel after arriving with the signed
velocity (v). It chooses uniformly among the ports other than
the incoming port. -/
noncomputable def idealPortStep (f : Port d → ℝ) (v : Port d) : ℝ :=
  (∑ u ∈ Finset.univ.erase v.opposite, f u) /
    ((Finset.univ.erase v.opposite).card : ℝ)

private theorem integral_child_value (incoming v : Port d) (value : Port d → ℝ) :
    (∫ m, ∫ c, (if childOut m c incoming v then value v else 0)
      ∂localCoinLaw (Port d) ∂uniformMatching d) =
      if v = incoming then 0 else value v * ((d : ℝ) / (2 * (d : ℝ) - 1)) := by
  by_cases h : v = incoming
  · subst v
    simp [childOut]
  · have he (m : Matching d) :
        (fun c => if childOut m c incoming v then value v else 0) =
          fun c : Port d → Bool => value v * (if childOut m c incoming v then 1 else 0) := by
      funext c
      cases hv : childOut m c incoming v <;> simp [hv]
    simp_rw [he,integral_const_mul]
    rw [expected_childOut incoming v h,ite_eq_right h]

/-- Weighting the actual ideal pair-orientation law by a uniform
outgoing choice realizes the forward-port kernel for every score. -/
theorem expected_childForwardAverage (v : Port d) (f : Port d → ℝ) :
    (∫ m, ∫ c, (∑ u, if childOut m c v.opposite u then f u else 0) / (d : ℝ)
      ∂localCoinLaw (Port d) ∂uniformMatching d) = idealPortStep f v := by
  have hiC (f : (Port d → Bool) → ℝ) : Integrable f (localCoinLaw (Port d)) :=
    (SimpleFunc.ofFinite f).integrable_of_isFiniteMeasure
  have hiM (f : Matching d → ℝ) : Integrable f (uniformMatching d) :=
    (SimpleFunc.ofFinite f).integrable_of_isFiniteMeasure
  simp_rw [integral_div,integral_finsetSum _ (fun _ _ => hiC _)]
  rw [integral_finsetSum _ (fun _ _ => hiM _)]
  simp_rw [integral_child_value]
  have he : (∑ u : Port d, if u = v.opposite then 0 else f u * ((d : ℝ) / (2 * (d : ℝ) - 1))) =
      ∑ u ∈ Finset.univ.erase v.opposite, f u * ((d : ℝ) / (2 * (d : ℝ) - 1)) := by
    rw [show Finset.univ.erase v.opposite = (Finset.univ : Finset (Port d)).filter
      (fun u => u ≠ v.opposite) by ext u; simp,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro u _
    by_cases hu : u = v.opposite <;> simp [hu]
  rw [he,← Finset.sum_mul]
  unfold idealPortStep
  have hd : 0 < d := Nat.zero_lt_of_lt v.1.isLt
  have hd0 : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
  have hd2 : (2 * (d : ℝ) - 1) ≠ 0 := by
    have h : (1 : ℝ) ≤ d := by exact_mod_cast Nat.succ_le_of_lt hd
    linarith
  rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp only [Finset.card_univ,Port,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  rw [Nat.cast_sub (by omega : 1 ≤ d * 2)]
  push_cast
  field_simp

/-- Exact conditional coordinate expectation at arbitrary forward depth
for the single-walk kernel induced by ideal matchings and signs. -/
theorem idealPortStep_coordinate_iterate (i : Fin d) (v : Port d) (k : ℕ) :
    (idealPortStep^[k] (portCoordinate i)) v =
      (1 / (2 * (d : ℝ) - 1))^k * portCoordinate i v := by
  induction k generalizing v with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change (∑ u ∈ Finset.univ.erase v.opposite, (idealPortStep^[n] (portCoordinate i)) u) /
      ((Finset.univ.erase v.opposite).card : ℝ) = _
    rw [show (∑ u ∈ Finset.univ.erase v.opposite, (idealPortStep^[n] (portCoordinate i)) u) =
      ∑ u ∈ Finset.univ.erase v.opposite, (1 / (2 * (d : ℝ) - 1))^n * portCoordinate i u
      from Finset.sum_congr rfl (fun u _ => ih u),← Finset.mul_sum,mul_div_assoc,
      mean_forwardPortCoordinate i v,pow_succ,mul_assoc]

/-- Exact conditional finite-depth mean of the ideal continuation
corrector after arrival. Kinetic lengths have unit mean. -/
noncomputable def idealMeanTrial (i : Fin d) (v : Port d) (K : ℕ) : ℝ :=
  ∑ j ∈ Finset.range K, (idealPortStep^[j+1] (portCoordinate i)) v

theorem idealMeanTrial_eq (i : Fin d) (v : Port d) (K : ℕ) :
    idealMeanTrial i v K = portCoordinate i v *
      ∑ j ∈ Finset.range K, (1 / (2 * (d : ℝ) - 1))^(j+1) := by
  unfold idealMeanTrial
  simp_rw [idealPortStep_coordinate_iterate]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

/-- The two half-searches include one common bond in their lengths.
Subtract p for that overlap. -/
def idealMidpointLength (p : I) (n m : ℕ) : ℝ := kineticLength p n + kineticLength p m - p

private theorem idealMidpointLength_inner (p : I) (hp : 0 < (p : ℝ)) (n : ℕ) :
    (∫ m, idealMidpointLength p n m ∂geometricMeasure p) =
      kineticLength p n + 1 - (p : ℝ) := by
  have hI := kineticLength_integrable hp
  unfold idealMidpointLength
  have hi : Integrable (fun m => kineticLength p n + kineticLength p m) (geometricMeasure p) :=
    (integrable_const _).add hI
  rw [integral_sub hi (integrable_const _),integral_add (integrable_const _) hI,
    kineticLength_mean hp,integral_const,integral_const]
  simp [measureReal_def]

theorem idealMidpointLength_mean (p : I) (hp : 0 < (p : ℝ)) :
    (∫ n, ∫ m, idealMidpointLength p n m ∂geometricMeasure p ∂geometricMeasure p) =
      2 - (p : ℝ) := by
  have hI := kineticLength_integrable hp
  have hi : Integrable (fun n => kineticLength p n + 1) (geometricMeasure p) :=
    hI.add (integrable_const _)
  simp_rw [idealMidpointLength_inner p hp]
  rw [integral_sub hi (integrable_const _), integral_add hI (integrable_const _),
    kineticLength_mean hp,integral_const,integral_const]
  simp [measureReal_def]
  ring

/-- The mean of a signed midpoint observation is independent of which
orientation its central edge has. -/
theorem idealMidpointScore_mean (p : I) (hp : 0 < (p : ℝ)) (i axis : Fin d) (dir : Bool) (K : ℕ) :
    let sideSign : ℝ := if dir then 1 else -1
    (∫ n, ∫ m, sideSign * (idealMidpointLength p n m * portCoordinate i (axis,dir) / 2 +
        idealMeanTrial i (axis,dir) K) ∂geometricMeasure p ∂geometricMeasure p) =
      if i = axis then 1 - (p : ℝ) / 2 +
        ∑ j ∈ Finset.range K, (1 / (2 * (d : ℝ) - 1))^(j+1) else 0 := by
  dsimp only
  have hI := kineticLength_integrable hp
  let sideSign : ℝ := if dir then 1 else -1
  let c := portCoordinate i (axis,dir)
  let u := idealMeanTrial i (axis,dir) K
  have he (n : ℕ) : (∫ m, sideSign * (idealMidpointLength p n m * c / 2 + u) ∂geometricMeasure p) =
      sideSign * ((kineticLength p n + 1 - (p : ℝ)) * c / 2 + u) := by
    have hi : Integrable (fun m => idealMidpointLength p n m) (geometricMeasure p) :=
      ((integrable_const _).add hI).sub (integrable_const _)
    rw [integral_const_mul,integral_add ((hi.mul_const c).div_const 2) (integrable_const _),
      integral_div,integral_mul_const,integral_const]
    rw [idealMidpointLength_inner p hp]
    simp [measureReal_def]
  change (∫ n, ∫ m, sideSign * (idealMidpointLength p n m * c / 2 + u) ∂geometricMeasure p ∂geometricMeasure p) = _
  simp_rw [he]
  have hi : Integrable (fun n => kineticLength p n + 1 - (p : ℝ)) (geometricMeasure p) :=
    (hI.add (integrable_const _)).sub (integrable_const _)
  have hAdd : Integrable (fun n => kineticLength p n + 1) (geometricMeasure p) := hI.add (integrable_const _)
  rw [integral_const_mul,integral_add ((hi.mul_const c).div_const 2) (integrable_const _),
    integral_div, integral_mul_const,integral_const,
    integral_sub hAdd (integrable_const _),
    integral_add hI (integrable_const _),kineticLength_mean hp,integral_const,integral_const]
  simp only [measureReal_def,measure_univ,ENNReal.toReal_one,one_smul,u,idealMeanTrial_eq,sideSign,c]
  by_cases h : i = axis <;> cases dir <;> simp [portCoordinate,Port.displacement,h] <;> ring

/-- The centered product of two independently sampled ideal face scores
has zero expectation under their joint law. -/
theorem independent_centered_score_product {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : X → ℝ) (g : Y → ℝ) (hf : Integrable f μ) (hg : Integrable g ν) :
    (∫ z : X × Y, (f z.1 - ∫ x, f x ∂μ) * (g z.2 - ∫ y, g y ∂ν) ∂μ.prod ν) = 0 := by
  rw [integral_prod_mul (f := fun x => f x - ∫ x, f x ∂μ)
    (g := fun y => g y - ∫ y, g y ∂ν),integral_sub hf (integrable_const _), integral_sub hg (integrable_const _),
    integral_const,integral_const]
  simp [measureReal_def]

end LorentzMirror.Affine
