import LorentzMirror.Homogenization.DyadicCutCounts

open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal unitInterval

namespace LorentzMirror.Homogenization
open LorentzMirror.Moments

variable {d : ℕ}

/-- The real weighted count of the original physical Bernoulli flags.
A weight can include the nonreturning-bond mask of a frozen matching. -/
def weightedCutCount (W : Finset (PhysicalBond d)) (weight : PhysicalBond d → ℝ)
    (cut : PhysicalBond d → Bool) : ℝ :=
  ∑ a ∈ W, weight a * cutBit a cut

theorem weightedCutCount_mean (W : Finset (PhysicalBond d)) (weight : PhysicalBond d → ℝ)
    (rate : I) :
    (∫ cut, weightedCutCount W weight cut ∂latticeCutLaw d rate) =
      (rate : ℝ) * ∑ a ∈ W, weight a := by
  unfold weightedCutCount
  rw [integral_finsetSum _ fun a _ =>
    ((cutBit_memLp a rate).integrable (by norm_num)).const_mul (weight a)]
  simp only [integral_const_mul,integral_cutBit,mul_comm _ (rate : ℝ),Finset.mul_sum]

theorem weightedCutCount_variance (W : Finset (PhysicalBond d)) (weight : PhysicalBond d → ℝ)
    (rate : I) :
    Var[weightedCutCount W weight; latticeCutLaw d rate] =
      ((rate : ℝ) * (1 - (rate : ℝ))) * ∑ a ∈ W, (weight a)^2 := by
  let X (a : PhysicalBond d) (cut : PhysicalBond d → Bool) := weight a * cutBit a cut
  have hInd : iIndepFun (fun a (cut : PhysicalBond d → Bool) => cut a) (latticeCutLaw d rate) :=
    iIndepFun_infinitePi (X := fun _ (x : Bool) => x) (fun _ => measurable_id)
  have hPair : (↑W : Set (PhysicalBond d)).Pairwise
      (fun a b => IndepFun (X a) (X b) (latticeCutLaw d rate)) := by
    intro a _ b _ hab
    exact (hInd.indepFun hab).comp
      (measurable_of_countable (fun c : Bool => weight a * (if c then (1 : ℝ) else 0)))
      (measurable_of_countable (fun c : Bool => weight b * (if c then (1 : ℝ) else 0)))
  have hs (a : PhysicalBond d) : MemLp (X a) 2 (latticeCutLaw d rate) :=
    (cutBit_memLp a rate).const_mul (weight a)
  have he : weightedCutCount W weight = ∑ a ∈ W, X a := by
    funext cut
    simp only [weightedCutCount,Finset.sum_apply,X]
  rw [he,IndepFun.variance_sum (fun a _ => hs a) hPair,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  have hX : X a = fun c => weight a * cutBit a c := rfl
  rw [hX,variance_const_mul,variance_cutBit,mul_comm]

/-- The original cut-averaging step in (33) has an exact second
moment even when the frozen test suppresses returning bonds. -/
theorem weightedCutCount_centered_sq
    (W : Finset (PhysicalBond d)) (weight : PhysicalBond d → ℝ) (rate : I) :
    (∫ cut, (weightedCutCount W weight cut - (rate : ℝ) * ∑ a ∈ W, weight a)^2
        ∂latticeCutLaw d rate) =
      ((rate : ℝ) * (1 - (rate : ℝ))) * ∑ a ∈ W, (weight a)^2 := by
  rw [← weightedCutCount_variance, ← weightedCutCount_mean W weight rate]
  symm
  apply variance_eq_integral
  exact (Finset.measurable_sum _ (fun a _ =>
    (measurable_cutBit a).const_mul (weight a))).aemeasurable

end LorentzMirror.Homogenization
