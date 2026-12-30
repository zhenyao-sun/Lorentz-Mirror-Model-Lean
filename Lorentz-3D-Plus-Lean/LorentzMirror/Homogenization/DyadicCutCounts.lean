import LorentzMirror.Homogenization.BoundaryEnergy
import Mathlib.Probability.Moments.Variance
import Mathlib.Algebra.Field.GeomSum

open MeasureTheory ProbabilityTheory Set Filter
open scoped unitInterval ENNReal Classical

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments

variable {d : ℕ}

def cutBit (b : PhysicalBond d) (c : PhysicalBond d → Bool) : ℝ :=
  if c b then 1 else 0

def unforcedCutCount (W : Finset (PhysicalBond d)) (c : PhysicalBond d → Bool) : ℝ :=
  ∑ b ∈ W, cutBit b c

/-- The root cut is imposed without changing any other flag. -/
def rootedCutCount (root : PhysicalBond d) (W : Finset (PhysicalBond d))
    (c : PhysicalBond d → Bool) : ℝ :=
  (if root ∈ W then 1 else 0) + unforcedCutCount (W.erase root) c

theorem measurable_cutBit (b : PhysicalBond d) : Measurable (cutBit b) :=
  (measurable_of_countable (fun x : Bool => if x then (1 : ℝ) else 0)).comp
    (measurable_pi_apply b)

theorem cutBit_nonneg (b : PhysicalBond d) (c : PhysicalBond d → Bool) : 0 ≤ cutBit b c := by
  unfold cutBit
  split <;> norm_num

theorem cutBit_memLp (b : PhysicalBond d) (rate : I) :
    MemLp (cutBit b) 2 (latticeCutLaw d rate) := by
  refine memLp_of_bounded (a := 0) (b := 1) ?_ (measurable_cutBit b).aestronglyMeasurable 2
  exact ae_of_all _ fun c => by unfold cutBit; split <;> norm_num

theorem integral_cutBit (b : PhysicalBond d) (rate : I) :
    (∫ c, cutBit b c ∂latticeCutLaw d rate) = (rate : ℝ) := by
  let f (x : Bool) : ℝ := if x then 1 else 0
  have hm := (measurable_pi_apply b : Measurable (fun c : PhysicalBond d → Bool => c b))
  change (∫ c : PhysicalBond d → Bool, f (c b) ∂latticeCutLaw d rate) = _
  rw [← integral_map hm.aemeasurable (measurable_of_countable f).aestronglyMeasurable,
    latticeCutLaw, Measure.infinitePi_map_eval, integral_bernoulliMeasure]
  simp [f]

theorem variance_cutBit (b : PhysicalBond d) (rate : I) :
    Var[cutBit b; latticeCutLaw d rate] = (rate : ℝ) * (1 - (rate : ℝ)) := by
  rw [variance_eq_sub (cutBit_memLp b rate), integral_cutBit]
  have he : (fun c => (cutBit b c) ^ 2) = cutBit b := by
    funext c
    unfold cutBit
    split <;> norm_num
  change (∫ c, (cutBit b c) ^ 2 ∂latticeCutLaw d rate) - (rate : ℝ) ^ 2 = _
  rw [he, integral_cutBit]
  ring

theorem unforcedCutCount_memLp (W : Finset (PhysicalBond d)) (rate : I) :
    MemLp (unforcedCutCount W) 2 (latticeCutLaw d rate) := by
  exact memLp_finsetSum _ (fun b _ => cutBit_memLp b rate)

theorem integral_unforcedCutCount (W : Finset (PhysicalBond d)) (rate : I) :
    (∫ c, unforcedCutCount W c ∂latticeCutLaw d rate) = (W.card : ℝ) * (rate : ℝ) := by
  unfold unforcedCutCount
  rw [integral_finsetSum _ (fun b _ => (cutBit_memLp b rate).integrable (by norm_num))]
  simp [integral_cutBit, nsmul_eq_mul]

theorem variance_unforcedCutCount (W : Finset (PhysicalBond d)) (rate : I) :
    Var[unforcedCutCount W; latticeCutLaw d rate] =
      (W.card : ℝ) * ((rate : ℝ) * (1 - (rate : ℝ))) := by
  have hInd : iIndepFun (fun b (c : PhysicalBond d → Bool) => c b) (latticeCutLaw d rate) :=
    iIndepFun_infinitePi (X := fun _ (x : Bool) => x) (fun _ => measurable_id)
  have hPair : (↑W : Set (PhysicalBond d)).Pairwise
      (fun x y => IndepFun (cutBit x) (cutBit y) (latticeCutLaw d rate)) := by
    intro x _ y _ hxy
    exact (hInd.indepFun hxy).comp
      (measurable_of_countable (fun c : Bool => if c then (1 : ℝ) else 0))
      (measurable_of_countable (fun c : Bool => if c then (1 : ℝ) else 0))
  have he := IndepFun.variance_sum (fun b (_ : b ∈ W) => cutBit_memLp b rate) hPair
  have hfun : unforcedCutCount W = ∑ b ∈ W, cutBit b := by
    funext c
    simp [unforcedCutCount, Finset.sum_apply]
  rw [hfun, he]
  simp [variance_cutBit, nsmul_eq_mul]

/-- The low-density cut cap is controlled by the first moment.
The imposed root uses at most one unit of the cap. -/
theorem rootedCutCount_small_tail (root : PhysicalBond d) (W : Finset (PhysicalBond d))
    (rate : I) {K q C : ℝ} (hK : 2 ≤ K) (hq : 0 ≤ q)
    (hcard : (W.card : ℝ) * (rate : ℝ) ≤ C * q) :
    (latticeCutLaw d rate).real {c | K * (1 + q) ≤ rootedCutCount root W c} ≤
      2 * C * q / K := by
  have hK' : 0 < K := by linarith
  let X := unforcedCutCount (W.erase root)
  have he : (∫ c, X c ∂latticeCutLaw d rate) ≤ C * q := by
    rw [integral_unforcedCutCount]
    have hh : ((W.erase root).card : ℝ) ≤ W.card := by
      exact_mod_cast (Finset.card_le_card (Finset.erase_subset root W))
    exact (mul_le_mul_of_nonneg_right hh rate.property.1).trans hcard
  have hs : {c | K * (1 + q) ≤ rootedCutCount root W c} ⊆ {c | K / 2 ≤ X c} := by
    intro c hc
    change K * (1 + q) ≤ (if root ∈ W then 1 else 0) + X c at hc
    have hb : (if root ∈ W then (1 : ℝ) else 0) ≤ 1 := by split <;> norm_num
    change K / 2 ≤ X c
    nlinarith
  have hX : 0 ≤ᵐ[latticeCutLaw d rate] X :=
    ae_of_all _ fun c => Finset.sum_nonneg fun b _ => cutBit_nonneg b c
  have hm := mul_meas_ge_le_integral_of_nonneg hX
    ((unforcedCutCount_memLp (W.erase root) rate).integrable (by norm_num)) (K / 2)
  apply (measureReal_mono hs).trans
  rw [le_div_iff₀ hK']
  linarith

/-- The high-density cut cap is controlled by the variance. The bound
decays inversely in the scale parameter q, rather than staying constant
under dyadic enlargement. -/
theorem rootedCutCount_large_tail (root : PhysicalBond d) (W : Finset (PhysicalBond d))
    (rate : I) {K q C : ℝ} (hK : 2 ≤ K) (hKC : 2 * C ≤ K)
    (hq : 0 < q) (hcard : (W.card : ℝ) * (rate : ℝ) ≤ C * q) :
    (latticeCutLaw d rate).real {c | K * (1 + q) ≤ rootedCutCount root W c} ≤
      4 * C / (K ^ 2 * q) := by
  have hK' : 0 < K := by linarith
  let X := unforcedCutCount (W.erase root)
  let μ := latticeCutLaw d rate
  have he : μ[X] ≤ C * q := by
    rw [integral_unforcedCutCount]
    have hh : ((W.erase root).card : ℝ) ≤ W.card := by
      exact_mod_cast (Finset.card_le_card (Finset.erase_subset root W))
    exact (mul_le_mul_of_nonneg_right hh rate.property.1).trans hcard
  have hv : Var[X; μ] ≤ C * q := by
    rw [variance_unforcedCutCount]
    calc
      _ ≤ ((W.erase root).card : ℝ) * (rate : ℝ) := by
        rw [← mul_assoc]
        exact mul_le_of_le_one_right (mul_nonneg (by positivity) rate.property.1)
          (by linarith [rate.property.1])
      _ ≤ _ := by
        have hh : ((W.erase root).card : ℝ) ≤ W.card := by
          exact_mod_cast (Finset.card_le_card (Finset.erase_subset root W))
        exact (mul_le_mul_of_nonneg_right hh rate.property.1).trans hcard
  have hs : {c | K * (1 + q) ≤ rootedCutCount root W c} ⊆
      {c | K * q / 2 ≤ |X c - μ[X]|} := by
    intro c hc
    change K * (1 + q) ≤ (if root ∈ W then 1 else 0) + X c at hc
    have hb : (if root ∈ W then (1 : ℝ) else 0) ≤ 1 := by split <;> norm_num
    change K * q / 2 ≤ |X c - μ[X]|
    apply le_trans _ (le_abs_self _)
    nlinarith
  have hε : 0 < K * q / 2 := by positivity
  have hm := meas_ge_le_variance_div_sq (unforcedCutCount_memLp (W.erase root) rate) hε
  refine (measureReal_mono hs).trans ?_
  change (μ {c | K * q / 2 ≤ |X c - μ[X]|}).toReal ≤ _
  have hnon : 0 ≤ Var[X; μ] / (K * q / 2) ^ 2 :=
    div_nonneg (variance_nonneg X μ) (sq_nonneg _)
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hm).trans ?_
  rw [ENNReal.toReal_ofReal hnon]
  calc
    _ ≤ C * q / (K * q / 2) ^ 2 := div_le_div_of_nonneg_right hv (sq_nonneg _)
    _ = _ := by field_simp [hK'.ne', hq.ne']; ring

end LorentzMirror.Homogenization
