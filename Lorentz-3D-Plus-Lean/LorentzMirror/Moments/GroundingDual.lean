import LorentzMirror.Moments.CellGroundingBond

open MeasureTheory ProbabilityTheory
open scoped BigOperators unitInterval

namespace LorentzMirror.Moments

noncomputable section

variable {F E : Type*} [Fintype F] [Fintype E]

/-- The two terms of the grounding split. The variance is evaluated
on the old representers, and the selected term uses the energy of
the cut line contacts. -/
def groundingBudget (rate : I) (m : F → ℝ) (r : F → E → ℝ)
    (flags : F → Bool) (K : ℝ) : ℝ :=
  8 * (∑ e, (∑ i, groundingWeight rate (flags i) * (m i * r i e)) ^ 2) +
    2 * K * ∑ i, (if flags i then m i * (rate : ℝ)⁻¹ else 0) ^ 2

theorem grounding_split_sq_le (rate : I) (m c : F → ℝ) (r : F → E → ℝ)
    (flags : F → Bool) (g : E → ℝ) (energy K : ℝ)
    (hrep : ∀ i, c i = ∑ e, r i e * g e)
    (hold : (∑ e, (g e)^2) ≤ 4 * energy)
    (hnew : (∑ i, (if flags i then c i else 0)^2) ≤ K * energy) :
    (∑ i, m i * c i)^2 ≤ groundingBudget rate m r flags K * energy := by
  classical
  let a (e : E) := ∑ i, groundingWeight rate (flags i) * (m i * r i e)
  let b (i : F) := if flags i then m i * (rate : ℝ)⁻¹ else 0
  have hsplit : (∑ i, m i * c i) = (∑ e, a e * g e) +
      ∑ i, b i * (if flags i then c i else 0) := by
    have ha : (∑ e, a e * g e) = ∑ i, (groundingWeight rate (flags i) * m i) * c i := by
      simp only [a, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [hrep i, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      ring
    rw [ha, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases hf : flags i
    · simp [b, groundingWeight, hf]
    · simp only [b, groundingWeight, hf, ite_true]
      ring
  have h₁ := (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a g).trans
    (mul_le_mul_of_nonneg_left hold (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have h₂ := (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ b
    (fun i => if flags i then c i else 0)).trans
    (mul_le_mul_of_nonneg_left hnew (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  rw [hsplit]
  unfold groundingBudget
  change _ ≤ (8 * (∑ e, (a e)^2) + 2 * K * ∑ i, (b i)^2) * energy
  nlinarith only [h₁, h₂, sq_nonneg ((∑ e, a e * g e) -
    ∑ i, b i * (if flags i then c i else 0))]

/-- Exact average cost for the actual independent lattice flags at
distinct chosen bonds. The representers, multiplicities and local
energy coefficient can all be fixed before the flags are sampled. -/
theorem integral_groundingBudget_lattice {d : ℕ} (rate : I) (hr : 0 < (rate : ℝ))
    (bond : F → PhysicalBond d) (hinj : Function.Injective bond)
    (m : F → ℝ) (r : F → E → ℝ) (K : ℝ) :
    (∫ cuts, groundingBudget rate m r (fun i => cuts (bond i)) K ∂latticeCutLaw d rate) =
      8 * ((1 - (rate : ℝ)) / (rate : ℝ)) * (∑ i, ∑ e, (m i * r i e)^2) +
        2 * K * (∑ i, (m i)^2) / rate := by
  classical
  let π (cuts : PhysicalBond d → Bool) (i : F) := cuts (bond i)
  have hπ : Measurable π := Measurable.of_eval fun i => measurable_pi_apply (bond i)
  let f (flags : F → Bool) := groundingBudget rate m r flags K
  change (∫ cuts, f (π cuts) ∂latticeCutLaw d rate) = _
  rw [← integral_map hπ.aemeasurable (measurable_of_countable f).aestronglyMeasurable,
    show (latticeCutLaw d rate).map π = independentBernoulli F rate from
      latticeCutLaw_map_injective rate bond hinj]
  let A (flags : F → Bool) := ∑ e, (∑ i, groundingWeight rate (flags i) * (m i * r i e))^2
  let H (flags : F → Bool) (i : F) := (if flags i then m i * (rate : ℝ)⁻¹ else 0)^2
  have hi (g : (F → Bool) → ℝ) : Integrable g (independentBernoulli F rate) :=
    (SimpleFunc.ofFinite g).integrable_of_isFiniteMeasure
  have hH (i : F) : (∫ flags, H flags i ∂independentBernoulli F rate) = (m i)^2 / rate := by
    let h (x : Bool) : ℝ := (if x then m i * (rate : ℝ)⁻¹ else 0)^2
    change (∫ flags, h (flags i) ∂independentBernoulli F rate) = _
    have hm : Measurable (fun flags : F → Bool => flags i) := measurable_pi_apply i
    rw [← integral_map hm.aemeasurable (f := h)
      (measurable_of_countable h).aestronglyMeasurable, independentBernoulli, Measure.pi_map_eval]
    simp [integral_bernoulliMeasure, h]
    field_simp [hr.ne']
  change (∫ flags, 8 * A flags + 2 * K * ∑ i, H flags i ∂independentBernoulli F rate) = _
  have hA : (∫ flags, A flags ∂independentBernoulli F rate) =
      ((1 - (rate : ℝ)) / (rate : ℝ)) * (∑ i, ∑ e, (m i * r i e)^2) :=
    fixed_representers_grounding_variance rate hr (fun i e => m i * r i e)
  have hS : (∫ flags, ∑ i, H flags i ∂independentBernoulli F rate) =
      (∑ i, (m i)^2) / rate := by
    rw [integral_finsetSum _ (fun _ _ => hi _)]
    simp only [hH, ← Finset.sum_div]
  rw [integral_add (hi _) (hi _), integral_const_mul, integral_const_mul, hA, hS]
  ring

/-- The fixed norm cap gives the inverse-rate budget for actual
independent cuts, with no averaging over the old representers. -/
theorem integral_groundingBudget_lattice_le {d : ℕ} (rate : I) (hr : 0 < (rate : ℝ))
    (bond : F → PhysicalBond d) (hinj : Function.Injective bond)
    (m : F → ℝ) (r : F → E → ℝ) (K R : ℝ) (hR : ∀ i, ∑ e, (r i e)^2 ≤ R) :
    (∫ cuts, groundingBudget rate m r (fun i => cuts (bond i)) K ∂latticeCutLaw d rate) ≤
      (8 * max R 0 + 2 * K) * (∑ i, (m i)^2) / rate := by
  rw [integral_groundingBudget_lattice rate hr bond hinj]
  have hnorm : (∑ i, ∑ e, (m i * r i e)^2) ≤ max R 0 * ∑ i, (m i)^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    simp only [mul_pow, ← Finset.mul_sum]
    rw [mul_comm (max R 0)]
    exact mul_le_mul_of_nonneg_left ((hR i).trans (le_max_left _ _)) (sq_nonneg _)
  have hrate : (1 - (rate : ℝ)) / (rate : ℝ) ≤ (rate : ℝ)⁻¹ := by
    rw [← one_div]
    exact div_le_div_of_nonneg_right (sub_le_self _ rate.property.1) hr.le
  have hk : 0 ≤ (1 - (rate : ℝ)) / (rate : ℝ) :=
    div_nonneg (sub_nonneg.mpr rate.property.2) hr.le
  calc
    _ ≤ 8 * ((1 - (rate : ℝ)) / (rate : ℝ)) * (max R 0 * ∑ i, (m i)^2) +
        2 * K * (∑ i, (m i)^2) / rate :=
      add_le_add (mul_le_mul_of_nonneg_left hnorm (mul_nonneg (by norm_num : 0 ≤ (8 : ℝ)) hk)) le_rfl
    _ ≤ 8 * (rate : ℝ)⁻¹ * (max R 0 * ∑ i, (m i)^2) + 2 * K * (∑ i, (m i)^2) / rate :=
      add_le_add (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hrate (by norm_num : 0 ≤ (8 : ℝ)))
        (mul_nonneg (le_max_right R 0) (Finset.sum_nonneg fun i _ => sq_nonneg (m i)))) le_rfl
    _ = _ := by ring

end
end LorentzMirror.Moments
