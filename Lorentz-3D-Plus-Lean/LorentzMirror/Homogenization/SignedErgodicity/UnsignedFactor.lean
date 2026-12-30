import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

open MeasureTheory Filter Set
open scoped Classical ENNReal symmDiff

namespace LorentzMirror.Homogenization

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

private theorem integral_indicator_sub_sq (A : Set β) (hA : MeasurableSet A) (u : ℝ) :
    (∫ y, (A.indicator (fun _ => (1 : ℝ)) y-u)^2 ∂ν) =
      ν.real A*(1-ν.real A)+(ν.real A-u)^2 := by
  let f := A.indicator (fun _ => (1 : ℝ))
  have hf : Integrable f ν := (integrable_const _).indicator hA
  have he (y : β) : (f y-u)^2 = f y-2*u*f y+u^2 := by
    by_cases hy : y ∈ A <;> simp [f,hy] <;> ring
  change (∫ y, (f y-u)^2 ∂ν) = _
  simp_rw [he]
  let g (y : β) := f y-2*u*f y
  have hg : Integrable g ν := hf.sub (hf.const_mul (2*u))
  change (∫ y, g y+u^2 ∂ν) = _
  rw [integral_add hg (integrable_const (u^2))]
  unfold g
  rw [integral_sub hf (hf.const_mul (2*u)),integral_const_mul,integral_const,probReal_univ,one_smul]
  unfold f
  rw [integral_indicator_const (1 : ℝ) hA,smul_eq_mul,mul_one]
  ring

/-- A measured event on a product that can be approximated in squared
mean by functions of the first coordinate belongs almost everywhere
to the first-coordinate factor. -/
theorem exists_factor_event_of_integral_sq_approx
    (A : Set (α × β)) (hA : MeasurableSet A)
    (hnear : ∀ ε > (0 : ℝ), ∃ u : α → ℝ, Integrable
      (fun x => ∫ y, (A.indicator (fun _ => (1 : ℝ)) (x,y)-u x)^2 ∂ν) μ ∧
      (∫ x, ∫ y, (A.indicator (fun _ => (1 : ℝ)) (x,y)-u x)^2 ∂ν ∂μ) ≤ ε) :
    ∃ E : Set α, MeasurableSet E ∧ A =ᵐ[μ.prod ν] Prod.fst ⁻¹' E := by
  let S (x : α) := Prod.mk x ⁻¹' A
  have hS (x) : MeasurableSet (S x) := (measurable_const.prodMk measurable_id) hA
  let m (x : α) := ν.real (S x)
  have hM : Measurable (fun x => ν (S x)) := by
    let g := A.indicator (fun _ : α × β => (1 : ℝ≥0∞))
    have hg : Measurable g := measurable_const.indicator hA
    have he (x : α) : ν (S x) = ∫⁻ y, g (x,y) ∂ν := by
      rw [show (fun y => g (x,y)) = (S x).indicator (fun _ => (1 : ℝ≥0∞)) from rfl,
        lintegral_indicator_const (hS x)]
      simp
    simp_rw [he]
    exact hg.lintegral_prod_right'
  have hm : Measurable m := ENNReal.measurable_toReal.comp hM
  have h0 (x) : 0 ≤ m x := ENNReal.toReal_nonneg
  have h1 (x) : m x ≤ 1 := measureReal_le_one
  let variance (x : α) := m x*(1-m x)
  have hv (x) : 0 ≤ variance x := mul_nonneg (h0 x) (sub_nonneg.mpr (h1 x))
  have hvi : Integrable variance μ := by
    have hvm : Measurable variance := hm.mul (measurable_const.sub hm)
    apply (integrable_const (1 : ℝ)).mono' hvm.aestronglyMeasurable
    filter_upwards [] with x
    rw [Real.norm_eq_abs,abs_of_nonneg (hv x)]
    exact (mul_le_mul_of_nonneg_right (h1 x) (sub_nonneg.mpr (h1 x))).trans
      (by linarith only [h0 x])
  have hi : (∫ x, variance x ∂μ) = 0 := by
    apply le_antisymm _ (integral_nonneg hv)
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨u,hui,hu⟩ := hnear ε hε
    have hle : ∀ x, variance x ≤ ∫ y, (A.indicator (fun _ => (1 : ℝ)) (x,y)-u x)^2 ∂ν := by
      intro x
      change variance x ≤ ∫ y, ((S x).indicator (fun _ => (1 : ℝ)) y-u x)^2 ∂ν
      rw [integral_indicator_sub_sq ν _ (hS x)]
      exact le_add_of_nonneg_right (sq_nonneg _)
    exact ((integral_mono hvi hui hle).trans hu).trans_eq (zero_add ε).symm
  have hae : ∀ᵐ x ∂μ, m x = 0 ∨ m x = 1 := by
    have hz := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hv) hvi).mp hi
    filter_upwards [hz] with x hx
    rcases mul_eq_zero.mp hx with hh | hh
    · exact Or.inl hh
    · exact Or.inr (by linarith)
  let E := {x | m x = 1}
  have hE : MeasurableSet E := hm (measurableSet_singleton _)
  refine ⟨E,hE,?_⟩
  have hmeasure (x : α) : ν (S x) = ENNReal.ofReal (m x) :=
    (ENNReal.ofReal_toReal (measure_ne_top ν _)).symm
  have hsym : (μ.prod ν) (A ∆ (Prod.fst ⁻¹' E)) = 0 := by
    rw [Measure.prod_apply (hA.symmDiff (measurable_fst hE))]
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [hae] with x hx
    have hsection : Prod.mk x ⁻¹' (A ∆ (Prod.fst ⁻¹' E)) =
        if x ∈ E then (S x)ᶜ else S x := by
      by_cases he : x ∈ E <;> ext y <;> simp [he,S,symmDiff_def]
    rw [hsection]
    rcases hx with h | h
    · have hn : x ∉ E := by simp [E,h]
      rw [if_neg hn,hmeasure,h,ENNReal.ofReal_zero]
      rfl
    · have he : x ∈ E := h
      rw [if_pos he,measure_compl (hS x) (measure_ne_top ν _),hmeasure,h,ENNReal.ofReal_one,measure_univ,tsub_self]
      rfl
  exact (measure_symmDiff_eq_zero_iff).mp hsym

end LorentzMirror.Homogenization
