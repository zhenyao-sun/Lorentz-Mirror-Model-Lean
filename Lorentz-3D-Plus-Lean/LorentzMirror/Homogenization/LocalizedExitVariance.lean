import LorentzMirror.Homogenization.ObservedExitVariance
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator

open Filter MeasureTheory
open scoped InnerProductSpace ENNReal

namespace LorentzMirror.Homogenization

variable {Ω : Type*} {m₀ mGraph mPath : MeasurableSpace Ω} {μ : @Measure Ω m₀}
    [IsFiniteMeasure μ]

private theorem norm_sq_eq_integral_complex {m : MeasurableSpace Ω} {ν : @Measure Ω m}
    (f : Lp ℂ 2 ν) : ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

/-- Localized squared projection bounds give the conditional inequality
on the graph report. Restricting the base measure to a graph event does
not change the path conditional mean on that event. -/
theorem conditionalExitVariance_le_of_localized
    (hGraph : mGraph ≤ mPath) (hPath : mPath ≤ m₀) (f : Ω → ℂ)
    (hf : MemLp f 2 μ) (rhs : Ω → ℝ) (hR : Integrable rhs μ)
    (h : ∀ C, ∀ hc : MeasurableSet[mGraph] C,
      ‖condExpL2 ℂ ℝ hPath (hf.restrict (s := C)).toLp‖ ^ 2 ≤ ∫ x in C, rhs x ∂μ) :
    μ[fun x => ‖μ[f | mPath] x‖ ^ 2 | mGraph] ≤ᵐ[μ] μ[rhs | mGraph] := by
  let fVar : Ω → ℝ := fun x => ‖μ[f | mPath] x‖ ^ 2
  let h₀ := hGraph.trans hPath
  have hMeanLp : MemLp (μ[f | mPath]) 2 μ :=
    (Lp.memLp (condExpL2 ℂ ℝ hPath hf.toLp : Lp ℂ 2 μ)).ae_eq
      (hf.condExpL2_ae_eq_condExp hPath)
  have hfVar : Integrable fVar μ :=
    (memLp_two_iff_integrable_sq_norm hMeanLp.aestronglyMeasurable).mp hMeanLp
  have hfI : Integrable f μ := memLp_one_iff_integrable.mp (hf.mono_exponent one_le_two)
  have hlocal (C : Set Ω) (hc : MeasurableSet[mGraph] C) :
      (∫ x in C, fVar x ∂μ) ≤ ∫ x in C, rhs x ∂μ := by
    have he := (hf.restrict (s := C)).condExpL2_ae_eq_condExp (𝕜 := ℝ) hPath
    have he' := (he.trans (condExp_restrict_ae_eq_restrict hPath (hGraph _ hc) hfI)).mono
      fun x hx => congrArg (fun z : ℂ => ‖z‖ ^ 2) hx
    have hh := h C hc
    change ‖(condExpL2 ℂ ℝ hPath (hf.restrict (s := C)).toLp : Lp ℂ 2 (μ.restrict C))‖ ^ 2 ≤ _ at hh
    rw [norm_sq_eq_integral_complex,integral_congr_ae he'] at hh
    exact hh
  let L := μ[fVar | mGraph]
  let R := μ[rhs | mGraph]
  have hl : StronglyMeasurable[mGraph] L := stronglyMeasurable_condExp
  have hr : StronglyMeasurable[mGraph] R := stronglyMeasurable_condExp
  have hlt : Integrable L (μ.trim h₀) := integrable_condExp.trim h₀ hl
  have hrt : Integrable R (μ.trim h₀) := integrable_condExp.trim h₀ hr
  have ht : L ≤ᵐ[μ.trim h₀] R := by
    apply ae_le_of_forall_setIntegral_le hlt hrt
    intro C hc _
    rw [restrict_trim h₀ μ hc,
      ← integral_trim (μ := μ.restrict C) h₀ hl, ← integral_trim (μ := μ.restrict C) h₀ hr]
    change (∫ x in C, μ[fVar | mGraph] x ∂μ) ≤ ∫ x in C, μ[rhs | mGraph] x ∂μ
    rw [setIntegral_condExp h₀ hfVar hc,setIntegral_condExp h₀ hR hc]
    exact hlocal C hc
  exact (StronglyMeasurable.ae_le_trim_iff h₀ hl hr).mp ht

end LorentzMirror.Homogenization
