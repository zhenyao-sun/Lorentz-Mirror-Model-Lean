import LorentzMirror.Affine.UnsignedReportAveraging
import LorentzMirror.Affine.ActualUnsignedGrounded

open MeasureTheory ProbabilityTheory
open scoped Classical BigOperators ENNReal unitInterval

namespace LorentzMirror.Affine

open Moments Retention Homogenization

noncomputable section

/-- The weighted conditional integral on a coarse atom is the sum of
the weighted conditional integrals on its fine children. Null atoms
occur with their zero original mass. -/
theorem finite_report_tower {Ω R U : Type*} [MeasurableSpace Ω] [Finite Ω]
    [MeasurableSingletonClass Ω] [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R]
    (μ : Measure Ω) [IsFiniteMeasure μ] (read : Ω → R) (hr : Measurable read)
    (forget : R → U) (r : U) (g : Ω → ℝ) :
    let F (b : R) := read ⁻¹' {b}
    let C := (forget ∘ read) ⁻¹' {r}
    (∑ b : R with forget b = r, μ.real (F b) * ∫ u, g u ∂cond μ (F b)) =
      μ.real C * ∫ u, g u ∂cond μ C := by
  intro F C
  let S := Finset.univ.filter (fun b : R => forget b = r)
  have hf (b : R) : MeasurableSet (F b) := hr (measurableSet_singleton b)
  have hc : MeasurableSet C := C.toFinite.measurableSet
  have hfine (b : R) (A : Set Ω) (hA : MeasurableSet A) :
      (μ (F b) • cond μ (F b)) A = μ (F b ∩ A) := by
    rw [Measure.smul_apply,smul_eq_mul,mul_comm,cond_mul_eq_inter (hf b) A μ]
  have hpart : ∑ b ∈ S, μ (F b) • cond μ (F b) = μ C • cond μ C := by
    ext A hA
    rw [Measure.finsetSum_apply]
    simp_rw [hfine _ _ hA]
    rw [Measure.smul_apply,smul_eq_mul,mul_comm,cond_mul_eq_inter hc A μ]
    have hunion : (⋃ b ∈ S, F b ∩ A) = C ∩ A := by
      ext x
      simp only [Set.mem_iUnion,Set.mem_inter_iff,Finset.mem_filter,Finset.mem_univ,true_and,
        F,C,S,Set.mem_preimage,Set.mem_singleton_iff,Function.comp_apply]
      exact ⟨fun ⟨b,hb,hx,hA⟩ => ⟨(congrArg forget hx).trans hb,hA⟩,
        fun ⟨hx,hA⟩ => ⟨read x,hx,rfl,hA⟩⟩
    rw [← measure_biUnion_finset _ (fun b _ => (hf b).inter hA), hunion]
    intro i _ j _ hij
    refine Set.disjoint_left.mpr fun x hx hy => hij ?_
    change read x = i ∧ x ∈ A at hx
    change read x = j ∧ x ∈ A at hy
    exact hx.1.symm.trans hy.1
  have hi (b : R) : Integrable g (μ (F b) • cond μ (F b)) :=
    ((SimpleFunc.ofFinite g).integrable_of_isFiniteMeasure (μ := cond μ (F b))).smul_measure (measure_ne_top _ _)
  have h := congrArg (fun ν : Measure Ω => ∫ u, g u ∂ν) hpart
  rw [integral_finsetSum_measure (fun b _ => hi b),integral_smul_measure,smul_eq_mul] at h
  simpa only [integral_smul_measure,smul_eq_mul,measureReal_def,S] using h

/-- Conditional terminal energy on an actual unsigned atom is assembled
from exactly its signed correction fibres, with their actual masses. -/
theorem unsigned_terminalPayoff_tower {d : ℕ} (V : CutVolume d)
    (keep : BoxFlags V → BoxBits V → Finset (Site d)) (p : ℝ) (axis : Fin d)
    (q : Option (UnsignedGrid V)) :
    let μ := fairProfileLaw V.sites V.cuts p
    let read := finiteObservedGrid V keep
    let E (u : FairProfile V.sites V.cuts) :=
      terminalCoordinatePayoff V p axis (profileEnvironment V.sites u.1)
    let C := observedUnsignedGrid V keep ⁻¹' {q}
    (∑ b : Option (FiniteObservedGrid V) with forgetGridSigns V b = q,
      μ.real (read ⁻¹' {b}) * ∫ u, E u ∂cond μ (read ⁻¹' {b})) =
      μ.real C * ∫ u, E u ∂cond μ C := by
  intro μ read E C
  letI : MeasurableSpace (Option (FiniteObservedGrid V)) := ⊤
  letI : IsProbabilityMeasure μ := by unfold μ; infer_instance
  have h := finite_report_tower μ read (measurable_of_countable read) (forgetGridSigns V) q E
  dsimp only at h
  convert h using 1
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext b
    simp
  · rfl

/-- The actual unsigned grid can be used directly as the conditioning
event of the physical covariance split. -/
theorem actual_unsignedGrid_first_split {d : ℕ} (V : CutVolume d)
    (keep : BoxFlags V → BoxBits V → Finset (Site d)) (u : FairProfile V.sites V.cuts)
    (hu : validMarkedProfile V u) (p : ℝ)
    (hpos : fairProfileLaw V.sites V.cuts p
      (observedUnsignedGrid V keep ⁻¹' {observedUnsignedGrid V keep u}) ≠ 0) :
    let K := keep (fun x => (u.1 x).1) (observedActiveBits V u)
    let ω := profileEnvironment V.sites u.1
    let μ := cond (fairProfileLaw V.sites V.cuts p)
      (observedUnsignedGrid V keep ⁻¹' {observedUnsignedGrid V keep u})
    ∀ (R : V.Orientation ω K) (w : V.Arrow ω K R → ℝ),
      (∀ x : V.sites, x.val ∈ K → (u.1 x).1 = true) →
      (∫ x, (∑ e, w e * Raw.unsignedReferenceSign V K u R x e)^2 ∂μ) ≤
        (∑ e, (w e)^2) +
          ∫ x, Raw.commonDual V K u R
            (fun e => w e * Raw.unsignedReferenceSign V K u R x e) ∂μ := by
  intro K ω μ R w hk
  have hF := observedUnsignedGrid_fibre V keep u hu
  have hp : fairProfileLaw V.sites V.cuts p (Raw.unsignedFibre V K u) ≠ 0 := hF ▸ hpos
  unfold μ
  rw [hF]
  exact Raw.actual_unsigned_first_split V K u p R w hk hp

end
end LorentzMirror.Affine
