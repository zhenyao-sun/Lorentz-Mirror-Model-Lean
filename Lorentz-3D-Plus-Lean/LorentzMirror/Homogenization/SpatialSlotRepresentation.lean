import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.Analysis.Normed.Module.WeakDual

open Filter Set TopologicalSpace
open scoped Topology

namespace LorentzMirror.Homogenization

/-- A bounded linear limit on a dense family of slot tests determines
a unique Hilbert-space slot vector, with the same bound. The inner
product is linear in the test argument. -/
theorem spatialSlot_represent {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (D : Submodule ℂ H) (hd : Dense (D : Set H)) (L : D →ₗ[ℂ] ℂ)
    (C : ℝ) (hC : 0 ≤ C) (hL : ∀ f, ‖L f‖ ≤ C * ‖(f : H)‖) :
    ∃! w : H, (∀ f : D, inner ℂ w (f : H) = L f) ∧ ‖w‖ ≤ C := by
  have hd' : DenseRange (D.subtype : D →ₗ[ℂ] H) := by
    change Dense (Set.range ((↑) : D → H))
    convert hd using 1
    ext x
    exact ⟨fun ⟨y, hy⟩ => hy ▸ y.property, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  let L' := L.extendOfNorm D.subtype
  have hL' : ∀ f : D, L' f = L f :=
    LinearMap.extendOfNorm_eq hd' ⟨C,hL⟩
  let w := (InnerProductSpace.toDual ℂ H).symm L'
  have hw (f : D) : inner ℂ w (f : H) = L f :=
    (InnerProductSpace.toDual_symm_apply (𝕜 := ℂ) (E := H)).trans (hL' f)
  refine ⟨w,⟨hw,?_⟩,fun v hv => ?_⟩
  · change ‖(InnerProductSpace.toDual ℂ H).symm L'‖ ≤ C
    rw [LinearIsometryEquiv.norm_map]
    exact LinearMap.opNorm_extendOfNorm_le hd' hC hL
  · apply (InnerProductSpace.toDual ℂ H).injective
    apply ContinuousLinearMap.ext
    have he : (InnerProductSpace.toDual ℂ H v : H → ℂ) =
        (InnerProductSpace.toDual ℂ H w : H → ℂ) :=
      hd'.equalizer (InnerProductSpace.toDual ℂ H v).continuous
        (InnerProductSpace.toDual ℂ H w).continuous (funext fun f => (hv.1 f).trans (hw f).symm)
    exact congrFun he

/-- Measurability of a slot field can be checked on just one countable
dense family of scalar pairings. -/
theorem spatialSlot_measurable_of_pairings {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [PolishSpace H]
    [MeasurableSpace H] [BorelSpace H]
    (w : X → H) (v : ℕ → H) (hv : DenseRange v)
    (hm : ∀ n, Measurable (fun x => inner ℂ (w x) (v n))) : Measurable w := by
  let eval (x : H) (n : ℕ) := inner ℂ x (v n)
  have hc : Continuous eval := continuous_pi fun n => continuous_id.inner continuous_const
  have hi : Function.Injective eval := fun x y h =>
    hv.eq_of_inner_left ℂ (fun n => congrFun h n)
  exact (hc.measurableEmbedding hi).measurable_comp_iff.mp (measurable_pi_iff.mpr hm)

/-- A measurable family of scalar slot functionals on a dense test
space, with a uniform slot norm bound, is represented by a measurable
Hilbert-space field with that bound. -/
theorem spatialSlot_measurable_representation {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [PolishSpace H]
    [MeasurableSpace H] [BorelSpace H]
    (D : Submodule ℂ H) (v : ℕ → D) (hv : DenseRange (fun n => (v n : H)))
    (L : X → D →ₗ[ℂ] ℂ) (hm : ∀ n, Measurable (fun x => L x (v n)))
    (C : ℝ) (hC : 0 ≤ C) (hL : ∀ x f, ‖L x f‖ ≤ C * ‖(f : H)‖) :
    ∃ w : X → H, Measurable w ∧ ∀ x, (∀ f : D, inner ℂ (w x) (f : H) = L x f) ∧
      ‖w x‖ ≤ C := by
  have hr : Dense (Set.range (fun n => (v n : H))) := hv
  have hd : Dense (D : Set H) := hr.mono (by rintro _ ⟨n,rfl⟩; exact (v n).property)
  choose w hw using fun x => (spatialSlot_represent D hd (L x) C hC (hL x)).exists
  refine ⟨w,spatialSlot_measurable_of_pairings w (fun n => v n) hv ?_,hw⟩
  intro n
  convert hm n using 1
  funext x
  exact (hw x).1 (v n)

/-- On one bounded spatial region a uniformly bounded sequence of
Hilbert-space fields has a subsequence tested by all Hilbert pairings.
The limiting field retains the same Hilbert norm bound. -/
theorem spatialHilbert_subsequence {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H]
    (u : ℕ → H) (C : ℝ) (hC : ∀ n, ‖u n‖ ≤ C) :
    ∃ (r : ℕ → ℕ) (h : H), StrictMono r ∧ ‖h‖ ≤ C ∧
      ∀ f : H, Tendsto (fun n => inner ℂ (u (r n)) f) atTop (𝓝 (inner ℂ h f)) := by
  let U (n : ℕ) := (InnerProductSpace.toDual ℂ H (u n)).toWeakDual
  have hU (n : ℕ) : U n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ H) C := by
    change InnerProductSpace.toDual ℂ H (u n) ∈ Metric.closedBall (0 : StrongDual ℂ H) C
    simpa only [Metric.mem_closedBall, dist_eq_norm, sub_zero, LinearIsometryEquiv.norm_map] using hC n
  obtain ⟨j,hj,r,hr,hlim⟩ := (WeakDual.isSeqCompact_closedBall ℂ H (0 : StrongDual ℂ H) C) hU
  let h := (InnerProductSpace.toDual ℂ H).symm j.toStrongDual
  refine ⟨r,h,hr,?_,fun f => ?_⟩
  · change ‖(InnerProductSpace.toDual ℂ H).symm j.toStrongDual‖ ≤ C
    rw [LinearIsometryEquiv.norm_map]
    have hm : j.toStrongDual ∈ Metric.closedBall (0 : StrongDual ℂ H) C := hj
    rwa [Metric.mem_closedBall, dist_eq_norm, sub_zero] at hm
  · have he := ((WeakDual.eval_continuous f).continuousAt.tendsto.comp hlim)
    change Tendsto (fun n => InnerProductSpace.toDual ℂ H (u (r n)) f) atTop
      (𝓝 (j.toStrongDual f)) at he
    simpa only [h, InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_symm_apply] using he

end LorentzMirror.Homogenization
