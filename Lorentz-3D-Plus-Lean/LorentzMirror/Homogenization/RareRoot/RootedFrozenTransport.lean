import LorentzMirror.Homogenization.RareRoot.RootedDecoratedGeometry
import Mathlib.MeasureTheory.Constructions.Polish.Basic

open MeasureTheory
open scoped Classical

namespace LorentzMirror.Homogenization

variable {b d B : ℕ} [NeZero b] [NeZero B]
set_option synthInstance.maxSize 512

/-- The frozen record retains each matching value, digit, and mark.
The additional anchor flags do not discard any original geometry. -/
theorem originalFrozenRecord_injective (L M K h : ℝ) :
    Function.Injective (originalFrozenRecord (B := B) (b := b) (d := d) L M K h) := by
  intro x y he
  refine Prod.ext (congrArg (fun z : RootedFrozenSpace b d => z.1) he) ?_
  funext q
  apply Prod.ext
  · have hq := congrFun (congrArg (fun z : RootedFrozenSpace b d => z.2) he) (.inl q)
    change rootedFlagBit ((x.2 q).1 = true) = rootedFlagBit ((y.2 q).1 = true) at hq
    cases hx : (x.2 q).1 <;> cases hy : (y.2 q).1 <;> simp_all [rootedFlagBit]
  · apply Subtype.ext
    funext i
    have hq := congrFun (congrArg (fun z : RootedFrozenSpace b d => z.2) he) (.inr (.inl (q,i,(x.2 q).2 i)))
    change rootedFlagBit ((x.2 q).2 i = (x.2 q).2 i) =
      rootedFlagBit ((y.2 q).2 i = (x.2 q).2 i) at hq
    by_contra hn
    have hn' : (y.2 q).2 i ≠ (x.2 q).2 i := fun hh => hn hh.symm
    simp [rootedFlagBit,hn'] at hq

/-- Any almost-sure assertion of the original geometry, including
the entire dyadic comparison window assertion, transfers via its
frozen record to every compatible geometry in the same limit law. -/
theorem ae_of_rootedFrozenProjection_marginal
    (L M K h : ℝ) (μ : Measure (AnchorGeometrySample b d))
    (ν : Measure (RootedDecorationSpace b d))
    (hm : ν.map rootedFrozenProjection = μ.map (originalFrozenRecord (B := B) L M K h))
    {P : AnchorGeometrySample b d → Prop} (hp : ∀ᵐ z ∂μ, P z) :
    ∀ᵐ v ∂ν, ∀ z, rootedFrozenProjection v = originalFrozenRecord (B := B) L M K h z → P z := by
  let F := originalFrozenRecord (B := B) (b := b) (d := d) L M K h
  have hF : MeasurableEmbedding F :=
    (measurable_originalFrozenRecord L M K h).measurableEmbedding
      (originalFrozenRecord_injective L M K h)
  obtain ⟨bad,hi,hbad,hzero⟩ := exists_measurable_superset_of_null (ae_iff.mp hp)
  let good := F '' badᶜ
  have hg : MeasurableSet good := hF.measurableSet_image.mpr hbad.compl
  have hh : ∀ᵐ a ∂μ.map F, a ∈ good := by
    apply (ae_map_iff hF.measurable.aemeasurable hg).mpr
    have hb : ∀ᵐ a ∂μ, a ∉ bad := ae_iff.mpr (by simpa using hzero)
    filter_upwards [hb] with a ha
    exact ⟨a,ha,rfl⟩
  rw [← hm] at hh
  filter_upwards [(ae_map_iff continuous_rootedFrozenProjection.measurable.aemeasurable hg).mp hh]
    with v hv z hz
  obtain ⟨a,ha,he⟩ := hv
  have hza := hF.injective (hz.symm.trans he.symm)
  by_contra hn
  exact ha (hi (hza ▸ hn))

end LorentzMirror.Homogenization
