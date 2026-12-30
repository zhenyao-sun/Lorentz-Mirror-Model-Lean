import LorentzMirror.Homogenization.SpatialAnchorHeightSlices
import LorentzMirror.Homogenization.SpatialAnchorWindowAlphabet

open Filter MeasureTheory Set
open scoped Classical ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b B d : ℕ} [NeZero b] [NeZero B]

/-- Read the actual selected word through the true first-retained
height cap. The output is absent on every discarded geometry. -/
noncomputable def cappedOriginalAnchorWord (L M K h : ℝ) (q : Site d) (i : Fin d) (J : ℕ)
    (z : AnchorGeometrySample b d) : Option (OriginalRouteWord d) :=
  if ∃ j ≤ J, z ∈ neighborAnchorHeightSlice (B := B) L M K h q i j then
    selectOriginalAnchorRoute (B := B) L M K h z q i else none

theorem measurableSet_cappedOriginalAnchorWord_some (L M K h : ℝ) (q : Site d)
    (i : Fin d) (J : ℕ) (word : OriginalRouteWord d) :
    MeasurableSet {z : AnchorGeometrySample b d |
      cappedOriginalAnchorWord (B := B) L M K h q i J z = some word} := by
  let F := ⋃ j : ℕ, ⋃ (_ : j ≤ J), neighborAnchorHeightSlice (B := B) (b := b) L M K h q i j
  have hF : MeasurableSet F := MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ =>
    measurableSet_neighborAnchorHeightSlice (B := B) (b := b) L M K h q i j
  have he : {z : AnchorGeometrySample b d |
      cappedOriginalAnchorWord (B := B) L M K h q i J z = some word} =
      F ∩ {z | selectOriginalAnchorRoute (B := B) L M K h z q i = some word} := by
    ext z
    simp only [Set.mem_ofPred_eq,Set.mem_inter_iff, F,Set.mem_iUnion,cappedOriginalAnchorWord]
    split
    · simp_all
    · simp_all
  rw [he]
  exact hF.inter (measurableSet_selectOriginalAnchorRoute_some (B := B) (NeZero.pos b) L M K h q i word)

theorem cappedOriginalAnchorWord_some_eligible (L M K h : ℝ) (q : Site d) (i : Fin d) (J : ℕ)
    (z : AnchorGeometrySample b d) (w : OriginalRouteWord d)
    (hw : cappedOriginalAnchorWord (B := B) L M K h q i J z = some w) :
    ∃ x y, (originalAnchorHeightRead (B := B) L M K h q z).map Prod.snd = some x ∧
      (originalAnchorHeightRead (B := B) L M K h (q + Port.displacement (i,true)) z).map Prod.snd = some y ∧
      originalRouteEligible (B := B) L M K h z q (2*b^J) x y w := by
  unfold cappedOriginalAnchorWord at hw
  split at hw
  · rename_i hcap
    obtain ⟨j,hj,m₁,m₂,x,y,hx,hy,hm⟩ := hcap
    obtain ⟨s₁,s₂,u,v,hu,hv,he⟩ := (selectOriginalAnchorRoute_some_iff L M K h z q i w).mp hw |>.1
    have h₁ : some (m₁,x) = some (s₁,u) := hx.symm.trans hu
    have h₂ : some (m₂,y) = some (s₂,v) := hy.symm.trans hv
    have hmax : max s₁ s₂ ≤ J := by
      have hm₁ : m₁ = s₁ := congrArg Prod.fst (Option.some.inj h₁)
      have hm₂ : m₂ = s₂ := congrArg Prod.fst (Option.some.inj h₂)
      rwa [← hm₁,← hm₂,hm]
    have hR : 2*b^(max s₁ s₂) ≤ 2*b^J :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (NeZero.pos b) hmax)
    refine ⟨u,v,by simp [originalAnchorHeightRead,hu],by simp [originalAnchorHeightRead,hv],he.1,he.2.1,fun a ha => ?_⟩
    obtain ⟨hgap,ha,hb,hwin,hblank,hfirst,hlast⟩ := he.2.2 a ha
    refine ⟨hgap,ha,hb,fun n hn k => ?_,hblank,hfirst,hlast⟩
    exact ((hwin n hn) k).trans (by exact_mod_cast hR)
  · contradiction

/-- The actual capped selector admits a finite, geometry-independent
alphabet of words. Its individual word events are measurable. -/
theorem finite_cappedOriginalAnchorWords (L M K h : ℝ) (q : Site d) (i : Fin d) (J : ℕ) :
    {w : OriginalRouteWord d | ∃ z : AnchorGeometrySample b d,
      cappedOriginalAnchorWord (B := B) L M K h q i J z = some w}.Finite := by
  refine (finite_originalRouteEligible_windowWords (B := B) (b := b) L M K h q (2*b^J)).subset ?_
  rintro w ⟨z,hz⟩
  obtain ⟨x,y,_,_,h⟩ := cappedOriginalAnchorWord_some_eligible L M K h q i J z w hz
  exact ⟨z,x,y,h⟩

end LorentzMirror.Homogenization
