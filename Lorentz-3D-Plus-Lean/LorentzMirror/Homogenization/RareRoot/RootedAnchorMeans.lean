import LorentzMirror.Homogenization.RareRoot.RootedDecoratedLimit
import LorentzMirror.Homogenization.RareRoot.CubeExclusion

open LorentzMirror.Moments LorentzMirror.Retention MeasureTheory
open scoped Classical

namespace LorentzMirror.Homogenization

variable {d b B : ℕ} [NeZero b] [NeZero B]

local instance rootedAnchorChoiceSpace : MeasurableSpace (Option (ℕ × Site d)) := ⊤
local instance rootedAnchorChoiceSingle : MeasurableSingletonClass (Option (ℕ × Site d)) :=
  ⟨fun _ => trivial⟩

private theorem measurable_rootedOldAnchor (L M K h : ℝ) (q : Site d) :
    Measurable (rootedOldAnchor (B := B) (b := b) L M K h q) := by
  apply measurable_to_countable'
  rintro (_ | ⟨m,x⟩)
  · have he :
        (rootedOldAnchor (B := B) (b := b) L M K h q) ⁻¹' {none} =
          (⋃ a : ℕ × Site d, {z | rootedOldAnchor (B := B) (b := b) L M K h q z = some a})ᶜ := by
      ext z
      cases hz : rootedOldAnchor (B := B) (b := b) L M K h q z <;> simp [hz]
    rw [he]
    exact (MeasurableSet.iUnion fun a : ℕ × Site d =>
      measurableSet_rootedOldAnchor_some (B := B) (b := b) L M K h q a.2 a.1).compl
  · exact measurableSet_rootedOldAnchor_some L M K h q x m

/-- The actual cut-walk value at the original retained anchor in a
coarse cell. The absent-anchor case is irrelevant under the original
hierarchy law and is set to zero. -/
noncomputable def rootedAnchorWalkValue (L M K h : ℝ) (rank : State d → ℕ)
    (f : State d → ℂ) (ref : Port d) (q : Site d) (z : RootedSignedSample b d) : ℂ :=
  match rootedOldAnchor (B := B) L M K h q z with
  | none => 0
  | some (_,a) => chartWalkMean (rootedInfiniteChart (B := B) L M K h rank z) (.inl (a,ref)) f

set_option maxHeartbeats 600000 in
theorem measurable_rootedAnchorWalkValue (L M K h : ℝ) (rank : State d → ℕ)
    (f : State d → ℂ) (hf : ∀ a, ‖f a‖ ≤ 1) (ref : Port d) (q : Site d) :
    Measurable (rootedAnchorWalkValue (B := B) (b := b) L M K h rank f ref q) := by
  let Z := RootedSignedSample b d
  let eval (p : Z × Option (ℕ × Site d)) : ℂ :=
    match p.2 with
    | none => 0
    | some (_,a) => chartWalkMean (rootedInfiniteChart (B := B) L M K h rank p.1) (.inl (a,ref)) f
  have hm : Measurable eval := by
    apply measurable_from_prod_countable_left
    rintro (_ | ⟨m,a⟩)
    · exact measurable_const
    · exact measurable_rootedInfiniteWalkMean (B := B) (b := b) L M K h rank f hf (.inl (a,ref))
  have ha : Measurable (fun z : Z => rootedOldAnchor (B := B) L M K h q z) :=
    measurable_rootedOldAnchor L M K h q
  exact hm.comp (measurable_id.prodMk ha)

theorem norm_rootedAnchorWalkValue_le (L M K h : ℝ) (rank : State d → ℕ)
    (f : State d → ℂ) (hf : ∀ a, ‖f a‖ ≤ 1) (ref : Port d) (q : Site d)
    (z : RootedSignedSample b d) :
    ‖rootedAnchorWalkValue (B := B) L M K h rank f ref q z‖ ≤ 1 := by
  unfold rootedAnchorWalkValue
  split
  · simp
  · exact norm_chartWalkMean_le _ _ _ (by norm_num) hf

/-- The exact dyadic anchor mean over the centered coarse observation
cube, in the same chart used by the verified split exclusion. -/
noncomputable def rootedAnchorMean (L M K h : ℝ) (rank : State d → ℕ)
    (f : State d → ℂ) (ref : Port d) (q : Site d) (R : ℕ) (z : RootedSignedSample b d) : ℂ :=
  exclusionCubeMean (fun x => rootedAnchorWalkValue (B := B) L M K h rank f ref x z) q R

theorem measurable_rootedAnchorMean (L M K h : ℝ) (rank : State d → ℕ)
    (f : State d → ℂ) (hf : ∀ a, ‖f a‖ ≤ 1) (ref : Port d) (q : Site d) (R : ℕ) :
    Measurable (rootedAnchorMean (B := B) (b := b) L M K h rank f ref q R) := by
  unfold rootedAnchorMean exclusionCubeMean
  exact (Finset.measurable_sum _ fun x _ => measurable_rootedAnchorWalkValue (B := B) L M K h
    rank f hf ref (exclusionCubeSite q R x)).div_const _

theorem norm_rootedAnchorMean_le (L M K h : ℝ) (rank : State d → ℕ)
    (f : State d → ℂ) (hf : ∀ a, ‖f a‖ ≤ 1) (ref : Port d) (q : Site d) (R : ℕ)
    (z : RootedSignedSample b d) :
    ‖rootedAnchorMean (B := B) L M K h rank f ref q R z‖ ≤ 1 := by
  unfold rootedAnchorMean exclusionCubeMean
  rw [norm_div,norm_pow,Complex.norm_natCast]
  apply div_le_one_of_le₀ _ (by positivity)
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun x _ =>
    norm_rootedAnchorWalkValue_le (B := B) L M K h rank f hf ref (exclusionCubeSite q R x) z).trans_eq (by simp))

end LorentzMirror.Homogenization
