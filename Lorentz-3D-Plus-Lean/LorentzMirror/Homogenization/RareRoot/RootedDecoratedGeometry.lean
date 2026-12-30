import LorentzMirror.Homogenization.RareRoot.RootedDecoratedLimit

open LorentzMirror.Moments LorentzMirror.Retention MeasureTheory Filter
open scoped Classical ENNReal unitInterval Topology

namespace LorentzMirror.Homogenization

variable {d b B : ℕ} [NeZero B] [NeZero b]

set_option synthInstance.maxSize 512

abbrev RootedFrozenFlag (d : ℕ) :=
  Site d ⊕ (Site d × Port d × Port d) ⊕ (Site d × ℕ × Site d)

abbrev RootedFrozenSpace (b d : ℕ) := (Fin d × ℕ → Fin b) × (RootedFrozenFlag d → Fin 2)

/-- The cut-free part of the joint record, including all original
anchor choices. Each coordinate is a fixed finite observation of
the joint record even though calculating the anchor is nonlocal. -/
def rootedFrozenFlagName : RootedFrozenFlag d → RootedDecorationFlag d
  | .inl x => .inl x
  | .inr (.inl t) => .inr (.inl t)
  | .inr (.inr t) => .inr (.inr (.inl t))

def rootedFrozenProjection (z : RootedDecorationSpace b d) : RootedFrozenSpace b d :=
  (z.1,fun j => z.2.1 (rootedFrozenFlagName j))

theorem continuous_rootedFrozenProjection :
    Continuous (rootedFrozenProjection (b := b) (d := d)) :=
  continuous_fst.prodMk (continuous_pi fun j =>
    (continuous_apply (rootedFrozenFlagName j)).comp continuous_snd.fst)

noncomputable def originalFrozenRecord (L M K h : ℝ) (z : AnchorGeometrySample b d) :
    RootedFrozenSpace b d :=
  (z.1,fun j => match j with
    | .inl x => rootedFlagBit ((z.2 x).1 = true)
    | .inr (.inl (x,v,w)) => rootedFlagBit ((z.2 x).2 v = w)
    | .inr (.inr (q,m,x)) => rootedFlagBit
      (zeroCutAnchor (B := B) L M K h (fun y => (z.2 y).1) (fun y => (z.2 y).2)
        (anchorGeometryDigits z) q = some (m,x)))

theorem measurable_originalFrozenRecord (L M K h : ℝ) :
    Measurable (originalFrozenRecord (B := B) (b := b) (d := d) L M K h) := by
  refine measurable_fst.prodMk (Measurable.of_eval fun j => ?_)
  rcases j with x | ⟨x,v,w⟩ | ⟨q,m,x⟩
  all_goals simp only [originalFrozenRecord,rootedFlagBit]
  all_goals apply measurable_const.ite _ measurable_const
  · exact measurableSet_eq_fun (measurable_fst.comp ((measurable_pi_apply x).comp measurable_snd))
      measurable_const
  · exact measurableSet_eq_fun ((measurable_of_countable fun M : Matching d => M v).comp
      (measurable_snd.comp ((measurable_pi_apply x).comp measurable_snd))) measurable_const
  · exact measurableSet_zeroCutAnchor_some (B := B) (NeZero.pos b) L M K h q x m

theorem rootedFrozenProjection_jointDecoration (L M K h : ℝ) (rank : State d → ℕ)
    (root : State d) (f : State d → ℂ) (hf : ∀ a, ‖f a‖ ≤ 1)
    (center : RootedSignedSample b d → ℂ) (hc : ∀ z, ‖center z‖ ≤ 1)
    (z : RootedSignedSample b d) :
    rootedFrozenProjection (rootedJointDecoration (B := B) L M K h rank root f hf center hc z) =
      originalFrozenRecord (B := B) L M K h (z.1.1,z.1.2.1) := by
  refine Prod.ext ?_ ?_
  · rfl
  funext j
  rcases j with x | ⟨x,v,w⟩ | ⟨q,m,x⟩ <;> rfl

/-- The original geometry and anchor-choice marginal is exactly
unchanged in every joint weak limit of the decorated rooted samples. -/
theorem rootedJointDecoration_limit_frozenMarginal
    (p : ℝ) (rank : State d → ℕ) (root : State d)
    (hθ : environmentLaw d p {ω | Nonreturning ω root} ≠ 0)
    (L M K h : ℝ) (rates : ℕ → I) (hpos : ∀ n, 0 < (rates n : ℝ))
    (payoffs : ℕ → State d → ℂ) (hf : ∀ n a, ‖payoffs n a‖ ≤ 1)
    (centers : ℕ → RootedSignedSample b d → ℂ) (hc : ∀ n z, ‖centers n z‖ ≤ 1)
    (hm : ∀ n, Measurable (centers n)) (law : ProbabilityMeasure (RootedDecorationSpace b d))
    (hlim :
      let μ (n : ℕ) : ProbabilityMeasure (RootedSignedSample b d) :=
        ⟨escapingSignedPalm p (rates n) root rank,
          escapingSignedPalm_isProbability p (rates n) (hpos n) root rank hθ⟩
      Tendsto (fun n => (μ n).map (rootedJointDecoration (B := B) L M K h rank root
        (payoffs n) (hf n) (centers n) (hc n))) atTop (𝓝 law)) :
    law.toMeasure.map rootedFrozenProjection =
      (originalRoutePalm (b := b) p root).map (originalFrozenRecord (B := B) L M K h) := by
  let μ (n : ℕ) : ProbabilityMeasure (RootedSignedSample b d) :=
    ⟨escapingSignedPalm p (rates n) root rank,
      escapingSignedPalm_isProbability p (rates n) (hpos n) root rank hθ⟩
  let record (n : ℕ) := rootedJointDecoration (B := B) L M K h rank root
    (payoffs n) (hf n) (centers n) (hc n)
  let orig : ProbabilityMeasure (AnchorGeometrySample b d) :=
    ⟨originalRoutePalm p root,originalRoutePalm_probability p root hθ⟩
  let K₀ := orig.map (originalFrozenRecord (B := B) L M K h)
  have he (n : ℕ) : ((μ n).map (record n)).map rootedFrozenProjection = K₀ := by
    apply Subtype.ext
    change Measure.map rootedFrozenProjection (Measure.map (record n) (μ n).toMeasure) = _
    have hp := rootedEscapingDoubleSource_originalRoutePalm_preserving
      (b := b) p (rates n) (hpos n) root rank hθ
    have hm₀ := measurable_originalFrozenRecord (B := B) (b := b) (d := d) L M K h
    rw [Measure.map_map continuous_rootedFrozenProjection.measurable
      (measurable_rootedJointDecoration L M K h rank root _ _ _ _ (hm n))]
    change Measure.map (rootedFrozenProjection ∘ record n) (μ n).toMeasure =
      Measure.map (originalFrozenRecord (B := B) L M K h) (originalRoutePalm (b := b) p root)
    rw [← hp.map_eq,Measure.map_map hm₀ hp.measurable]
    congr 1
    funext z
    exact rootedFrozenProjection_jointDecoration L M K h rank root _ _ _ _ z
  have ht := (ProbabilityMeasure.continuous_map continuous_rootedFrozenProjection).continuousAt.tendsto.comp hlim
  have hk : Tendsto (fun n => ((μ n).map (record n)).map rootedFrozenProjection) atTop (𝓝 K₀) :=
    tendsto_const_nhds.congr fun n => (he n).symm
  exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique ht hk)

end LorentzMirror.Homogenization
