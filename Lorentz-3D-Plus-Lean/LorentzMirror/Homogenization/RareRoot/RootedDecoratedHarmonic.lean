import LorentzMirror.Homogenization.RareRoot.RootedDecoratedLimit

open LorentzMirror.Moments LorentzMirror.Retention MeasureTheory Filter
open scoped Classical ENNReal NNReal unitInterval Topology BoundedContinuousFunction

namespace LorentzMirror.Homogenization

variable {d b B : ℕ} [NeZero b] [NeZero B]

set_option synthInstance.maxSize 512

/-- A finite outgoing-star test in the actual physical port names.
Both the complete outgoing mask and all selected head names are read. -/
def decoratedCoreStar (v : State d) (S : Finset (Port d))
    (heads : Port d → State d) (z : RootedDecorationSpace b d) : Prop :=
  (∀ a : Port d, z.2.1 (rootedOutgoingFlag (.inl (v.1,a))) = 1 ↔ a ∈ S) ∧
    (∀ a ∈ S, z.2.1 (rootedArrivalFlag (.inl (v.1,a)) (.inl (heads a))) = 1)

theorem isClopen_decoratedCoreStar (v : State d) (S : Finset (Port d))
    (heads : Port d → State d) :
    IsClopen {z : RootedDecorationSpace b d | decoratedCoreStar v S heads z} := by
  let F (flag : RootedDecorationFlag d) :=
    {z : RootedDecorationSpace b d | z.2.1 flag = 1}
  have hF (flag : RootedDecorationFlag d) : IsClopen (F flag) :=
    ⟨(isClosed_discrete {1}).preimage ((continuous_apply flag).comp continuous_snd.fst),
      (isOpen_discrete {1}).preimage ((continuous_apply flag).comp continuous_snd.fst)⟩
  let M (a : Port d) := if a ∈ S then F (rootedOutgoingFlag (.inl (v.1,a)))
    else (F (rootedOutgoingFlag (.inl (v.1,a))))ᶜ
  let H (a : Port d) := if a ∈ S then F (rootedArrivalFlag (.inl (v.1,a)) (.inl (heads a)))
    else Set.univ
  have hcM (a : Port d) : IsClopen (M a) := by unfold M; split <;> first | exact hF _ | exact (hF _).compl
  have hcH (a : Port d) : IsClopen (H a) := by unfold H; split <;> first | exact hF _ | exact isClopen_univ
  rw [show {z : RootedDecorationSpace b d | decoratedCoreStar v S heads z} =
      (⋂ a, M a) ∩ (⋂ a, H a) by
    ext z
    simp only [decoratedCoreStar, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
    apply and_congr
    · apply forall_congr'
      intro a
      by_cases ha : a ∈ S <;> simp [M,F,ha]
    · apply forall_congr'
      intro a
      by_cases ha : a ∈ S <;> simp [H,F,ha]]
  exact (isClopen_iInter_of_finite hcM).inter (isClopen_iInter_of_finite hcH)

/-- The local harmonic residual expressed only in finitely many
decorations and the finite outgoing-star observation. -/
noncomputable def decoratedCoreStarResidual (v : State d) (S : Finset (Port d))
    (heads : Port d → State d) (z : RootedDecorationSpace b d) : ℝ≥0 :=
  if decoratedCoreStar v S heads z then
    ‖(Fintype.card (PortCoin d) : ℂ) * (z.2.2 (.inl v) : ℂ) -
      ∑ u : PortCoin d, (z.2.2 (.inl ((selectPhysicalPort S u).elim v heads)) : ℂ)‖₊
  else 0

theorem continuous_decoratedCoreStarResidual (v : State d) (S : Finset (Port d))
    (heads : Port d → State d) :
    Continuous (decoratedCoreStarResidual (b := b) v S heads) := by
  unfold decoratedCoreStarResidual
  have hV (a : State d) : Continuous (fun z : RootedDecorationSpace b d => (z.2.2 (.inl a) : ℂ)) :=
    continuous_subtype_val.comp ((continuous_apply (Sum.inl a : PhysicalDart d)).comp continuous_snd.snd)
  refine Continuous.if (by rw [(isClopen_decoratedCoreStar (b := b) v S heads).frontier_eq]; simp) ?_
    continuous_const
  exact continuous_nnnorm.comp ((continuous_const.mul (hV v)).sub
    (continuous_finsetSum _ fun u _ => hV ((selectPhysicalPort S u).elim v heads)))

private theorem decoratedCoreStarResidual_sample_zero (L M K h : ℝ) (rank : State d → ℕ)
    (root : State d) (f : State d → ℂ) (hf : ∀ a, ‖f a‖ ≤ 1)
    (center : RootedSignedSample b d → ℂ) (hc : ∀ z, ‖center z‖ ≤ 1)
    (v : State d) (S : Finset (Port d)) (heads : Port d → State d) (z : RootedSignedSample b d) :
    decoratedCoreStarResidual v S heads (rootedJointDecoration (B := B) L M K h rank root f hf center hc z) = 0 := by
  let A := rootedInfiniteChart (B := B) L M K h rank z
  unfold decoratedCoreStarResidual
  split_ifs with hg
  · have hS : A.outgoing v.1 = S := by
      ext a
      exact (rootedDecorationFlag_outgoing_iff (B := B) L M K h rank z (.inl (v.1,a))).symm.trans (hg.1 a)
    have ha (a : Port d) (ha : a ∈ S) : A.jumpEnd (v.1,a) = .inl (heads a) :=
      (rootedDecorationFlag_arrival_iff (B := B) L M K h rank z _ _).mp (hg.2 a ha) |>.2
    have hnext (u : PortCoin d) :
        A.nextHead (.inl v) u = .inl ((selectPhysicalPort S u).elim v heads) := by
      change (match selectPhysicalPort (A.outgoing v.1) u with
        | none => (Sum.inl v : PhysicalDart d)
        | some a => A.jumpEnd (v.1,a)) = _
      rw [hS]
      cases he : selectPhysicalPort S u with
      | none => rfl
      | some a =>
        apply ha
        unfold selectPhysicalPort at he
        split at he
        · rw [← Option.some.inj he, ← mem_orderedPhysicalPorts]
          exact List.get_mem _ _
        · contradiction
    have hmean := chartWalkMean_first_step A (.inl v) f (R := 1) (by norm_num) hf
    simp_rw [hnext] at hmean
    let N := Fintype.card (PortCoin d)
    change ‖(N : ℂ) * (chartWalkMean A (.inl v) f - center z) -
      ∑ u : PortCoin d, (chartWalkMean A (.inl ((selectPhysicalPort S u).elim v heads)) f - center z)‖₊ = 0
    by_cases hn : N = 0
    · have he : IsEmpty (PortCoin d) := Fintype.card_eq_zero_iff.mp hn
      simp [hn]
    · have hn' : (N : ℂ) ≠ 0 := by exact_mod_cast hn
      have hmean' := (eq_div_iff hn').mp hmean
      rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_sub]
      change ‖(N : ℂ) * chartWalkMean A (.inl v) f - (N : ℂ) * center z -
        ((∑ u : PortCoin d, chartWalkMean A (.inl ((selectPhysicalPort S u).elim v heads)) f) -
          (N : ℂ) * center z)‖₊ = 0
      rw [mul_comm (N : ℂ) (chartWalkMean A (.inl v) f),hmean']
      simp
  · rfl

/-- Harmonicity at every fully observed finite retained core star
passes to the same weak limit as the original signed rooted geometry. -/
theorem rootedJointDecoration_limit_coreHarmonic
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
        (payoffs n) (hf n) (centers n) (hc n))) atTop (𝓝 law))
    (v : State d) (S : Finset (Port d)) (heads : Port d → State d) :
    ∀ᵐ z ∂law.toMeasure, decoratedCoreStarResidual v S heads z = 0 := by
  let F : RootedDecorationSpace b d →ᵇ ℝ≥0 := BoundedContinuousFunction.mkOfCompact
    ⟨decoratedCoreStarResidual (b := b) v S heads,continuous_decoratedCoreStarResidual v S heads⟩
  have hF : Measurable (fun z : RootedDecorationSpace b d => (F z : ℝ≥0∞)) :=
    measurable_coe_nnreal_ennreal.comp F.continuous.measurable
  let μ (n : ℕ) : ProbabilityMeasure (RootedSignedSample b d) :=
    ⟨escapingSignedPalm p (rates n) root rank,
      escapingSignedPalm_isProbability p (rates n) (hpos n) root rank hθ⟩
  let record (n : ℕ) := rootedJointDecoration (B := B) L M K h rank root
    (payoffs n) (hf n) (centers n) (hc n)
  have hterm (n : ℕ) : (∫⁻ z, (F z : ℝ≥0∞) ∂((μ n).map (record n)).toMeasure) = 0 := by
    change (∫⁻ z, (F z : ℝ≥0∞) ∂Measure.map (record n) (μ n).toMeasure) = 0
    rw [lintegral_map hF (measurable_rootedJointDecoration L M K h rank root _ _ _ _ (hm n))]
    have hfun (z : RootedSignedSample b d) : F (record n z) = 0 :=
      decoratedCoreStarResidual_sample_zero L M K h rank root (payoffs n) (hf n)
        (centers n) (hc n) v S heads z
    change (∫⁻ z, (F (record n z) : ℝ≥0∞) ∂(μ n).toMeasure) = 0
    simp [hfun]
  have hh := ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp hlim F
  have hz : (∫⁻ z, (F z : ℝ≥0∞) ∂law.toMeasure) = 0 :=
    tendsto_nhds_unique hh
      (tendsto_const_nhds.congr fun n => (hterm n).symm)
  filter_upwards [(lintegral_eq_zero_iff hF).mp hz] with z hz
  exact ENNReal.coe_eq_zero.mp hz

end LorentzMirror.Homogenization
