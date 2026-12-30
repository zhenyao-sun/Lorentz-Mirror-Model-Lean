import LorentzMirror.Homogenization.RareRoot.RootedDecoratedGeometry
import LorentzMirror.Homogenization.RareRoot.RootedAnchorMeans

open LorentzMirror.Moments LorentzMirror.Retention MeasureTheory Filter Finset
open scoped Classical ENNReal NNReal unitInterval Topology BoundedContinuousFunction

namespace LorentzMirror.Homogenization

variable {d b B : ℕ} [NeZero b] [NeZero B]
set_option synthInstance.maxSize 512

abbrev DecoratedAnchorConfig (d R : ℕ) := (Fin d → Fin (2*R+1)) → ℕ × Site d

def decoratedAnchorFlag (q : Site d) (anchor : ℕ × Site d) : RootedDecorationFlag d :=
  rootedFrozenFlagName (.inr (.inr (q,anchor)))

/-- A finite list of actual old anchors at all cells of the test cube. -/
def decoratedAnchorPattern (q : Site d) (R : ℕ) (cfg : DecoratedAnchorConfig d R)
    (z : RootedDecorationSpace b d) : Prop :=
  ∀ x, z.2.1 (decoratedAnchorFlag (exclusionCubeSite q R x) (cfg x)) = 1

/-- The norm of the centered anchor average on one clopen pattern. -/
noncomputable def decoratedAnchorTest (q : Site d) (R : ℕ) (cfg : DecoratedAnchorConfig d R)
    (ref : Port d) (z : RootedDecorationSpace b d) : ℝ≥0 :=
  if decoratedAnchorPattern q R cfg z then
    ‖(∑ x, (z.2.2 (.inl ((cfg x).2,ref)) : ℂ)) / ((2*R+1 : ℕ) : ℂ)^d‖₊
  else 0

theorem continuous_decoratedAnchorTest (q : Site d) (R : ℕ) (cfg : DecoratedAnchorConfig d R)
    (ref : Port d) : Continuous (decoratedAnchorTest (b := b) q R cfg ref) := by
  let A (x : Fin d → Fin (2*R+1)) := {z : RootedDecorationSpace b d |
    z.2.1 (decoratedAnchorFlag (exclusionCubeSite q R x) (cfg x)) = 1}
  have hA (x) : IsClopen (A x) := by
    let j := decoratedAnchorFlag (exclusionCubeSite q R x) (cfg x)
    have hc : Continuous (fun z : RootedDecorationSpace b d => z.2.1 j) :=
      (continuous_apply j).comp continuous_snd.fst
    exact ⟨(isClosed_discrete {1}).preimage hc,(isOpen_discrete {1}).preimage hc⟩
  have hcl : IsClopen {z : RootedDecorationSpace b d | decoratedAnchorPattern q R cfg z} := by
    rw [show {z : RootedDecorationSpace b d | decoratedAnchorPattern q R cfg z} = ⋂ x, A x by
      ext z; simp [decoratedAnchorPattern,A]]
    exact isClopen_iInter_of_finite hA
  have hv (a : PhysicalDart d) : Continuous (fun z : RootedDecorationSpace b d => (z.2.2 a : ℂ)) :=
    continuous_subtype_val.comp ((continuous_apply a).comp continuous_snd.snd)
  unfold decoratedAnchorTest
  refine Continuous.if (by rw [hcl.frontier_eq]; simp) ?_ continuous_const
  exact continuous_nnnorm.comp ((continuous_finsetSum _ fun x _ =>
    hv (.inl ((cfg x).2,ref))).div_const _)

private theorem decoratedAnchorPattern_sample (L M K h : ℝ) (rank : State d → ℕ)
    (root : State d) (f : State d → ℂ) (hf : ∀ a, ‖f a‖ ≤ 1)
    (center : RootedSignedSample b d → ℂ) (hc : ∀ z, ‖center z‖ ≤ 1)
    (q : Site d) (R : ℕ) (cfg : DecoratedAnchorConfig d R) (z : RootedSignedSample b d) :
    decoratedAnchorPattern q R cfg (rootedJointDecoration (B := B) L M K h rank root f hf center hc z) ↔
      ∀ x, rootedOldAnchor (B := B) L M K h (exclusionCubeSite q R x) z = some (cfg x) := by
  unfold decoratedAnchorPattern
  apply forall_congr'
  intro x
  change rootedFlagBit _ = 1 ↔ _
  simp [rootedFlagBit]

private theorem decoratedAnchorTest_sample (L M K h : ℝ) (rank : State d → ℕ)
    (root : State d) (f : State d → ℂ) (hf : ∀ a, ‖f a‖ ≤ 1)
    (center : RootedSignedSample b d → ℂ) (hc : ∀ z, ‖center z‖ ≤ 1)
    (q : Site d) (R : ℕ) (cfg : DecoratedAnchorConfig d R) (ref : Port d) (z : RootedSignedSample b d) :
    decoratedAnchorTest q R cfg ref (rootedJointDecoration (B := B) L M K h rank root f hf center hc z) =
      if ∀ x, rootedOldAnchor (B := B) L M K h (exclusionCubeSite q R x) z = some (cfg x) then
        ‖rootedAnchorMean (B := B) L M K h rank f ref q R z - center z‖₊ else 0 := by
  rw [decoratedAnchorTest,decoratedAnchorPattern_sample]
  split_ifs with ha
  · congr 1
    unfold rootedAnchorMean exclusionCubeMean
    let D := ((2*R+1:ℕ):ℂ)^d
    let U (x : Fin d → Fin (2*R+1)) :=
      chartWalkMean (rootedInfiniteChart (B := B) L M K h rank z) (.inl ((cfg x).2,ref)) f
    have hu (x : Fin d → Fin (2*R+1)) :
        rootedAnchorWalkValue (B := B) L M K h rank f ref (exclusionCubeSite q R x) z = U x := by
      simp [rootedAnchorWalkValue,ha x,U]
    simp_rw [hu]
    change (∑ x, (U x - center z)) / D = (∑ x, U x) / D - center z
    rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow]
    simp only [Fintype.card_fin]
    have hd : D ≠ 0 := pow_ne_zero _ (by exact_mod_cast (show 2*R+1 ≠ 0 by omega))
    change ((∑ x, U x) - D * center z) / D = (∑ x, U x) / D - center z
    field_simp
  · rfl

/-- The countable nonnegative anchor test on the joint record. At a
sample with precisely one old anchor pattern, just its norm is paid. -/
noncomputable def decoratedAnchorMeanNorm (q : Site d) (R : ℕ) (ref : Port d)
    (z : RootedDecorationSpace b d) : ℝ≥0∞ :=
  ∑' cfg : DecoratedAnchorConfig d R, (decoratedAnchorTest q R cfg ref z : ℝ≥0∞)

/-- An upper bound for the original centered means survives the
joint weak limit. Finite sets of exact anchor patterns are tested
before the countable sum, so no continuity of anchor selection is
assumed. -/
theorem rootedJointDecoration_limit_anchorMean_le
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
    (q : Site d) (R : ℕ) (ref : Port d) (bound : ℕ → ℝ≥0∞) (T : ℝ≥0∞)
    (hbound : Tendsto bound atTop (𝓝 T))
    (hest : ∀ᶠ n in atTop,
      (∫⁻ z, ENNReal.ofReal
        ‖rootedAnchorMean (B := B) L M K h rank (payoffs n) ref q R z - centers n z‖
        ∂escapingSignedPalm p (rates n) root rank) ≤ bound n) :
    (∫⁻ z, decoratedAnchorMeanNorm q R ref z ∂law.toMeasure) ≤ T := by
  let μ (n : ℕ) : ProbabilityMeasure (RootedSignedSample b d) :=
    ⟨escapingSignedPalm p (rates n) root rank,
      escapingSignedPalm_isProbability p (rates n) (hpos n) root rank hθ⟩
  let record (n : ℕ) := rootedJointDecoration (B := B) L M K h rank root
    (payoffs n) (hf n) (centers n) (hc n)
  have hm₀ (cfg : DecoratedAnchorConfig d R) :
      Measurable (fun z : RootedDecorationSpace b d => (decoratedAnchorTest q R cfg ref z : ℝ≥0∞)) :=
    measurable_coe_nnreal_ennreal.comp (continuous_decoratedAnchorTest q R cfg ref).measurable
  unfold decoratedAnchorMeanNorm
  rw [lintegral_tsum fun cfg => (hm₀ cfg).aemeasurable,ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro S
  let F : RootedDecorationSpace b d →ᵇ ℝ≥0 := BoundedContinuousFunction.mkOfCompact
    ⟨fun z => ∑ cfg ∈ S, decoratedAnchorTest q R cfg ref z,
      continuous_finsetSum _ fun cfg _ => continuous_decoratedAnchorTest q R cfg ref⟩
  have hF : Measurable (fun z : RootedDecorationSpace b d => (F z : ℝ≥0∞)) :=
    measurable_coe_nnreal_ennreal.comp F.continuous.measurable
  have ht := ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp hlim F
  have hsample (n : ℕ) (z : RootedSignedSample b d) :
      F (record n z) ≤ ‖rootedAnchorMean (B := B) L M K h rank (payoffs n) ref q R z - centers n z‖₊ := by
    let P (cfg : DecoratedAnchorConfig d R) := ∀ x,
      rootedOldAnchor (B := B) L M K h (exclusionCubeSite q R x) z = some (cfg x)
    have hu (c e : DecoratedAnchorConfig d R) (hc : P c) (he : P e) : c = e :=
      funext fun x => Option.some.inj ((hc x).symm.trans (he x))
    change (∑ cfg ∈ S, decoratedAnchorTest q R cfg ref (record n z)) ≤ _
    have heq (cfg : DecoratedAnchorConfig d R) :
        decoratedAnchorTest q R cfg ref (record n z) =
          if P cfg then ‖rootedAnchorMean (B := B) L M K h rank (payoffs n) ref q R z - centers n z‖₊
          else 0 := decoratedAnchorTest_sample L M K h rank root (payoffs n) (hf n)
            (centers n) (hc n) q R cfg ref z
    simp_rw [heq]
    by_cases hS : ∃ cfg ∈ S, P cfg
    · obtain ⟨cfg,hcfg,hp⟩ := hS
      rw [Finset.sum_eq_single_of_mem cfg hcfg]
      · rw [ite_eq_left hp]
      · intro other _ hne
        exact ite_eq_right (fun h => hne (hu other cfg h hp))
    · exact le_of_eq_of_le (Finset.sum_eq_zero fun cfg hcfg => ite_eq_right (fun hn => hS ⟨cfg,hcfg,hn⟩)) bot_le
  have htest : ∀ᶠ n in atTop, (∫⁻ z, (F z : ℝ≥0∞) ∂((μ n).map (record n)).toMeasure) ≤ bound n := by
    filter_upwards [hest] with n hn
    change (∫⁻ z, (F z : ℝ≥0∞) ∂ Measure.map (record n) (μ n).toMeasure) ≤ _
    rw [lintegral_map hF (measurable_rootedJointDecoration L M K h rank root _ _ _ _ (hm n))]
    refine le_trans (lintegral_mono fun z => ?_) hn
    exact (ENNReal.coe_le_coe.mpr (hsample n z)).trans_eq (ENNReal.ofReal_eq_coe_nnreal (norm_nonneg _)).symm
  have he := le_of_tendsto_of_tendsto ht hbound htest
  rw [← lintegral_finsetSum _ (fun cfg _ => hm₀ cfg)]
  simpa only [F,BoundedContinuousFunction.mkOfCompact_apply,ContinuousMap.coe_mk,ENNReal.coe_finsetSum] using he

end LorentzMirror.Homogenization
