import LorentzMirror.Homogenization.RareRoot.RootedDecoratedAnchorLimit
import LorentzMirror.Homogenization.RareRoot.SelectedRouteAlmostSure
import LorentzMirror.Homogenization.RareRoot.ExclusionDyadicLimits

open LorentzMirror.Moments LorentzMirror.Retention MeasureTheory Filter
open scoped Classical ENNReal NNReal Topology

namespace LorentzMirror.Homogenization

variable {d n b B : ℕ} [NeZero b] [NeZero B]
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000

def frozenAnchorFlag (q : Site d) (a : ℕ × Site d) : RootedFrozenFlag d :=
  .inr (.inr (q,a))

def rootedFrozenAnchorOK (q : Site d) (z : RootedFrozenSpace b d) : Prop :=
  ∃! a : ℕ × Site d, z.2 (frozenAnchorFlag q a) = 1

theorem measurableSet_existsUnique_frozenAnchor (q : Site d) :
    MeasurableSet {z : RootedFrozenSpace b d | rootedFrozenAnchorOK q z} := by
  let A (a : ℕ × Site d) := {z : RootedFrozenSpace b d | z.2 (frozenAnchorFlag q a) = 1}
  have hm (a) : MeasurableSet (A a) :=
    measurableSet_eq_fun ((measurable_pi_apply (frozenAnchorFlag q a)).comp measurable_snd) measurable_const
  rw [show {z : RootedFrozenSpace b d | rootedFrozenAnchorOK q z} =
      ⋃ a, (A a ∩ ⋂ t, ⋂ _ : t ≠ a, (A t)ᶜ) by
    ext z
    simp only [rootedFrozenAnchorOK,Set.mem_setOf_eq,existsUnique_iff_exists,
      Set.mem_iUnion,Set.mem_inter_iff,Set.mem_iInter,Set.mem_compl_iff,A]
    apply exists_congr
    intro a
    constructor
    · rintro ⟨ha,hu⟩
      exact ⟨ha,fun t hne ht => hne (hu t ht)⟩
    · rintro ⟨ha,hu⟩
      exact ⟨ha,fun t ht => by by_contra hn; exact hu t hn ht⟩]
  exact MeasurableSet.iUnion fun a => (hm a).inter
    (MeasurableSet.iInter fun t => MeasurableSet.iInter fun _ => (hm t).compl)

theorem originalFrozenRecord_anchorOK (L M K h : ℝ) (q : Site d)
    (z : AnchorGeometrySample b d) (a : ℕ × Site d)
    (ha : zeroCutAnchor (B := B) L M K h (fun y => (z.2 y).1) (fun y => (z.2 y).2)
      (anchorGeometryDigits z) q = some a) :
    rootedFrozenAnchorOK q (originalFrozenRecord (B := B) L M K h z) := by
  unfold rootedFrozenAnchorOK
  simp only [originalFrozenRecord,frozenAnchorFlag,rootedFlagBit,ha]
  exact ⟨a,by simp,fun t ht => by simpa [eq_comm] using ht⟩

/-- In every decoded weak record, the old anchor at each coarse
cell is the unique one recorded by the original geometry marginal. -/
theorem rootedDecorated_ae_uniqueAnchors (hb : 3 ≤ b)
    (L K M : ℕ) (h p : ℝ) (hcap : 2*(K:ℝ) < B) (hsize : (K:ℝ)+1 < B) (hpos : 0 < h)
    (s : ℝ≥0∞) (hs : s ≤ 1/2)
    (w : ∀ (anchor : Site (n+3)) (top : ℕ), FullBoxWitnessBound anchor B b top p L K M h s)
    (root : State (n+3)) (law : ProbabilityMeasure (RootedDecorationSpace b (n+3)))
    (hlaw : law.toMeasure.map rootedFrozenProjection =
      (originalRoutePalm (b := b) p root).map (originalFrozenRecord (B := B) L M K h)) :
    ∀ᵐ z ∂law.toMeasure, ∀ q : Site (n+3), rootedFrozenAnchorOK q (rootedFrozenProjection z) := by
  apply ae_all_iff.mpr
  intro q
  have hA := measurableSet_existsUnique_frozenAnchor (b := b) q
  apply (ae_map_iff continuous_rootedFrozenProjection.measurable.aemeasurable hA).mp
  rw [hlaw]
  apply (ae_map_iff (measurable_originalFrozenRecord (B := B) (b := b) L M K h).aemeasurable hA).mpr
  filter_upwards [originalRoutePalm_ae_selectOriginalAnchorRoute hb L K M h p hcap hsize hpos s hs w root]
    with z hz
  obtain ⟨word,hword⟩ := hz q 0
  obtain ⟨j,j',x,x',hx,hx',_⟩ := ((selectOriginalAnchorRoute_some_iff L M K h z q 0 word).mp hword).1
  exact originalFrozenRecord_anchorOK L M K h q z (j,x) hx

noncomputable def decodedAnchorValue (ref : Port d) (z : RootedDecorationSpace b d) (q : Site d) : ℂ :=
  if hp : rootedFrozenAnchorOK q (rootedFrozenProjection z) then
    (z.2.2 (.inl (hp.exists.choose.2,ref)) : ℂ)
  else 0

local instance decodedAnchorOptionSpace : MeasurableSpace (Option (ℕ × Site d)) := ⊤
local instance decodedAnchorOptionSingleton : MeasurableSingletonClass (Option (ℕ × Site d)) :=
  ⟨fun _ => trivial⟩

theorem measurable_decodedAnchorValue (ref : Port d) (q : Site d) :
    Measurable (fun z : RootedDecorationSpace b d => decodedAnchorValue ref z q) := by
  let E : Set (RootedDecorationSpace b d) :=
    {z | rootedFrozenAnchorOK q (rootedFrozenProjection z)}
  have hm : MeasurableSet E := continuous_rootedFrozenProjection.measurable
    (measurableSet_existsUnique_frozenAnchor q)
  let choice (z : RootedDecorationSpace b d) : Option (ℕ × Site d) :=
    if hp : rootedFrozenAnchorOK q (rootedFrozenProjection z) then some hp.exists.choose else none
  have hs : Measurable choice := by
    apply measurable_to_countable'
    intro a
    cases a with
    | none =>
      convert hm.compl using 1
      ext z
      by_cases hz : z ∈ E <;> simp [choice,E] at hz ⊢ <;> simp [choice,E,hz]
    | some a =>
      convert hm.inter (measurableSet_eq_fun
        ((measurable_pi_apply (decoratedAnchorFlag q a)).comp (measurable_fst.comp measurable_snd))
        measurable_const) using 1
      ext z
      by_cases hz : rootedFrozenAnchorOK q (rootedFrozenProjection z)
      · change (choice z = some a) ↔ _ ∧ z.2.1 (decoratedAnchorFlag q a) = 1
        simp only [choice,dif_pos hz,Option.some.injEq,E,Set.mem_setOf_eq,hz,true_and]
        exact ⟨fun he => he ▸ hz.exists.choose_spec,fun he => hz.unique hz.exists.choose_spec he⟩
      · simp [choice,hz,E]
  let eval (p : RootedDecorationSpace b d × Option (ℕ × Site d)) : ℂ :=
    match p.2 with
    | none => 0
    | some a => (p.1.2.2 (.inl (a.2,ref)) : ℂ)
  have he : Measurable eval := by
    apply measurable_from_prod_countable_left
    rintro (_ | a)
    · exact measurable_const
    · exact measurable_subtype_coe.comp
        ((measurable_pi_apply (.inl (a.2,ref) : PhysicalDart d)).comp (measurable_snd.comp measurable_snd))
  have heq : (fun z : RootedDecorationSpace b d => decodedAnchorValue ref z q) =
      eval ∘ fun z => (z,choice z) := by
    funext z
    by_cases hz : rootedFrozenAnchorOK q (rootedFrozenProjection z) <;>
      simp [Function.comp_def,eval,choice,decodedAnchorValue,hz]
  rw [heq]
  exact he.comp (measurable_id.prodMk hs)

theorem ae_decodedAnchorMeanNorm_eq (law : ProbabilityMeasure (RootedDecorationSpace b d))
    (hanchors : ∀ᵐ z ∂law.toMeasure, ∀ q : Site d,
      rootedFrozenAnchorOK q (rootedFrozenProjection z))
    (q : Site d) (R : ℕ) (ref : Port d) :
    ∀ᵐ z ∂law.toMeasure, decoratedAnchorMeanNorm q R ref z =
      ENNReal.ofReal ‖exclusionCubeMean (decodedAnchorValue ref z) q R‖ := by
  filter_upwards [hanchors] with z hz
  let cfg (x : Fin d → Fin (2*R+1)) := (hz (exclusionCubeSite q R x)).exists.choose
  have hcfg : decoratedAnchorPattern q R cfg z := fun x => (hz (exclusionCubeSite q R x)).exists.choose_spec
  have hp (c : DecoratedAnchorConfig d R) (hc : decoratedAnchorPattern q R c z) : c = cfg :=
    funext fun x => (hz (exclusionCubeSite q R x)).unique (hc x) (hcfg x)
  unfold decoratedAnchorMeanNorm
  rw [tsum_eq_single cfg (fun c hc => by simp [decoratedAnchorTest,show ¬ decoratedAnchorPattern q R c z
    from fun hc' => hc (hp c hc')])]
  unfold decoratedAnchorTest exclusionCubeMean
  rw [ite_eq_left hcfg]
  have he (x : Fin d → Fin (2*R+1)) : decodedAnchorValue ref z (exclusionCubeSite q R x) =
      (z.2.2 (.inl ((cfg x).2,ref)) : ℂ) := by
    simp [decodedAnchorValue,hz,cfg]
  simp_rw [he]
  rw [ofReal_norm]
  rfl

theorem decodedAnchorMean_eLpNorm_eq (law : ProbabilityMeasure (RootedDecorationSpace b d))
    (hanchors : ∀ᵐ z ∂law.toMeasure, ∀ q : Site d,
      rootedFrozenAnchorOK q (rootedFrozenProjection z))
    (q : Site d) (R : ℕ) (ref : Port d) :
    eLpNorm (fun z => exclusionCubeMean (decodedAnchorValue ref z) q R) 1 law.toMeasure =
      ∫⁻ z, decoratedAnchorMeanNorm q R ref z ∂law.toMeasure := by
  have hm : Measurable (fun z : RootedDecorationSpace b d =>
      exclusionCubeMean (decodedAnchorValue ref z) q R) :=
    (Finset.measurable_sum _ (fun x _ => measurable_decodedAnchorValue ref (exclusionCubeSite q R x))).div_const _
  rw [eLpNorm_one_eq_lintegral_enorm hm.aestronglyMeasurable]
  apply lintegral_congr_ae
  filter_upwards [ae_decodedAnchorMeanNorm_eq law hanchors q R ref] with z hz
  rw [hz, ofReal_norm]

end LorentzMirror.Homogenization
