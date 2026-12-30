import LorentzMirror.Homogenization.RareRoot.PlantedJointWindow
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

open Filter MeasureTheory Set ProbabilityTheory
open scoped Classical ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]

/-- The full marked frozen record and a finite family of signed
incidences converge jointly under the actual escaping Palm law. -/
theorem escapingSignedPalm_incidenceCylinder_tendsto {J : Type} [Fintype J]
    (L M K h p : ℝ) (root : State d) (rank : State d → ℕ) (hr : Function.Injective rank)
    (hb : 1 < b) (hθ : environmentLaw d p {ω | Nonreturning ω root} ≠ 0)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K h a) = 0)
    (rates : ℕ → I) (hpos : ∀ n, 0 < (rates n : ℝ))
    (hrates : Tendsto (fun n => (rates n : ℝ)) atTop (𝓝 0))
    (q : J → RootedIncidenceIndex d) (X : Set (RootedFrozenSpace b d)) (hX : MeasurableSet X)
    (T : Set (J → Fin 2)) :
    let signed (z : RootedSignedSample b d) :=
      (originalFrozenRecord (B := B) L M K h (z.1.1,z.1.2.1),
        fun i => rootedDecorationFlag (B := B) L M K h rank z (incidenceFlagName (q i)))
    let planted (z : AnchorGeometrySample b d × (State d → Bool)) :=
      let r := originalPhysicalRecord (B := B) L M K h root rank z
      (r.1,fun i => r.2 (q i))
    Tendsto (fun n => escapingSignedPalm p (rates n) root rank (signed ⁻¹' (X ×ˢ T))) atTop
      (𝓝 (((originalRoutePalm (b := b) p root).prod (commonSignLaw d)) (planted ⁻¹' (X ×ˢ T)))) := by
  intro signed planted
  let Γ := originalRoutePalm (b := b) p root
  let η := latticeThresholdLaw d
  let ν := commonSignLaw d
  let P := Γ.prod η
  haveI : IsProbabilityMeasure Γ := originalRoutePalm_probability p root hθ
  haveI : IsProbabilityMeasure η := by unfold η latticeThresholdLaw; infer_instance
  haveI : IsProbabilityMeasure ν := by unfold ν commonSignLaw; infer_instance
  have hT : MeasurableSet T := (Set.to_countable _).measurableSet
  let A := signed ⁻¹' (X ×ˢ T)
  let Q := planted ⁻¹' (X ×ˢ T)
  have hA : MeasurableSet A :=
    (((measurable_originalFrozenRecord L M K h).comp
      ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_fst.snd))).prodMk
      (Measurable.of_eval fun i => measurable_rootedDecorationFlag (B := B) L M K h rank (incidenceFlagName (q i))))
      (hX.prod hT)
  have hQ : MeasurableSet Q := by
    have hm := measurable_originalPhysicalRecord (B := B) (b := b) L M K h root rank hr
    exact (hm.fst.prodMk (Measurable.of_eval fun i => (measurable_pi_apply (q i)).comp hm.snd)) (hX.prod hT)
  let E := rootedDoubleSourceProjection (b := b) ⁻¹' escapingDoubleSource root rank
  let f (n : ℕ) (z : AnchorGeometrySample b d × (PhysicalBond d → I)) : RootedGridSample b d :=
    (z.1.1,z.1.2,forceRootCut (physicalBond root) (thresholdCuts (rates n) z.2))
  let G n z := ν[Prod.mk (f n z) ⁻¹' A | Prod.mk (f n z) ⁻¹' E]
  let H (z : AnchorGeometrySample b d × (PhysicalBond d → I)) := ν (Prod.mk z.1 ⁻¹' Q)
  have hE : MeasurableSet E := (rootedDoubleSourceProjection_preserves (b := b) p (rates 0)).measurable
    (measurableSet_escapingDoubleSource root rank)
  have hG n : Measurable (G n) := by
    have hf := (originalRoutePalm_threshold_fullGeometry (b := b) p (rates n) (hpos n) root rank).measurable
    have he z : G n z = (ν (Prod.mk (f n z) ⁻¹' E))⁻¹ * ν (Prod.mk (f n z) ⁻¹' (E ∩ A)) :=
      cond_apply (hE.preimage (measurable_const.prodMk measurable_id)) ν _
    rw [show G n = _ from funext he]
    exact ((measurable_measure_prodMk_left hE).comp hf).inv.mul
      ((measurable_measure_prodMk_left (hE.inter hA)).comp hf)
  have hH : Measurable H := (measurable_measure_prodMk_left hQ).comp measurable_fst
  have hg : (fun n => escapingSignedPalm p (rates n) root rank A) =
      fun n => ∫⁻ z, G n z ∂P := by
    funext n
    exact escapingSignedPalm_apply_thresholdSigns p (rates n) (hpos n) root rank A hA
  have hh : (Γ.prod ν) Q = ∫⁻ z, H z ∂P := by
    rw [Measure.prod_apply hQ]
    exact ((measurePreserving_fst (μ := Γ) (ν := η)).lintegral_comp
      (measurable_measure_prodMk_left hQ)).symm
  change Tendsto (fun n => escapingSignedPalm p (rates n) root rank A) atTop (𝓝 ((Γ.prod ν) Q))
  rw [hg,hh]
  apply tendsto_lintegral_of_dominated_convergence (μ := P) (fun _ => 1) hG
  · intro n
    exact ae_of_all _ fun z => prob_le_one
  · simp [P]
  have h0 := originalRoutePalm_ae_planted_inputs (B := B) L M K h p root hmiss
  have hbox₀ : ∀ᵐ g ∂(gridDigitLaw b d).prod (markedEnvironmentLaw d p),
      ∀ x, ∀ᶠ n in atTop, x ∈ digitRootBox B (anchorGeometryDigits g) n :=
    (Measure.quasiMeasurePreserving_fst (μ := gridDigitLaw b d) (ν := markedEnvironmentLaw d p)).ae
      (digitRootBox_exhausts_ae (B := B) (d := d) hb (NeZero.pos B))
  have hbox : ∀ᵐ g ∂Γ, ∀ x, ∀ᶠ n in atTop, x ∈ digitRootBox B (anchorGeometryDigits g) n :=
    cond_absolutelyContinuous.ae_le hbox₀
  have hMe : MeasurableSet {z | ∀ᶠ n in atTop, G n z = H z} := by
    have he : {z | ∀ᶠ n in atTop, G n z = H z} =
        ⋃ k : ℕ, ⋂ n : ℕ, ⋂ _ : k ≤ n, {z | G n z = H z} := by
      ext z
      simp [eventually_atTop]
    rw [he]
    exact MeasurableSet.iUnion fun k => MeasurableSet.iInter fun n =>
      MeasurableSet.iInter fun _ => measurableSet_eq_fun (hG n) hH
  have ha : ∀ᵐ z ∂P, ∀ᶠ n in atTop, G n z = H z := by
    apply (Measure.ae_prod_iff_ae_ae hMe).mpr
    filter_upwards [h0,hbox] with g hgeom hex
    let ω : Environment d := fun x => (g.2 x).2
    let C := zeroCutMarkedGridCore (B := B) L M K h (fun x => (g.2 x).1) ω (anchorGeometryDigits g)
    let boxes n := digitRootBox B (anchorGeometryDigits g) n
    filter_upwards [plantedThreshold_jointIncidence_eventually (B := B) L M K h g root rank hr
        rates hpos hrates hex hgeom.1 hgeom.2 q,
      plantedThreshold_rootReadouts_ae ω root rates hpos] with u hu hread
    filter_upwards [hu] with n hn
    let s := f n (g,u)
    obtain ⟨k,l,a,c,ha,hc⟩ := hread n
    have hsection : Prod.mk s ⁻¹' E = {bits | rootedOutgoingCutSource rank root (s,bits) ∧
        rootedOutgoingCutSource rank (reverseState root) (s,bits)} :=
      escapingSignedPalm_signSection_eq_sourceFlags rank hr s root hgeom.1 boxes hex ha hc
    have hC : zeroSampleCore (B := B) L M K h g = C := zeroSampleCore_eq_of_exhaustion L M K h g hex
    by_cases hgX : originalFrozenRecord (B := B) L M K h g ∈ X
    · change ν[Prod.mk s ⁻¹' A | Prod.mk s ⁻¹' E] = ν (Prod.mk g ⁻¹' Q)
      rw [hsection]
      convert hn T using 2
      · ext bits
        change (_ ∧ _) ↔ _
        exact and_iff_right hgX
      · ext bits
        change (originalFrozenRecord (B := B) L M K h g ∈ X ∧
          (fun i => plantedIncidenceFlag ω (zeroSampleCore (B := B) L M K h g) root rank bits (q i)) ∈ T) ↔
          (fun i => plantedIncidenceFlag ω C root rank bits (q i)) ∈ T
        rw [and_iff_right hgX,hC]
    · have he : Prod.mk s ⁻¹' A = ∅ := eq_empty_iff_forall_notMem.mpr fun _ hp => hgX hp.1
      have hq : Prod.mk g ⁻¹' Q = ∅ := eq_empty_iff_forall_notMem.mpr fun _ hp => hgX hp.1
      change ν[Prod.mk s ⁻¹' A | Prod.mk s ⁻¹' E] = ν (Prod.mk g ⁻¹' Q)
      rw [he,hq,measure_empty,measure_empty]
  filter_upwards [ha] with z hz
  exact tendsto_const_nhds.congr' (hz.mono fun _ hn => hn.symm)

end LorentzMirror.Homogenization
