import LorentzMirror.Homogenization.RareRoot.PlantedSplitTopology
import LorentzMirror.Homogenization.RareRoot.SelectedRouteAlmostSure
import LorentzMirror.Homogenization.RootedZeroCurrentLaw
import LorentzMirror.Homogenization.RootedVanishingCuts
import LorentzMirror.Homogenization.RootedZeroCutLongJumpLaw

open Filter MeasureTheory Set ProbabilityTheory
open scoped Classical ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments

variable {B b d : ℕ} [NeZero B] [NeZero b]

/-- The escaping Palm geometry has an escaping root and simultaneous
first hits for the original frozen rays, at the same retained scales. -/
theorem originalRoutePalm_ae_planted_inputs
    (L M K h p : ℝ) (root : State d)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K h a) = 0) :
    ∀ᵐ z ∂originalRoutePalm (b := b) p root,
      let ω : Environment d := fun x => (z.2 x).2
      let C := zeroCutMarkedGridCore (B := B) L M K h (fun x => (z.2 x).1) ω
        (anchorGeometryDigits z)
      Nonreturning ω root ∧ ∀ a, Nonreturning ω a →
        ∃ n, 0 < n ∧ (stateAt ω a n).1 ∈ C := by
  let μ := (gridDigitLaw b d).prod (markedEnvironmentLaw d p)
  let F : Set (AnchorGeometrySample b d) := {z | Nonreturning (fun x => (z.2 x).2) root}
  have hmeas : Measurable (fun z : AnchorGeometrySample b d => fun x => (z.2 x).2) :=
    measurable_pi_iff.mpr fun x => measurable_snd.comp ((measurable_pi_apply x).comp measurable_snd)
  have hF : MeasurableSet F := hmeas (measurableSet_nonreturning root)
  have hescape : ∀ᵐ z ∂originalRoutePalm (b := b) p root, z ∈ F := by
    change ∀ᵐ z ∂(μ F)⁻¹ • μ.restrict F, z ∈ F
    exact Measure.smul_absolutelyContinuous.ae_le (ae_restrict_mem hF)
  have hfirst := (cond_absolutelyContinuous (μ := μ) (s := F)).ae_le
    (ae_zeroCore_firstHit_of_miss_null (B := B) L M K h p hmiss)
  filter_upwards [hescape,hfirst] with z hz hf
  refine ⟨hz,fun a ha => ?_⟩
  obtain ⟨m,hm,_⟩ := hf a ha
  exact ⟨m+1,by omega,hm⟩

/-- The actual zero-cut Palm graph is available with no missed rays
at the source witness scales. -/
theorem originalRoutePalm_ae_planted_inputs_of_witness
    (p : ℝ) (hp : 0 < density p) (hB : 6 ≤ B) (hb : 16 * (3^d + 2) ≤ b)
    (hd : 0 < d) (transverse : Fin d → Fin d) (hne : ∀ i, transverse i ≠ i)
    (L K M N : ℕ) (hbudget : 2*d*N + (2*(M+1))*K ≤ B/3 + 1)
    (slope c κ : ℝ) (hc : 0 < c) (hκ : 0 < κ)
    (hsmall : ENNReal.ofReal (Real.exp (-κ)) ≤ 1/2)
    (hcost : c + Real.log ((((3*b)^d+1)^(3^d) : ℕ) : ℝ) ≤ (flagLowerMass d p).toReal * N)
    (hwitness : ∀ top, FullBoxWitnessBound (d := d)
      (fun _ => -((B*b^top/2 : ℕ) : ℤ)) B b top p L K M slope (ENNReal.ofReal (Real.exp (-κ))))
    (root : State d) :
    ∀ᵐ z ∂originalRoutePalm (b := b) p root,
      let ω : Environment d := fun x => (z.2 x).2
      let C := zeroCutMarkedGridCore (B := B) L M K slope (fun x => (z.2 x).1) ω
        (anchorGeometryDigits z)
      Nonreturning ω root ∧ ∀ a, Nonreturning ω a →
        ∃ n, 0 < n ∧ (stateAt ω a n).1 ∈ C :=
  originalRoutePalm_ae_planted_inputs L M K slope p root
    (rootedZeroCutMiss_measure_zero_of_witness p hp hB hb hd transverse hne
      L K M N hbudget slope c κ hc hκ hsmall hcost hwitness)

/-- The marginal under the original signed escaping two-source
conditioning is the actual marked Palm law used by the split graph. -/
theorem rootedEscapingDoubleSource_planted_geometry_map
    (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ)) (root : State d) (rank : State d → ℕ)
    (hp : environmentLaw d p {ω | Nonreturning ω root} ≠ 0) :
    (cond (rootedSignedLaw b d p rate)
      (rootedDoubleSourceProjection ⁻¹' escapingDoubleSource root rank)).map
      (fun s => (s.1.1,s.1.2.1)) = originalRoutePalm (b := b) p root := by
  have hm : Measurable (fun s : RootedSignedSample b d => (s.1.1,s.1.2.1)) :=
    (measurable_fst.comp measurable_fst).prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_fst))
  ext F hF
  rw [Measure.map_apply hm hF]
  exact rootedEscapingDoubleSource_marked_cond p rate hpos root rank hp F hF

/-- Common thresholds on the actual escaping marked geometry eventually
give the exact one-cut chart on each finite family of physical returns. -/
theorem originalRoutePalm_threshold_named_incidence
    (hb : 1 < b) (L M K h p : ℝ) (root : State d)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K h a) = 0)
    (rates : ℕ → I) (hrates : Tendsto (fun n => (rates n : ℝ)) atTop (𝓝 0))
    (rank : State d → ℕ) (hr : Function.Injective rank) (bits : State d → Bool) :
    ∀ᵐ z ∂(originalRoutePalm (b := b) p root).prod (latticeThresholdLaw d),
      let ω : Environment d := fun x => (z.1.2 x).2
      let C := zeroCutMarkedGridCore (B := B) L M K h (fun x => (z.1.2 x).1) ω
        (anchorGeometryDigits z.1)
      ∃ P : PlantedChartInput ω C root, P.rank = rank ∧ P.bits = bits ∧
        ∀ a : PlantedDart ω C root, ∀ᶠ n in atTop,
          let cut := forceRootCut (physicalBond root) (thresholdCuts (rates n) z.2)
          let V := CutVolume.mk (digitRootBox B (anchorGeometryDigits z.1) n) cut
          let core := finiteMarkedGridCore (B := B) L M K h (fun x => (z.1.2 x).1) ω
            (anchorGeometryDigits z.1) cut n
          namedReturn ω (finiteBoxCut V) (core : Set (Site d)) a.val =
            some ((plantedMatePair ω C root P.escapes P.firstHit P.rank P.rank_injective P.bits a).val.1,
              (P.mate a).val) := by
  let μ := originalRoutePalm (b := b) p root
  let ν := latticeThresholdLaw d
  haveI : IsProbabilityMeasure ν := by unfold ν latticeThresholdLaw; infer_instance
  have hfirst := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae
    (originalRoutePalm_ae_planted_inputs (B := B) L M K h p root hmiss)
  have hcuts := (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν)).ae
    (ae_thresholdCuts_eventually_false d rates hrates)
  have hex₀ : ∀ᵐ z ∂(gridDigitLaw b d).prod (markedEnvironmentLaw d p),
      ∀ x, ∀ᶠ n in atTop, x ∈ digitRootBox B (anchorGeometryDigits z) n :=
    (Measure.quasiMeasurePreserving_fst (μ := gridDigitLaw b d) (ν := markedEnvironmentLaw d p)).ae
      (digitRootBox_exhausts_ae (B := B) (d := d) hb (NeZero.pos B))
  have hex := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae
    (cond_absolutelyContinuous.ae_le hex₀)
  filter_upwards [hfirst,hcuts,hex] with z hP hz hbox
  intro ω C
  let P : PlantedChartInput ω C root := ⟨hP.1,hP.2,rank,hr,bits⟩
  refine ⟨P,rfl,rfl,fun a => ?_⟩
  have he := (plantedMatePair ω C root P.escapes P.firstHit P.rank P.rank_injective P.bits a).property.1
  have ht := plantedNamedWindow_eventually (B := B) (by omega : 0 < b) L M K h (fun x => (z.1.2 x).1) ω
    (anchorGeometryDigits z.1) root hP.1 (fun n => thresholdCuts (rates n) z.2)
    hbox hz (fun _ : Unit => a.val) (fun _ => (P.mate a).val)
    (fun _ => (plantedMatePair ω C root P.escapes P.firstHit P.rank P.rank_injective P.bits a).val.1)
    (fun _ => he)
  exact ht.mono fun _ hn => hn ()

end LorentzMirror.Homogenization
