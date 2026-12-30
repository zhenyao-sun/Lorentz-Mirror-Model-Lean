import LorentzMirror.Homogenization.RareRoot.PlantedCylinderTransfer
import Mathlib.MeasureTheory.Constructions.Cylinders

open Filter MeasureTheory Set ProbabilityTheory
open scoped Classical ENNReal NNReal Topology unitInterval BoundedContinuousFunction

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]

set_option synthInstance.maxSize 512

private theorem countablySpanning_of_univ {X : Type*} {S : Set (Set X)}
    (h : (univ : Set X) ∈ S) : IsCountablySpanning S :=
  ⟨fun _ => univ,fun _ => h,iUnion_const _⟩

private theorem isClopen_finCylinder {ι : Type*} {n : ℕ} (s : Finset ι)
    (T : Set (s → Fin n)) : IsClopen (cylinder (α := fun _ => Fin n) s T) :=
  (isClopen_discrete T).preimage (Finset.continuous_restrict s)

private theorem rootedPhysicalMeasure_ext_cylinders
    (μ ν : Measure (RootedPhysicalSpace b d)) [IsFiniteMeasure μ]
    (h : ∀ (s : Finset (Fin d × ℕ)) (X : Set (s → Fin b))
      (t : Finset (RootedFrozenFlag d)) (Y : Set (t → Fin 2))
      (u : Finset (RootedIncidenceIndex d)) (Z : Set (u → Fin 2)),
      μ ((cylinder s X ×ˢ cylinder t Y) ×ˢ cylinder u Z) =
      ν ((cylinder s X ×ˢ cylinder t Y) ×ˢ cylinder u Z)) : μ = ν := by
  let A := measurableCylinders (fun _ : Fin d × ℕ => Fin b)
  let D := measurableCylinders (fun _ : RootedFrozenFlag d => Fin 2)
  let C := measurableCylinders (fun _ : RootedIncidenceIndex d => Fin 2)
  let F := image2 (· ×ˢ ·) A D
  let U := image2 (· ×ˢ ·) F C
  have hA : univ ∈ A := univ_mem_measurableCylinders _
  have hD : univ ∈ D := univ_mem_measurableCylinders _
  have hC : univ ∈ C := univ_mem_measurableCylinders _
  have hF : univ ∈ F := ⟨univ,hA,univ,hD,by simp⟩
  have hU : univ ∈ U := ⟨univ,hF,univ,hC,by simp⟩
  have hgenF := generateFrom_eq_prod
    (generateFrom_measurableCylinders (α := fun _ : Fin d × ℕ => Fin b))
    (generateFrom_measurableCylinders (α := fun _ : RootedFrozenFlag d => Fin 2))
    (countablySpanning_of_univ hA) (countablySpanning_of_univ hD)
  have hgenU := generateFrom_eq_prod hgenF
    (generateFrom_measurableCylinders (α := fun _ : RootedIncidenceIndex d => Fin 2))
    (countablySpanning_of_univ hF) (countablySpanning_of_univ hC)
  have hpiA : IsPiSystem A := isPiSystem_measurableCylinders
  have hpiD : IsPiSystem D := isPiSystem_measurableCylinders
  have hpiC : IsPiSystem C := isPiSystem_measurableCylinders
  have hpi : IsPiSystem U := IsPiSystem.prod (IsPiSystem.prod hpiA hpiD) hpiC
  apply Measure.ext_of_generateFrom_of_iUnion U (fun _ => univ) hgenU.symm hpi
    (iUnion_const _) (fun _ => hU) (fun _ => measure_ne_top μ _)
  rintro _ ⟨_,⟨_,hX,_,hY,rfl⟩,_,hZ,rfl⟩
  obtain ⟨s,X,_,rfl⟩ := (mem_measurableCylinders _).mp hX
  obtain ⟨t,Y,_,rfl⟩ := (mem_measurableCylinders _).mp hY
  obtain ⟨u,Z,_,rfl⟩ := (mem_measurableCylinders _).mp hZ
  exact h s X t Y u Z

private theorem probability_apply_clopen_tendsto {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [CompactSpace X]
    (μ : ℕ → ProbabilityMeasure X) (ν : ProbabilityMeasure X)
    (ht : Tendsto μ atTop (𝓝 ν)) (S : Set X) (hS : IsClopen S) :
    Tendsto (fun n => (μ n).toMeasure S) atTop (𝓝 (ν.toMeasure S)) := by
  let F : X →ᵇ ℝ≥0 := BoundedContinuousFunction.mkOfCompact
    ⟨S.indicator (fun _ => 1),hS.continuous_indicator continuous_const⟩
  have hF (μ' : ProbabilityMeasure X) : (∫⁻ z, (F z : ℝ≥0∞) ∂μ'.toMeasure) = μ'.toMeasure S := by
    have he : (fun z => (F z : ℝ≥0∞)) = S.indicator (fun _ => 1) := by
      funext z
      change ENNReal.ofNNReal (S.indicator (fun _ => (1 : ℝ≥0)) z) = _
      by_cases hz : z ∈ S <;> simp [hz]
    rw [he,lintegral_indicator hS.1.measurableSet,lintegral_const,one_mul,
      Measure.restrict_apply MeasurableSet.univ,univ_inter]
  simpa only [hF] using ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp ht F

/-- Identification of the entire signed graph marginal of 03m's same
decorated weak limit, with all frozen and signed cylinder tests jointly. -/
theorem rootedJointDecoration_limit_physicalMarginal
    (L M K h p : ℝ) (root : State d) (rank : State d → ℕ) (hr : Function.Injective rank)
    (hb : 1 < b) (hθ : environmentLaw d p {ω | Nonreturning ω root} ≠ 0)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K h a) = 0)
    (rates : ℕ → I) (hpos : ∀ n, 0 < (rates n : ℝ))
    (hrates : Tendsto (fun n => (rates n : ℝ)) atTop (𝓝 0))
    (payoffs : ℕ → State d → ℂ) (hf : ∀ n a, ‖payoffs n a‖ ≤ 1)
    (centers : ℕ → RootedSignedSample b d → ℂ) (hc : ∀ n z, ‖centers n z‖ ≤ 1)
    (hm : ∀ n, Measurable (centers n)) (law : ProbabilityMeasure (RootedDecorationSpace b d))
    (hlim :
      let μ (n : ℕ) : ProbabilityMeasure (RootedSignedSample b d) :=
        ⟨escapingSignedPalm p (rates n) root rank,
          escapingSignedPalm_isProbability p (rates n) (hpos n) root rank hθ⟩
      Tendsto (fun n => (μ n).map (rootedJointDecoration (B := B) L M K h rank root
        (payoffs n) (hf n) (centers n) (hc n))) atTop (𝓝 law)) :
    law.toMeasure.map rootedPhysicalProjection =
      ((originalRoutePalm (b := b) p root).prod (commonSignLaw d)).map
        (originalPhysicalRecord (B := B) L M K h root rank) := by
  haveI : IsFiniteMeasure (law.toMeasure.map rootedPhysicalProjection) :=
    law.toMeasure.isFiniteMeasure_map _
  apply rootedPhysicalMeasure_ext_cylinders
  intro s X t Y u Z
  let frozen : Set (RootedFrozenSpace b d) := cylinder s X ×ˢ cylinder t Y
  let event : Set (RootedPhysicalSpace b d) := frozen ×ˢ cylinder u Z
  have hcl : IsClopen event := ((isClopen_finCylinder s X).prod
    (isClopen_finCylinder t Y)).prod (isClopen_finCylinder u Z)
  have hfr : MeasurableSet frozen := ((isClopen_finCylinder s X).prod (isClopen_finCylinder t Y)).1.measurableSet
  let μ (n : ℕ) : ProbabilityMeasure (RootedSignedSample b d) :=
    ⟨escapingSignedPalm p (rates n) root rank,
      escapingSignedPalm_isProbability p (rates n) (hpos n) root rank hθ⟩
  let record (n : ℕ) := rootedJointDecoration (B := B) L M K h rank root
    (payoffs n) (hf n) (centers n) (hc n)
  let laws (n : ℕ) := ((μ n).map (record n)).map rootedPhysicalProjection
  let limit := law.map rootedPhysicalProjection
  have ht := (ProbabilityMeasure.continuous_map continuous_rootedPhysicalProjection).continuousAt.tendsto.comp hlim
  have he n : (laws n).toMeasure event =
      escapingSignedPalm p (rates n) root rank
        ((fun z : RootedSignedSample b d =>
          (originalFrozenRecord (B := B) L M K h (z.1.1,z.1.2.1), fun i : u =>
            rootedDecorationFlag (B := B) L M K h rank z (incidenceFlagName i.val))) ⁻¹' (frozen ×ˢ Z)) := by
    change (Measure.map rootedPhysicalProjection (Measure.map (record n) (μ n).toMeasure)) event = _
    have hret := (continuous_rootedPhysicalProjection (b := b) (d := d)).measurable
    rw [Measure.map_map hret (measurable_rootedJointDecoration L M K h rank root _ _ _ _ (hm n)),
      Measure.map_apply (hret.comp (measurable_rootedJointDecoration L M K h rank root _ _ _ _ (hm n)))
        hcl.1.measurableSet]
    congr 1
    ext z
    change rootedPhysicalProjection (record n z) ∈ event ↔ _
    simp only [rootedPhysicalProjection,event,Set.mem_prod,Set.mem_preimage,mem_cylinder]
    rw [rootedFrozenProjection_jointDecoration]
    rfl
  have hlim' := probability_apply_clopen_tendsto laws limit ht event hcl
  simp only [he] at hlim'
  have hphys := escapingSignedPalm_incidenceCylinder_tendsto (B := B) L M K h p root rank hr
    hb hθ hmiss rates hpos hrates (fun i : u => i.val) frozen hfr Z
  change (law.toMeasure.map rootedPhysicalProjection) event =
    (((originalRoutePalm (b := b) p root).prod (commonSignLaw d)).map
      (originalPhysicalRecord (B := B) L M K h root rank)) event
  rw [Measure.map_apply (measurable_originalPhysicalRecord L M K h root rank hr) hcl.1.measurableSet]
  exact tendsto_nhds_unique hlim' hphys

end LorentzMirror.Homogenization
