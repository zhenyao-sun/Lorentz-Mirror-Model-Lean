import LorentzMirror.Homogenization.RareRoot.PlantedPhysicalMarginal

open Filter MeasureTheory Set ProbabilityTheory
open scoped Classical Topology ENNReal

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]

set_option synthInstance.maxSize 512

/-- Decode a matching from its finite observed table. On a genuine
table, evaluating the chosen matching recovers every original entry. -/
noncomputable def decodeMatchingTable (T : Port d → Port d → Fin 2) : Matching d :=
  if h : ∃ M : Matching d, ∀ v w, T v w = 1 ↔ M v = w then h.choose else Matching.straight d

theorem decodeMatchingTable_original (M : Matching d) :
    decodeMatchingTable (fun v w => rootedFlagBit (M v = w)) = M := by
  have h : ∃ N : Matching d, ∀ v w, rootedFlagBit (M v = w) = 1 ↔ N v = w :=
    ⟨M,fun _ _ => rootedFlagBit_eq_one⟩
  rw [decodeMatchingTable,dite_eq_left h]
  apply Subtype.ext
  funext v
  exact (h.choose_spec v (M v)).mp (rootedFlagBit_eq_one.mpr rfl)

/-- The marked environment and digit field are decoded from the
existing frozen decoration coordinates. -/
noncomputable def decodeFrozenGeometry (z : RootedFrozenSpace b d) : AnchorGeometrySample b d :=
  (z.1,fun x => (decide (z.2 (.inl x) = 1),
    decodeMatchingTable (fun v w => z.2 (.inr (.inl (x,v,w))))))

theorem measurable_decodeFrozenGeometry :
    Measurable (decodeFrozenGeometry (b := b) (d := d)) := by
  apply measurable_fst.prodMk
  apply measurable_pi_iff.mpr
  intro x
  refine Measurable.prodMk ?_ ?_
  · exact (measurable_of_countable fun v : Fin 2 => decide (v = 1)).comp
      ((measurable_pi_apply (.inl x : RootedFrozenFlag d)).comp measurable_snd)
  · exact (measurable_of_countable (decodeMatchingTable (d := d))).comp
      (measurable_pi_iff.mpr fun v => measurable_pi_iff.mpr fun w =>
        (measurable_pi_apply (.inr (.inl (x,v,w)) : RootedFrozenFlag d)).comp measurable_snd)

theorem decodeFrozenGeometry_original (L M K h : ℝ) (g : AnchorGeometrySample b d) :
    decodeFrozenGeometry (originalFrozenRecord (B := B) L M K h g) = g := by
  refine Prod.ext ?_ ?_
  · rfl
  funext x
  apply Prod.ext
  · change decide (rootedFlagBit ((g.2 x).1 = true) = 1) = (g.2 x).1
    cases (g.2 x).1 <;> simp [rootedFlagBit_eq_one]
  · exact decodeMatchingTable_original (g.2 x).2

private theorem measurableSet_onRootOrbit (root a : State d) :
    MeasurableSet {ω : Environment d | physicalBond a ∈ trajectoryBonds ω root} := by
  have he : {ω : Environment d | physicalBond a ∈ trajectoryBonds ω root} =
      ⋃ n : ℤ, {ω | stateAtInt ω root n = a} ∪ {ω | stateAtInt ω (reverseState root) n = a} := by
    ext ω
    simp [mem_rootTrajectory_iff_orbit]
  rw [he]
  exact MeasurableSet.iUnion fun n => (measurableSet_eq_fun (measurable_stateAtInt root n)
    measurable_const).union (measurableSet_eq_fun (measurable_stateAtInt (reverseState root) n) measurable_const)

/-- Read each used orbit bit from a matching recorded outgoing flag.
The unit tape gives the reference orientation. Unused orbit bits
can be set to false without affecting the graph. -/
noncomputable def decodePhysicalBits (L M K h : ℝ) (root : State d) (rank : State d → ℕ)
    (z : RootedPhysicalSpace b d) (key : State d) : Bool :=
  let g := decodeFrozenGeometry z.1
  let ω : Environment d := fun x => (g.2 x).2
  let C := zeroSampleCore (B := B) L M K h g
  decide (∃ a : State d, PlantedDartValid ω C root (.inl a) ∧
    physicalBond a ∉ trajectoryBonds ω root ∧ zeroPathKey rank ω a = key ∧
    z.2 (.inr (.inl a)) = rootedFlagBit (zeroPathForward rank (fun _ => true) ω a = true))

theorem measurable_decodePhysicalBits (L M K h : ℝ) (root : State d)
    (rank : State d → ℕ) (hr : Function.Injective rank) :
    Measurable (decodePhysicalBits (B := B) (b := b) L M K h root rank) := by
  let Z := RootedPhysicalSpace b d
  let g (z : Z) := decodeFrozenGeometry z.1
  let ω (z : Z) : Environment d := fun x => ((g z).2 x).2
  let C (z : Z) := zeroSampleCore (B := B) L M K h (g z)
  have hg : Measurable g := measurable_decodeFrozenGeometry.comp measurable_fst
  have hω : Measurable ω := measurable_pi_iff.mpr fun x => measurable_snd.comp
    ((measurable_pi_apply x).comp hg.snd)
  apply measurable_pi_iff.mpr
  intro key
  let S (a : State d) := {z : Z | PlantedDartValid (ω z) (C z) root (.inl a) ∧
    physicalBond a ∉ trajectoryBonds (ω z) root ∧ zeroPathKey rank (ω z) a = key ∧
      z.2 (.inr (.inl a)) = rootedFlagBit (zeroPathForward rank (fun _ => true) (ω z) a = true)}
  have hS a : MeasurableSet (S a) := by
    have hc := hg (measurableSet_zeroSampleCore (B := B) L M K h a.1)
    have hf : Measurable (fun z : Z => zeroPathForward rank (fun _ => true) (ω z) a) :=
      (measurable_zeroPathForward rank hr a).comp
        (hω.prodMk (measurable_const (a := fun _ : State d => true)))
    have he : Measurable (fun z : Z => rootedFlagBit (zeroPathForward rank (fun _ => true) (ω z) a = true)) :=
      measurable_const.ite (hf (measurableSet_singleton true)) measurable_const
    exact (hc.inter (hω (measurableSet_nonreturning a))).inter
      ((hω (measurableSet_onRootOrbit root a)).compl.inter
        ((measurableSet_eq_fun ((measurable_zeroPathKey rank hr a).comp hω) measurable_const).inter
          (measurableSet_eq_fun ((measurable_pi_apply (.inr (.inl a) : RootedIncidenceIndex d)).comp measurable_snd) he)))
  have he : (fun z : Z => decodePhysicalBits (B := B) L M K h root rank z key) =
      fun z => if z ∈ ⋃ a : State d, S a then true else false := by
    funext z
    change decide (∃ a, z ∈ S a) = _
    by_cases hz : ∃ a, z ∈ S a <;> simp [hz,mem_iUnion]
  rw [he]
  exact measurable_const.ite (MeasurableSet.iUnion hS) measurable_const

private theorem zeroPathForward_reference (rank : State d → ℕ) (bits : State d → Bool)
    (ω : Environment d) (a : State d) :
    (zeroPathForward rank bits ω a = zeroPathForward rank (fun _ => true) ω a) ↔
      bits (zeroPathKey rank ω a) = true := by
  unfold zeroPathForward
  split <;> simp

theorem decodePhysicalBits_used_original (L M K h : ℝ) (root : State d) (rank : State d → ℕ)
    (g : AnchorGeometrySample b d) (bits : State d → Bool) (a : State d)
    (hv : PlantedDartValid (fun x => (g.2 x).2) (zeroSampleCore (B := B) L M K h g) root (.inl a))
    (ho : physicalBond a ∉ trajectoryBonds (fun x => (g.2 x).2) root) :
    let ω : Environment d := fun x => (g.2 x).2
    decodePhysicalBits (B := B) L M K h root rank (originalPhysicalRecord (B := B) L M K h root rank (g,bits))
      (zeroPathKey rank ω a) = bits (zeroPathKey rank ω a) := by
  intro ω
  let C := zeroSampleCore (B := B) L M K h g
  unfold decodePhysicalBits
  simp only [originalPhysicalRecord,decodeFrozenGeometry_original]
  have he (a : State d) (hh : PlantedDartValid ω C root (.inl a))
      (ha : physicalBond a ∉ trajectoryBonds ω root) :
      (plantedIncidenceFlag ω C root rank bits (.inr (.inl a)) =
        rootedFlagBit (zeroPathForward rank (fun _ => true) ω a = true)) ↔
        bits (zeroPathKey rank ω a) = true := by
    rw [show plantedIncidenceFlag ω C root rank bits (.inr (.inl a)) =
      rootedFlagBit (zeroPathForward rank bits ω a = true) from by
        apply rootedFlagBit_congr
        simp [plantedIncidenceFlag,incidenceTail,hh,plantedDartForward,
          plantedOrbitForward_off_root _ _ _ _ _ ha]]
    rw [← zeroPathForward_reference]
    cases hm : zeroPathForward rank bits ω a <;>
      cases hn : zeroPathForward rank (fun _ => true) ω a <;> simp [rootedFlagBit]
  have hiff :
      (∃ t : State d, PlantedDartValid ω C root (.inl t) ∧
        physicalBond t ∉ trajectoryBonds ω root ∧ zeroPathKey rank ω t = zeroPathKey rank ω a ∧
        plantedIncidenceFlag ω C root rank bits (.inr (.inl t)) =
          rootedFlagBit (zeroPathForward rank (fun _ => true) ω t = true)) ↔
        bits (zeroPathKey rank ω a) = true := by
    constructor
    · rintro ⟨t,hv',ho',hk,ht⟩
      exact hk ▸ (he t hv' ho').mp ht
    · intro hb
      exact ⟨a,hv,ho,rfl,(he a hv ho).mpr hb⟩
  apply Bool.eq_iff_iff.mpr
  simpa only [Bool.coe_iff_coe,decide_eq_true_eq] using hiff

noncomputable def replayPhysicalRecord (L M K h : ℝ) (root : State d) (rank : State d → ℕ)
    (z : RootedPhysicalSpace b d) : RootedPhysicalSpace b d :=
  originalPhysicalRecord (B := B) L M K h root rank
    (decodeFrozenGeometry z.1,decodePhysicalBits (B := B) L M K h root rank z)

theorem replayPhysicalRecord_original (L M K h : ℝ) (root : State d) (rank : State d → ℕ)
    (s : AnchorGeometrySample b d × (State d → Bool)) :
    replayPhysicalRecord (B := B) L M K h root rank
      (originalPhysicalRecord (B := B) L M K h root rank s) =
    originalPhysicalRecord (B := B) L M K h root rank s := by
  rcases s with ⟨g,bits⟩
  unfold replayPhysicalRecord
  have hh : decodeFrozenGeometry (originalPhysicalRecord (B := B) L M K h root rank (g,bits)).1 = g :=
    decodeFrozenGeometry_original (B := B) L M K h g
  rw [hh]
  refine Prod.ext ?_ ?_
  · rfl
  funext i
  let ω : Environment d := fun x => (g.2 x).2
  let C := zeroSampleCore (B := B) L M K h g
  let v := decodePhysicalBits (B := B) L M K h root rank
    (originalPhysicalRecord (B := B) L M K h root rank (g,bits))
  change plantedIncidenceFlag ω C root rank v i = plantedIncidenceFlag ω C root rank bits i
  apply rootedFlagBit_congr
  apply and_congr_right
  intro hv
  apply and_congr_left'
  generalize he : incidenceTail i = ar at *
  cases ar with
  | inr t => rfl
  | inl a =>
    by_cases hm : physicalBond a ∈ trajectoryBonds ω root
    · simp [plantedDartForward,plantedOrbitForward,hm]
    · have hk := decodePhysicalBits_used_original (B := B) L M K h root rank g bits a hv hm
      change v (zeroPathKey rank ω a) = bits (zeroPathKey rank ω a) at hk
      simp only [plantedDartForward,plantedOrbitForward_off_root _ _ _ _ _ hm,zeroPathForward,hk]

/-- The graph recovered from the signed joint marginal, almost surely
with the original port labels, original split root and retained core.
The same decoration supplies all harmonic-star and source observables. -/
theorem rootedDecoration_ae_plantedPhysicalAdapter
    (L M K h p : ℝ) (root : State d) (rank : State d → ℕ) (hr : Function.Injective rank)
    (hb : 1 < b)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K h a) = 0)
    (law : Measure (RootedDecorationSpace b d))
    (hlaw : law.map rootedPhysicalProjection =
      ((originalRoutePalm (b := b) p root).prod (commonSignLaw d)).map
        (originalPhysicalRecord (B := B) L M K h root rank)) :
    ∀ᵐ z ∂law,
      let g := decodeFrozenGeometry (rootedFrozenProjection z)
      let ω : Environment d := fun x => (g.2 x).2
      let C := zeroCutMarkedGridCore (B := B) L M K h (fun x => (g.2 x).1) ω (anchorGeometryDigits g)
      rootedFrozenProjection z = originalFrozenRecord (B := B) L M K h g ∧
      ∃ P : PlantedChartInput ω C root, P.rank = rank ∧ PlantedDecorationIncidence P z := by
  let Γ := originalRoutePalm (b := b) p root
  let ν := commonSignLaw d
  haveI : IsProbabilityMeasure ν := by unfold ν commonSignLaw; infer_instance
  have hGeom := originalRoutePalm_ae_planted_inputs (B := B) L M K h p root hmiss
  have hex₀ : ∀ᵐ g ∂(gridDigitLaw b d).prod (markedEnvironmentLaw d p),
      ∀ x, ∀ᶠ n in atTop, x ∈ digitRootBox B (anchorGeometryDigits g) n :=
    (Measure.quasiMeasurePreserving_fst (μ := gridDigitLaw b d) (ν := markedEnvironmentLaw d p)).ae
      (digitRootBox_exhausts_ae (B := B) (d := d) hb (NeZero.pos B))
  have hex : ∀ᵐ g ∂Γ, ∀ x, ∀ᶠ n in atTop, x ∈ digitRootBox B (anchorGeometryDigits g) n :=
    cond_absolutelyContinuous.ae_le hex₀
  obtain ⟨A,hA,hAm,hAg⟩ := (hGeom.and hex).exists_measurable_mem
  let proj := rootedPhysicalProjection (b := b) (d := d)
  let phys := originalPhysicalRecord (B := B) (b := b) L M K h root rank
  let replay := replayPhysicalRecord (B := B) (b := b) L M K h root rank
  let good := {z : RootedPhysicalSpace b d | decodeFrozenGeometry z.1 ∈ A ∧ replay z = z}
  have hrec := measurable_originalPhysicalRecord (B := B) (b := b) L M K h root rank hr
  have hreplay : Measurable replay := hrec.comp
    ((measurable_decodeFrozenGeometry.comp measurable_fst).prodMk
      (measurable_decodePhysicalBits L M K h root rank hr))
  have hgood : MeasurableSet good :=
    ((measurable_decodeFrozenGeometry.comp measurable_fst) hAm).inter
      (measurableSet_eq_fun hreplay measurable_id)
  have hrecGood : ∀ᵐ z ∂Γ.prod ν, phys z ∈ good := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := Γ) (ν := ν)).ae hA] with z hz
    refine ⟨?_,replayPhysicalRecord_original L M K h root rank z⟩
    change decodeFrozenGeometry (originalFrozenRecord (B := B) L M K h z.1) ∈ A
    rwa [decodeFrozenGeometry_original]
  have hp : ∀ᵐ z ∂law, proj z ∈ good := by
    have h : good ∈ ae (law.map proj) := by
      rw [hlaw]
      exact (mem_ae_map_iff hrec.aemeasurable hgood).mpr hrecGood
    exact (mem_ae_map_iff (continuous_rootedPhysicalProjection (b := b) (d := d)).measurable.aemeasurable hgood).mp h
  filter_upwards [hp] with z hz
  intro g ω C
  obtain ⟨hgeom,hexg⟩ := hAg g hz.1
  let bits := decodePhysicalBits (B := B) L M K h root rank (proj z)
  let P : PlantedChartInput ω C root := ⟨hgeom.1,hgeom.2,rank,hr,bits⟩
  refine ⟨(congrArg Prod.fst hz.2).symm,P,rfl,?_,?_⟩
  · intro a
    have hf := congrArg (fun v : RootedPhysicalSpace b d => v.2 (.inr a)) hz.2
    change plantedIncidenceFlag ω (zeroSampleCore (B := B) L M K h g) root rank bits (.inr a) =
      z.2.1 (rootedOutgoingFlag a) at hf
    rw [zeroSampleCore_eq_of_exhaustion L M K h g hexg] at hf
    rw [← hf]
    exact P.plantedIncidenceFlag_outgoing_iff a
  · intro a t
    have hf := congrArg (fun v : RootedPhysicalSpace b d => v.2 (.inl (a,t))) hz.2
    change plantedIncidenceFlag ω (zeroSampleCore (B := B) L M K h g) root rank bits (.inl (a,t)) =
      z.2.1 (rootedArrivalFlag a t) at hf
    rw [zeroSampleCore_eq_of_exhaustion L M K h g hexg] at hf
    rw [← hf]
    exact P.plantedIncidenceFlag_arrival_iff a t

/-- On the actual joint subsequential law, the decoded frozen record and
each physical incidence simultaneously agree with the planted graph. -/
theorem rootedJointDecoration_limit_plantedPhysicalAdapter
    (L M K h p : ℝ) (root : State d) (rank : State d → ℕ) (hr : Function.Injective rank)
    (hb : 1 < b) (hθ : environmentLaw d p {ω | Nonreturning ω root} ≠ 0)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K h a) = 0)
    (rates : ℕ → unitInterval) (hpos : ∀ n, 0 < (rates n : ℝ))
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
    ∀ᵐ z ∂law.toMeasure,
      let g := decodeFrozenGeometry (rootedFrozenProjection z)
      let ω : Environment d := fun x => (g.2 x).2
      let C := zeroCutMarkedGridCore (B := B) L M K h (fun x => (g.2 x).1) ω (anchorGeometryDigits g)
      rootedFrozenProjection z = originalFrozenRecord (B := B) L M K h g ∧
      ∃ P : PlantedChartInput ω C root, P.rank = rank ∧ PlantedDecorationIncidence P z :=
  rootedDecoration_ae_plantedPhysicalAdapter L M K h p root rank hr hb hmiss law.toMeasure
    (rootedJointDecoration_limit_physicalMarginal L M K h p root rank hr hb hθ hmiss
      rates hpos hrates payoffs hf centers hc hm law hlim)

end LorentzMirror.Homogenization
