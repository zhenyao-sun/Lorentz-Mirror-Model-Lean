module

public import Lorentz.Transport.ContactSourceSum
public import Lorentz.Transport.LargeContactClockEdit

@[expose] public section

namespace Lorentz.Transport.ContactSourceLane

open Exposure Geometry MeasureTheory ScaleParameterBudget Network.PhysicalEnergy Filter
open scoped Classical ENNReal

variable {q : ℝ} {hq : 0 < q ∧ q < 1} {n : ℕ → ℕ} {j : ℕ}
variable {input : EnergyInput q hq n j} {code : Dart ↪ ℕ} {v : ℕ} {hanchor : input.anchor = 0}

local notation "I" => Center q hq n j

/-- The actual diameter cutoff for the shared-lifetime translation. -/
noncomputable def smallInsertionBin (q : ℝ) (hq : 0 < q ∧ q < 1) (n : ℕ → ℕ) (j : ℕ) (s : ℝ) (v : ℕ) : Bool :=
  decide (2 * (2 : ℝ)^v ≤ proximity q hq n j s * (moderate q hq n j)^(-(1/40 : ℝ)) / 10)

/-- The actual completed mask and the recovery facts for both
nontrivial changed-coordinate branches. -/
structure LaneEditCertificate (x : ContactSourceLane input code v hanchor) (hv : 530 ≤ v)
    (hin : square input.anchor (energyRadius n j) ⊆ input.sites) (s : ℝ)
    (t : I ⊕ I → ℝ) : Prop where
  activity :
    (chosenInsertionAtomSample input s (x.outputAtom hv hin) (x.2.2.2.1.clocks t)).active =
      (chosenInsertionAtomSample input s x.1.source t).active
  shift : ∀ i, x.2.2.2.1 = .shift i →
    let b := x.outputAtom hv hin
    let u := insertionClockShift i t
    let P := chosenContactClockTest input s (b.chart u)
    let O := P.observe u
    let circuit := circuitTrace (fill input.sites input.exterior x.1.source.field) x.1.tag
    i ∈ O.active ∧ (∃ e ∈ circuit, b.nomination i = some e.head) ∧
      ∀ l ∈ O.active, l ≠ i → (∃ e ∈ circuit, b.nomination l = some e.head) →
        2 * mesh q hq n j + 2 * (2 : ℝ)^v ≤ P.threshold P.time * Real.exp (-O.mark l)
  clear : ∀ i, x.2.2.2.1 = .clear i →
    let b := x.outputAtom hv hin
    let P := chosenContactClockTest input s (b.chart t)
    let radius := alpha q hq n j * proximity q hq n j s + mesh q hq n j
    i ∈ b.retained ∧ b.nomination i = none ∧
      Eligible (fun l ↦ t (.inl l)) P.distance P.threshold (fun l ↦ t (.inr l)) P.start P.time i ∧
      dist (chosenContactCenter input i) (x.site hv hin).val.toPoint ≤ radius ∧
      2 * radius ≤ P.threshold P.time * Real.exp (-t (.inr i))

set_option maxHeartbeats 850000 in
/-- Every actual selected lane preserves the active physical energy
mask and registers the certificate for its changed coordinate. -/
theorem chosenContactLane_editCertificate_eventually
    (h : Tendsto (fun j ↦ packing q hq n j / heightBudget (n j)) atTop atTop) :
    ∀ᶠ j in atTop, ∀ (input : EnergyInput q hq n j) (code : Dart ↪ ℕ) (v count : ℕ)
      (hanchor : input.anchor = 0) (hv : 530 ≤ v)
      (hin : square input.anchor (energyRadius n j) ⊆ input.sites)
      (htile : ∀ (i : Center q hq n j) y, y ∈ (input.tile i).sites →
        dist (ArmCollisionSums.tileCenter input.anchor (selectedMeshIndex q hq n j) i.val).toPoint y.toPoint ≤ mesh q hq n j)
      (s : ℝ) (hs : startTime q hq n j ≤ s) (hT : s ≤ endTime q hq n j) (hs₀ : 0 ≤ s)
      (hband : v ∈ chosenTransportBand q hq n j s)
      (x : ContactSourceLane input code v hanchor) (t : (Center q hq n j) ⊕ (Center q hq n j) → ℝ),
      (∀ i, 0 ≤ t (.inr i)) → t ∈ x.sourceEvent hv s count (smallInsertionBin q hq n j s v) →
      LaneEditCertificate x hv hin s t := by
  have hM := moderate_tendsto q hq n (packing_tendsto q hq n h)
  filter_upwards [chosenSmallRetainedClockEdit_eventually h,chosenLargeRetainedClockEdit_eventually h,
    hM.eventually_ge_atTop (2 : ℝ)] with j hSmall hLarge hM
  intro input code v count hanchor hv hin htile s hs hT hs₀ hband x t hn ht
  let a := x.1.source
  let ω := fill input.sites input.exterior a.field
  let D := chosenContactClockTest input s (a.chart t)
  let tag := x.1.tag
  let C := x.1.chart hanchor
  let U := x.contact hv
  let w := x.site hv hin
  let d := x.2.2.2.2
  obtain ⟨hFiber,hTag,hGood,hRet,hEdit⟩ := ht
  have hL := (chosenBlockSide_bounds hs₀ hT (by linarith only [hM])).1
  have hBL := (Finset.mem_filter.mp hband).2
  have hvL : (2 : ℝ)^v ≤ blockSide q hq n j s := by
    have he : (moderate q hq n j) ^ (6 : ℝ) = (moderate q hq n j) ^ (6 : ℕ) :=
      Real.rpow_natCast _ 6
    simpa only [he,blockSide] using hBL.2
  obtain ⟨b,_,hWindow,hGoodBox⟩ := exists_goodContactBox_of_not_bad input code s v count (a.chart t)
    _ rfl (chosenInsertionAtomSample input s a t).active ω _ tag hL hvL hTag x.1.circuitInBin hGood
  let center := contactTrialBoxCenter input s b
  have hWin (e : Dart) (he : e ∈ circuitTrace ω tag) :
      e.head ∈ square input.anchor (energyRadius n j) ∧ dist center.toPoint e.head.toPoint ≤ 4 * blockSide q hq n j s := by
    have he' := ((mem_windowDarts _ _).mp ((Finset.mem_filter.mp hWindow).2.2.1 e he)).2
    exact Finset.mem_filter.mp he'
  have hw : w.val = U.physicalSite := rfl
  have hN (i : Center q hq n j) (y : Vertex) (hy : a.nomination i = some y) :
      dist (chosenContactCenter input i) y.toPoint ≤ mesh q hq n j := by
    obtain ⟨z,_,rfl⟩ := Option.map_eq_some_iff.mp hy
    exact htile i z.val z.property
  by_cases hCut : 2 * (2 : ℝ)^v ≤ proximity q hq n j s * (moderate q hq n j)^(-(1/40 : ℝ)) / 10
  · have hEdit' : ∃ i, circuitActiveNominee D.nomination ((circuitTrace ω tag).map Dart.head).toFinset
        (D.observe t).active = some i ∧ D.nomination i = some x.1.mark ∧ x.2.2.2.1 = .shift i := by
      simpa only [smallInsertionBin,decide_eq_true hCut,ite_true] using hEdit
    obtain ⟨i,hNominee,hNom,hShift⟩ := hEdit'
    obtain ⟨hi,y,hy,hiy⟩ := circuitActiveNominee_spec _ _ _ _ hNominee
    have hX : ∃ e ∈ circuitTrace ω tag, e.head = x.1.mark := by
      obtain ⟨e,he,hey⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
      exact ⟨e,he,hey.trans (Option.some.inj (hiy.symm.trans hNom))⟩
    have ho := hSmall input s a t code center count v tag x.1.mark C x.2.1 x.2.2.1 U w i d
      hw hv hs hs₀ x.1.circuitInBin hCut hWin hX hNom (((D.observe t).active_iff i).mp hi) hN hn hGoodBox
    refine ⟨?_,?_,?_⟩
    · unfold ContactSourceLane.outputAtom
      rw [hShift]
      exact ho.1
    · intro l hl
      have he : i = l := InsertionAtomAction.shift.inj (hShift.symm.trans hl)
      subst l
      unfold ContactSourceLane.outputAtom
      rw [hShift]
      obtain ⟨e,he,heq⟩ := hX
      exact ⟨ho.2.1,⟨e,he,by rw [heq]; exact hNom⟩,ho.2.2⟩
    · intro l hl
      nomatch hShift.symm.trans hl
  · have hEdit' : x.1.mark = 0 ∧ x.2.2.2.1 =
        largeContactAtomAction (rejectedContactNominees D (fun i ↦ t (.inl i)) (fun i ↦ t (.inr i)) U.physicalSite) := by
      simpa only [smallInsertionBin,decide_eq_false_iff_not.mpr hCut,Bool.false_eq_true,ite_false] using hEdit
    have hWide : proximity q hq n j s * (moderate q hq n j)^(-(1/40 : ℝ)) / 20 ≤ (2 : ℝ)^v := by
      linarith only [lt_of_not_ge hCut]
    have hNearW : dist center.toPoint w.val.toPoint ≤ 4 * blockSide q hq n j s := by
      obtain ⟨he,_⟩ := U.physicalCircuit_eq_circuitTrace
      rw [hw,← U.physicalSections.2.2.2.2,← U.physicalSections.2.2.2.1]
      exact (hWin _ he).2
    have ho := hLarge input s a t code center count v tag x.1.mark C x.2.1 x.2.2.1 U w d hRet hFiber
      hw hv hs hs₀ x.1.circuitInBin hBL.1 hWide hNearW hN hn hGoodBox
    have hSite : rejectedContactNominees D (fun i ↦ t (.inl i)) (fun i ↦ t (.inr i)) U.physicalSite =
        rejectedContactNominees D (fun i ↦ t (.inl i)) (fun i ↦ t (.inr i)) w.val :=
      congrArg (rejectedContactNominees D (fun i ↦ t (.inl i)) (fun i ↦ t (.inr i))) hw.symm
    refine ⟨?_,?_,?_⟩
    · unfold ContactSourceLane.outputAtom
      rw [hEdit'.2]
      change _ = _
      rw [hSite]
      exact ho.1
    · intro i hi
      have he := (hEdit'.2.trans (congrArg largeContactAtomAction hSite)).symm.trans hi
      unfold largeContactAtomAction at he
      split at he <;> nomatch he
    · intro i hi
      have he := (hEdit'.2.trans (congrArg largeContactAtomAction hSite)).symm.trans hi
      obtain ⟨hRetained,hNom,_,hE,hN,hSep⟩ := ho.2 i he
      unfold ContactSourceLane.outputAtom
      rw [hEdit'.2,hSite]
      exact ⟨hRetained,hNom,hE,hN,hSep⟩

theorem chosenContactLane_activity_eventually
    (h : Tendsto (fun j ↦ packing q hq n j / heightBudget (n j)) atTop atTop) :
    ∀ᶠ j in atTop, ∀ (input : EnergyInput q hq n j) (code : Dart ↪ ℕ) (v count : ℕ)
      (hanchor : input.anchor = 0) (hv : 530 ≤ v)
      (hin : square input.anchor (energyRadius n j) ⊆ input.sites)
      (htile : ∀ (i : Center q hq n j) y, y ∈ (input.tile i).sites →
        dist (ArmCollisionSums.tileCenter input.anchor (selectedMeshIndex q hq n j) i.val).toPoint y.toPoint ≤ mesh q hq n j)
      (s : ℝ) (hs : startTime q hq n j ≤ s) (hT : s ≤ endTime q hq n j) (hs₀ : 0 ≤ s)
      (hband : v ∈ chosenTransportBand q hq n j s)
      (x : ContactSourceLane input code v hanchor) (t : (Center q hq n j) ⊕ (Center q hq n j) → ℝ),
      (∀ i, 0 ≤ t (.inr i)) → t ∈ x.sourceEvent hv s count (smallInsertionBin q hq n j s v) →
      (chosenInsertionAtomSample input s (x.outputAtom hv hin) (x.2.2.2.1.clocks t)).active =
        (chosenInsertionAtomSample input s x.1.source t).active := by
  filter_upwards [chosenContactLane_editCertificate_eventually h] with j hCert
  intro input code v count hanchor hv hin htile s hs hT hs₀ hband x t hn ht
  exact (hCert input code v count hanchor hv hin htile s hs hT hs₀ hband x t hn ht).activity

/-- The actual transported clock law of one source lane, weighted by
its old physical and retained nomination atom. -/
noncomputable def transportedClockLaw (lane : ContactSourceLane input code v hanchor) (hv : 530 ≤ v)
    (s : ℝ) (count : ℕ) (small : Bool) : Measure (I ⊕ I → ℝ) :=
  let a := lane.1.source
  ((insertionAtomWeight input.exterior input.tile q input.mass a.retained a.field a.nomination •
      clockLaw I).restrict (lane.sourceEvent hv s count small)).map lane.2.2.2.1.clocks

/-- The score on the true completed field, evaluated with the
completed atom's physical active mask and its actual output clocks. -/
noncomputable def completedLaneCharge (lane : ContactSourceLane input code v hanchor) (hv : 530 ≤ v)
    (hin : square input.anchor (energyRadius n j) ⊆ input.sites) (s : ℝ)
    (B : Bool → ℕ) (hweak : 0 < (energyGeometry q hq n input.anchor j).weak) (u : I ⊕ I → ℝ) : ℝ≥0∞ :=
  let inside := square input.anchor (energyRadius n j)
  let geo := energyGeometry q hq n input.anchor j
  let cap := depthScoreCap (moderate q hq n j)
  let active := (chosenInsertionAtomSample input s (lane.outputAtom hv hin) u).active
  ENNReal.ofReal (∑ axis : Bool, (lane.contact hv).outputScore inside active geo axis hweak cap (B axis) Set.univ lane.2.2.2.2)

theorem measurable_completedLaneCharge (lane : ContactSourceLane input code v hanchor) (hv : 530 ≤ v)
    (hin : square input.anchor (energyRadius n j) ⊆ input.sites) (s : ℝ)
    (hs : startTime q hq n j ≤ s) (hM : 0 < moderate q hq n j)
    (B : Bool → ℕ) (hweak : 0 < (energyGeometry q hq n input.anchor j).weak) :
    Measurable (lane.completedLaneCharge hv hin s B hweak) :=
  (measurable_of_finite (fun a : SquareSample (square input.anchor (energyRadius n j)) ↦
    ENNReal.ofReal (∑ axis : Bool, (lane.contact hv).outputScore _ a.active
      (energyGeometry q hq n input.anchor j) axis hweak (depthScoreCap (moderate q hq n j))
      (B axis) Set.univ lane.2.2.2.2))).comp (measurable_chosenInsertionAtomSample input hs hM (lane.outputAtom hv hin))

set_option maxHeartbeats 500000 in
/-- The time and fixed nomination selection occur on the source side.
After applying the actual edit, the exact same weighted charge is
read on the completed physical atom and its output clock fiber. -/
theorem twoAxisCharge_lintegral_eq_completed (lane : ContactSourceLane input code v hanchor) (hv : 530 ≤ v)
    (hin : square input.anchor (energyRadius n j) ⊆ input.sites) (s : ℝ)
    (hs : startTime q hq n j ≤ s) (hM : 0 < moderate q hq n j) (count : ℕ) (small : Bool)
    (B : Bool → ℕ) (hweak : 0 < (energyGeometry q hq n input.anchor j).weak)
    (hAct : ∀ᵐ t ∂clockLaw I, t ∈ lane.sourceEvent hv s count small →
      (chosenInsertionAtomSample input s (lane.outputAtom hv hin) (lane.2.2.2.1.clocks t)).active =
        (chosenInsertionAtomSample input s lane.1.source t).active) :
    let a := lane.1.source
    insertionAtomWeight input.exterior input.tile q input.mass a.retained a.field a.nomination *
        (∫⁻ t in a.clockFiber (startTime q hq n j),
          ENNReal.ofReal (lane.twoAxisCharge hv s count small t B hweak) ∂clockLaw I) =
      ∫⁻ u in (lane.outputAtom hv hin).clockFiber (startTime q hq n j),
        lane.completedLaneCharge hv hin s B hweak u ∂lane.transportedClockLaw hv s count small := by
  intro a
  let S := startTime q hq n j
  let source := lane.sourceEvent hv s count small
  let ν := clockLaw I
  let b := lane.outputAtom hv hin
  let edit := lane.2.2.2.1
  let W := insertionAtomWeight input.exterior input.tile q input.mass a.retained a.field a.nomination
  let score := lane.completedLaneCharge hv hin s B hweak
  have hSource : MeasurableSet source := lane.measurableSet_sourceEvent hv s hs hM count small
  have hSub : source ⊆ a.clockFiber S := fun t ht ↦ (lane.sourceEvent_base hv s count small t ht).1
  have hScore : Measurable score := lane.measurable_completedLaneCharge hv hin s hs hM B hweak
  have hEq : ∀ᵐ t ∂ν,
      ENNReal.ofReal (lane.twoAxisCharge hv s count small t B hweak) = source.indicator (score ∘ edit.clocks) t := by
    filter_upwards [hAct] with t hAct
    by_cases ht : t ∈ source
    · rw [Set.indicator_of_mem ht]
      have he := congrArg (fun active : Finset Vertex ↦ ENNReal.ofReal
        (∑ axis : Bool, (lane.contact hv).outputScore (square input.anchor (energyRadius n j)) active
          (energyGeometry q hq n input.anchor j) axis hweak (depthScoreCap (moderate q hq n j))
            (B axis) Set.univ lane.2.2.2.2)) (hAct ht)
      unfold twoAxisCharge
      rw [if_pos ht]
      exact he.symm
    · rw [Set.indicator_of_notMem ht]
      unfold ContactSourceLane.twoAxisCharge
      rw [if_neg ht,ENNReal.ofReal_zero]
  have hRead : (∫⁻ t in a.clockFiber S, ENNReal.ofReal (lane.twoAxisCharge hv s count small t B hweak) ∂ν) =
      ∫⁻ t in source, score (edit.clocks t) ∂ν := by
    rw [lintegral_congr_ae (ae_restrict_of_ae hEq),lintegral_indicator hSource,
      Measure.restrict_restrict hSource,Set.inter_eq_left.mpr hSub]
    rfl
  rw [hRead]
  let p := lane.outputPairing hv
  let w := lane.site hv hin
  change W * (∫⁻ t in source, score (edit.clocks t) ∂ν) =
    ∫⁻ u in (edit.output a w p).clockFiber S, score u ∂(((W • ν).restrict source).map edit.clocks)
  rw [Measure.restrict_smul,Measure.map_smul (hf := edit.measurable_clocks.aemeasurable),
    Measure.restrict_smul,lintegral_smul_measure]
  congr 1
  exact (edit.output_lintegral a w p S ν source hSub score hScore).symm

end Lorentz.Transport.ContactSourceLane
