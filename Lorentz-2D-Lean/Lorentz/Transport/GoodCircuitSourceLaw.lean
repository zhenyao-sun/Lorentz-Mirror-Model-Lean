module

public import Lorentz.Transport.ContactLaneMeasure
public import Lorentz.Transport.ExpectedContactCost

@[expose] public section

namespace Lorentz.Transport

open Exposure Geometry MeasureTheory ScaleParameterBudget Network.PhysicalEnergy Filter
open scoped Classical ENNReal

variable {q : ℝ} {hq : 0 < q ∧ q < 1} {n : ℕ → ℕ} {j : ℕ}

set_option maxHeartbeats 1800000 in
/-- The actual good-bin integrand is bounded by the finite sum of its
source lanes. The mark on a small circuit is chosen by the unique
active nominee at those clocks, while a large circuit selects the
centered mark. Each tagged circuit uses a single supporting chart. -/
theorem chosenGoodBin_le_sourceLanes_eventually
    (h : Tendsto (fun j ↦ packing q hq n j / heightBudget (n j)) atTop atTop) :
    ∀ᶠ j in atTop, ∀ (input : EnergyInput q hq n j) (code : Dart ↪ ℕ) (v count : ℕ)
      (hanchor : input.anchor = 0) (hv : 530 ≤ v) (s : ℝ) (hs : startTime q hq n j ≤ s)
      (hT : s ≤ endTime q hq n j) (hs₀ : 0 ≤ s) (hband : v ∈ chosenTransportBand q hq n j s)
      (htile : ∀ (i : Center q hq n j) y, y ∈ (input.tile i).sites →
        dist (ArmCollisionSums.tileCenter input.anchor (selectedMeshIndex q hq n j) i.val).toPoint y.toPoint ≤ mesh q hq n j)
      (hm : 0 < count) (hcap : (depthScoreCap (moderate q hq n j) : ℝ) ≤ (count : ℝ)/4)
      (a : InsertionLawAtom input.tile input.sites) (t : (Center q hq n j) ⊕ (Center q hq n j) → ℝ)
      (ht : t ∈ a.clockFiber (startTime q hq n j))
      (B : Bool → ℕ) (hweak : 0 < (energyGeometry q hq n input.anchor j).weak)
      (hB : ∀ axis η, ∀ i l : Network.ExposedVertex (square input.anchor (energyRadius n j))
        (chosenInsertionAtomSample input s a t).active,
        32 * (1 + responseResistance (energyGeometry q hq n input.anchor j) axis η hweak i l) ≤ responseBinScale (B axis)),
      (count : ℝ) * goodContactCircuitCharge input code s v count a.field (chosenInsertionAtomSample input s a t) t ≤
        42498432 * ∑ lane : ContactSourceLane input code v hanchor,
          if lane.1.source = a then lane.twoAxisCharge hv s count (ContactSourceLane.smallInsertionBin q hq n j s v) t B hweak
          else 0 := by
  have hM := moderate_tendsto q hq n (packing_tendsto q hq n h)
  filter_upwards [chosenSmallCircuit_uniqueActiveNominee_eventually h,hM.eventually_ge_atTop (2 : ℝ)]
    with j hMark hM
  intro input code v count hanchor hv s hs hT hs₀ hband htile hm hcap a t ht B hweak hB
  let ω := fill input.sites input.exterior a.field
  let sample := chosenInsertionAtomSample input s a t
  let active := sample.active
  let inside := square input.anchor (energyRadius n j)
  let cap := depthScoreCap (moderate q hq n j)
  let geo := energyGeometry q hq n input.anchor j
  let D := chosenContactClockTest input s (a.chart t)
  let small := ContactSourceLane.smallInsertionBin q hq n j s v
  let good := (transportCircuits code inside active ω cap).filter fun tag ↦ circuitInBin (circuitTrace ω tag) v ∧
    ¬ circuitHasBadContactBox input code s v count (a.chart t) (circuitTrace ω tag)
  let charge (tag : Dart) := circuitStarCharge (inside := inside) (active := active) geo ω tag
  have hL := (chosenBlockSide_bounds hs₀ hT (by linarith only [hM])).1
  have hvL : (2 : ℝ)^v ≤ blockSide q hq n j s := by
    have he : (moderate q hq n j) ^ (6 : ℝ) = (moderate q hq n j) ^ (6 : ℕ) :=
      Real.rpow_natCast _ 6
    simpa only [blockSide,he] using (Finset.mem_filter.mp hband).2.2
  have hKey (tag : good) :
      ∃ x : ContactSourceChart input code v,
        x.source = a ∧ x.tag = tag.val ∧
        (if small then ∃ i, circuitActiveNominee D.nomination
            ((circuitTrace ω tag.val).map Dart.head).toFinset (D.observe t).active = some i ∧
          D.nomination i = some x.mark
        else x.mark = 0) := by
    obtain ⟨hTag,hBin,hGood⟩ := Finset.mem_filter.mp tag.property
    have hPre : tag.val ∈ preclockCircuits code inside ω v :=
      transportCircuits_bin_subset_preclock _ _ _ _ _ _ (Finset.mem_filter.mpr ⟨hTag,hBin⟩)
    by_cases hSmall : 2 * (2 : ℝ)^v ≤ proximity q hq n j s * (moderate q hq n j)^(-(1/40 : ℝ)) / 10
    · obtain ⟨b,_,hWindow,hGoodBox⟩ := exists_goodContactBox_of_not_bad input code s v count (a.chart t)
        _ rfl active ω cap tag.val hL hvL hTag hBin hGood
      have hN (i : Center q hq n j) (y : Vertex) (hy : a.nomination i = some y) :
          dist (chosenContactCenter input i) y.toPoint ≤ mesh q hq n j := by
        obtain ⟨z,_,rfl⟩ := Option.map_eq_some_iff.mp hy
        exact htile i z.val z.property
      have hWin (e : Dart) (he : e ∈ circuitTrace ω tag.val) :
          dist (contactTrialBoxCenter input s b).toPoint e.head.toPoint ≤ 4 * blockSide q hq n j s :=
        (Finset.mem_filter.mp ((mem_windowDarts _ _).mp ((Finset.mem_filter.mp hWindow).2.2.1 e he)).2).2
      have hu := hMark input s a t code (contactTrialBoxCenter input s b) count v tag.val hs hs₀ hBin
        (Finset.mem_filter.mp hTag).2.2.2.2.1 hSmall hWin hN hGoodBox
      obtain ⟨i,⟨hi,e,he,hNom⟩,hUniqueOld⟩ := hu
      have hI : i ∈ (D.observe t).active := ((D.observe t).active_iff i).mpr hi
      have hNom' : ∃ x ∈ ((circuitTrace ω tag.val).map Dart.head).toFinset, D.nomination i = some x :=
        ⟨e.head,List.mem_toFinset.mpr (List.mem_map_of_mem he),hNom⟩
      have hUnique : ∃! i, i ∈ (D.observe t).active ∧
          ∃ x ∈ ((circuitTrace ω tag.val).map Dart.head).toFinset, D.nomination i = some x := by
        refine ⟨i,⟨hI,hNom'⟩,?_⟩
        rintro l ⟨hl,y,hy,hNomL⟩
        obtain ⟨f,hf,hfy⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
        exact hUniqueOld l ⟨((D.observe t).active_iff l).mp hl,f,hf,hfy.symm ▸ hNomL⟩
      have hMemb : e.head ∈ square 0 (energyRadius n j) := by
        simpa only [inside,hanchor] using ((mem_windowDarts _ _).mp ((Finset.mem_filter.mp hTag).2.2.1 e he)).2
      refine ⟨ContactSourceChart.of_mem a tag.val e.head hPre hMemb,rfl,rfl,?_⟩
      have hSmall' : small = true := decide_eq_true hSmall
      rw [if_pos hSmall']
      exact ⟨i,circuitActiveNominee_eq_some_of_unique _ _ _ _ hUnique hI hNom',hNom⟩
    · have hMemb : (0 : Vertex) ∈ square 0 (energyRadius n j) := by rw [mem_square]; simp
      refine ⟨ContactSourceChart.of_mem a tag.val 0 hPre hMemb,rfl,rfl,?_⟩
      have hSmall' : small = false := decide_eq_false_iff_not.mpr hSmall
      rw [if_neg (fun h ↦ Bool.noConfusion (hSmall'.symm.trans h))]
      rfl
  let chartKey (tag : good) := (hKey tag).choose
  have hEach (tag : good) :
      (count : ℝ) * charge tag.val ≤ 42498432 * ∑ l : ContactSourceLane input code v hanchor,
        if l.1 = chartKey tag then l.twoAxisCharge hv s count small t B hweak else 0 := by
    obtain ⟨ha,hTag,hSel⟩ := (hKey tag).choose_spec
    change (chartKey tag).source = a at ha
    change (chartKey tag).tag = tag.val at hTag
    obtain ⟨hTag',_,hGood⟩ := Finset.mem_filter.mp tag.property
    have hFiber : t ∈ (chartKey tag).source.clockFiber (startTime q hq n j) := ha.symm ▸ ht
    let isTag (a : InsertionLawAtom input.tile input.sites) (tag : Dart) :=
      tag ∈ transportCircuits code inside (chosenInsertionAtomSample input s a t).active
        (fill input.sites input.exterior a.field) cap
    let isGood (a : InsertionLawAtom input.tile input.sites) (tag : Dart) :=
      ¬ circuitHasBadContactBox input code s v count (a.chart t)
        (circuitTrace (fill input.sites input.exterior a.field) tag)
    have hTag'' : isTag (chartKey tag).source (chartKey tag).tag :=
      (congrArg₂ isTag ha hTag).mpr hTag'
    have hGood' : isGood (chartKey tag).source (chartKey tag).tag :=
      (congrArg₂ isGood ha hTag).mpr hGood
    let hasMark (a : InsertionLawAtom input.tile input.sites) (tag' : Dart) :=
      if small then
        let D := chosenContactClockTest input s (a.chart t)
        ∃ i, circuitActiveNominee D.nomination
          ((circuitTrace (fill input.sites input.exterior a.field) tag').map Dart.head).toFinset
          (D.observe t).active = some i ∧ D.nomination i = some (chartKey tag).mark
      else (chartKey tag).mark = 0
    have hSel' : hasMark (chartKey tag).source (chartKey tag).tag :=
      (congrArg₂ hasMark ha hTag).mpr hSel
    have hB' : ∀ axis η, ∀ i l : Network.ExposedVertex inside
      (chosenInsertionAtomSample input s (chartKey tag).source t).active,
      32 * (1 + responseResistance geo axis η hweak i l) ≤ responseBinScale (B axis) := ha.symm ▸ hB
    have h := contactSourceChart_charge_le_finite_lanes input code v count hanchor (chartKey tag) s t small
      hFiber hv hL hvL hm hcap (chosenRemovalLayout input htile).pairwise_disjoint
      hTag'' hGood' hSel' B hweak hB'
    let LHS (a : InsertionLawAtom input.tile input.sites) (tag : Dart) :=
      (count : ℝ) * circuitStarCharge (inside := inside) (active := (chosenInsertionAtomSample input s a t).active)
        geo (fill input.sites input.exterior a.field) tag
    exact (congrArg₂ LHS ha hTag).symm.le.trans h
  have hGoodEq : goodContactCircuitCharge input code s v count a.field sample t = ∑ tag ∈ good, charge tag := by
    unfold goodContactCircuitCharge good
    have he (tag : Dart) : circuitHasBadContactBox input code s v count (a.field,fun _ ↦ none,t) (circuitTrace ω tag) ↔
        circuitHasBadContactBox input code s v count (a.chart t) (circuitTrace ω tag) :=
      circuitHasBadContactBox_nomination_irrel input code s v count a.field _ a.nomination t _
    simp only [he,charge,ω,active,sample,inside,cap,geo]
  let cost (l : ContactSourceLane input code v hanchor) := l.twoAxisCharge hv s count small t B hweak
  have hSmallSum (l : ContactSourceLane input code v hanchor) :
      (∑ tag : good, if l.1 = chartKey tag then cost l else 0) ≤ if l.1.source = a then cost l else 0 := by
    by_cases hx : ∃ tag : good, l.1 = chartKey tag
    · obtain ⟨tag,hTag⟩ := hx
      rw [Finset.sum_eq_single tag]
      · rw [if_pos hTag,if_pos (hTag.symm ▸ (hKey tag).choose_spec.1)]
      · intro z _ hne
        rw [if_neg]
        intro he
        exact hne (Subtype.ext ((hKey z).choose_spec.2.1.symm.trans
          ((congrArg ContactSourceChart.tag (he.symm.trans hTag)).trans (hKey tag).choose_spec.2.1)))
      · exact fun h ↦ (h (Finset.mem_univ _)).elim
    · have hnot (tag : good) : l.1 ≠ chartKey tag := fun h ↦ hx ⟨tag,h⟩
      simp only [if_neg (hnot _),Finset.sum_const_zero]
      split
      · exact l.twoAxisCharge_nonneg hv s count small t B hweak
      · exact le_rfl
  rw [hGoodEq,Finset.mul_sum,← Finset.sum_attach]
  have hAttach : good.attach = Finset.univ := Finset.ext fun x ↦ by simp
  rw [hAttach]
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset good)) (fun tag _ ↦ hEach tag)
  calc
    _ ≤ ∑ tag : good, 42498432 * ∑ l : ContactSourceLane input code v hanchor,
        if l.1 = chartKey tag then cost l else 0 := hsum
    _ = 42498432 * ∑ tag : good, ∑ l : ContactSourceLane input code v hanchor,
        if l.1 = chartKey tag then cost l else 0 := (Finset.mul_sum _ _ _).symm
    _ = 42498432 * ∑ l : ContactSourceLane input code v hanchor, ∑ tag : good,
        if l.1 = chartKey tag then cost l else 0 := congrArg (fun a : ℝ ↦ 42498432 * a) Finset.sum_comm
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦ hSmallSum l) (by norm_num)

set_option maxHeartbeats 850000 in
/-- The good part of the actual expected bin cost is paid by the
weighted clock pushes of the finite contact lanes. All scores on the
right use the actual completed physical atoms and their clock fibers. -/
theorem chosenGoodBin_le_transportedLanes_eventually
    (h : Tendsto (fun j ↦ packing q hq n j / heightBudget (n j)) atTop atTop) :
    ∀ᶠ j in atTop, ∀ (input : EnergyInput q hq n j) (code : Dart ↪ ℕ) (v count : ℕ)
      (hanchor : input.anchor = 0) (hv : 530 ≤ v) (s : ℝ) (hs : startTime q hq n j ≤ s)
      (hT : s ≤ endTime q hq n j) (hs₀ : 0 ≤ s) (hband : v ∈ chosenTransportBand q hq n j s)
      (hin : square input.anchor (energyRadius n j) ⊆ input.sites)
      (htile : ∀ (i : Center q hq n j) y, y ∈ (input.tile i).sites →
        dist (ArmCollisionSums.tileCenter input.anchor (selectedMeshIndex q hq n j) i.val).toPoint y.toPoint ≤ mesh q hq n j)
      (hm : 0 < count) (hcap : (depthScoreCap (moderate q hq n j) : ℝ) ≤ (count : ℝ)/4)
      (B : Bool → ℕ) (hweak : 0 < (energyGeometry q hq n input.anchor j).weak)
      (hB : ∀ (active : Finset Vertex), active ⊆ square input.anchor (energyRadius n j) → ∀ axis η,
        ∀ i l : Network.ExposedVertex (square input.anchor (energyRadius n j)) active,
          32 * (1 + responseResistance (energyGeometry q hq n input.anchor j) axis η hweak i l) ≤ responseBinScale (B axis)),
      let μ := finiteExposureLaw input.sites input.exterior input.tile q hq input.mass input.cap
      let sample := SquareSample.fromExposure input.sites (square input.anchor (energyRadius n j)) input.exterior Finset.univ
        (centerDistance q hq n input.anchor j) (proximity q hq n j) (startTime q hq n j) s (alpha q hq n j)
      let small := ContactSourceLane.smallInsertionBin q hq n j s v
      (count : ℝ≥0∞) * (∫⁻ o, ENNReal.ofReal (goodContactCircuitCharge input code s v count o.1 (sample o) o.2.2)
        ∂μ) ≤ 42498432 * ∑ x : ContactSourceLane input code v hanchor,
          ∫⁻ t in (x.outputAtom hv hin).clockFiber (startTime q hq n j), x.completedLaneCharge hv hin s B hweak t
            ∂x.transportedClockLaw hv s count small := by
  have hM := moderate_tendsto q hq n (packing_tendsto q hq n h)
  filter_upwards [chosenGoodBin_le_sourceLanes_eventually h,
    ContactSourceLane.chosenContactLane_activity_eventually h,hM.eventually_ge_atTop (2 : ℝ)]
    with j hPoint hActivity hM
  intro input code v count hanchor hv s hs hT hs₀ hband hin htile hm hcap B hweak hB μ sample small
  classical
  let I := Center q hq n j
  let Lane := ContactSourceLane input code v hanchor
  let A := InsertionLawAtom input.tile input.sites
  let W (a : A) := insertionAtomWeight input.exterior input.tile q input.mass a.retained a.field a.nomination
  let S := startTime q hq n j
  let ν := clockLaw I
  let score (x : Lane) (t : I ⊕ I → ℝ) := ENNReal.ofReal (x.twoAxisCharge hv s count small t B hweak)
  let good (a : A) (t : I ⊕ I → ℝ) := ENNReal.ofReal
    (goodContactCircuitCharge input code s v count a.field (chosenInsertionAtomSample input s a t) t)
  have hM₀ : 0 < moderate q hq n j := by linarith only [hM]
  have hScore (x : Lane) : Measurable (score x) :=
    (x.measurable_twoAxisCharge hv s hs hM₀ count small B hweak).ennreal_ofReal
  have hNonnegClock : ∀ᵐ t : I ⊕ I → ℝ ∂ν, ∀ i : I, 0 ≤ t (.inr i) := by
    filter_upwards [clockLaw_ae_nonnegative (ι := I)] with t ht i
    exact ht (.inr i)
  have hEach (a : A) :
      (count : ℝ≥0∞) * (∫⁻ t in a.clockFiber S, good a t ∂ν) ≤
        42498432 * ∑ x : Lane, if x.1.source = a then ∫⁻ t in a.clockFiber S, score x t ∂ν else 0 := by
    have hP : ∀ᵐ t ∂ν.restrict (a.clockFiber S), (count : ℝ≥0∞) * good a t ≤
        42498432 * ∑ x : Lane, if x.1.source = a then score x t else 0 := by
      filter_upwards [ae_restrict_mem (a.measurableSet_clockFiber S)] with t ht
      have h := hPoint input code v count hanchor hv s hs hT hs₀ hband htile hm hcap a t ht B hweak
        (hB _ (chosenInsertionAtomSample input s a t).active_subset)
      have hN (x : Lane) (_ : x ∈ (Finset.univ : Finset Lane)) :
          0 ≤ (if x.1.source = a then x.twoAxisCharge hv s count small t B hweak else 0) := by
        split
        · exact x.twoAxisCharge_nonneg hv s count small t B hweak
        · rfl
      have hE := ENNReal.ofReal_le_ofReal h
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg count),ENNReal.ofReal_natCast,
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 42498432),ENNReal.ofReal_ofNat,
        ENNReal.ofReal_sum_of_nonneg hN] at hE
      have hIf (x : Lane) :
          ENNReal.ofReal (if x.1.source = a then x.twoAxisCharge hv s count small t B hweak else 0) =
            if x.1.source = a then score x t else 0 := by by_cases hx : x.1.source = a <;> simp [hx,score]
      simpa only [good,hIf] using hE
    have hi (x : Lane) : Measurable (fun t ↦ if x.1.source = a then score x t else 0) := by
      by_cases hx : x.1.source = a <;> simp only [hx,ite_true,ite_false] <;> first | exact hScore x | exact measurable_const
    have hSum :
        (∫⁻ t in a.clockFiber S, ∑ x : Lane, if x.1.source = a then score x t else 0 ∂ν) =
          ∑ x : Lane, if x.1.source = a then ∫⁻ t in a.clockFiber S, score x t ∂ν else 0 := by
      rw [lintegral_finsetSum _ (fun x _ ↦ hi x)]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : x.1.source = a <;> simp [hx]
    rw [← hSum,← lintegral_const_mul' _ _ (by simp),← lintegral_const_mul' _ _ (by simp)]
    exact lintegral_mono_ae hP
  rw [chosenGoodCircuit_lintegral_insertionAtoms input code s v count hs hM₀,Finset.mul_sum]
  have hTotal : (∑ a : A, (count : ℝ≥0∞) * (W a * (∫⁻ t in a.clockFiber S, good a t ∂ν))) ≤
        42498432 * ∑ x : Lane, W x.1.source * (∫⁻ t in x.1.source.clockFiber S, score x t ∂ν) := by
    calc
      _ ≤ ∑ a : A, 42498432 * ∑ x : Lane, if x.1.source = a then W a * ∫⁻ t in a.clockFiber S, score x t ∂ν else 0 := by
        apply Finset.sum_le_sum
        intro a _
        calc
          _ = W a * ((count : ℝ≥0∞) * (∫⁻ t in a.clockFiber S, good a t ∂ν)) := by ac_rfl
          _ ≤ W a * (42498432 * ∑ x : Lane, if x.1.source = a then ∫⁻ t in a.clockFiber S, score x t ∂ν else 0) :=
            mul_le_mul' le_rfl (hEach a)
          _ = _ := by
            rw [← mul_assoc,mul_comm (W a) (42498432 : ℝ≥0∞),mul_assoc,Finset.mul_sum]
            apply congrArg (fun z : ℝ≥0∞ ↦ 42498432 * z)
            apply Finset.sum_congr rfl
            intro x _
            by_cases hx : x.1.source = a <;> simp [hx]
      _ = _ := by
        rw [← Finset.mul_sum,Finset.sum_comm]
        apply congrArg (fun z : ℝ≥0∞ ↦ 42498432 * z)
        apply Finset.sum_congr rfl
        intro x _
        rw [Finset.sum_eq_single x.1.source]
        · rw [if_pos rfl]
        · intro a _ ha
          rw [if_neg ha.symm]
        · simp
  refine hTotal.trans_eq ?_
  apply congrArg (fun z : ℝ≥0∞ ↦ 42498432 * z)
  apply Finset.sum_congr rfl
  intro x _
  apply x.twoAxisCharge_lintegral_eq_completed hv hin s hs hM₀ count small B hweak
  filter_upwards [hNonnegClock] with t hn ht
  exact hActivity input code v count hanchor hv hin htile s hs hT hs₀ hband x t hn ht

end Lorentz.Transport
