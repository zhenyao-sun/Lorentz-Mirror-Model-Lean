module

public import Lorentz.Transport.ContactSourceFiber
public import Lorentz.Transport.ChosenMarkTail

@[expose] public section

namespace Lorentz.Transport

open Exposure Geometry Surgery MeasureTheory Filter Network.PhysicalEnergy ScaleParameterBudget Function
open scoped Classical

variable {q : ℝ} {hq : 0 < q ∧ q < 1} {n : ℕ → ℕ} {j : ℕ}

local notation "Cen" j => Center q hq n j

/-- An edit that preserves the active centers and their nominees
preserves the active vertices of the actual finite energy sample. -/
theorem chosenInsertionSample_active_eq_of_active (input : EnergyInput q hq n j) (s : ℝ)
    (a b : InsertionLawAtom input.tile input.sites) (t u : (Cen j) ⊕ (Cen j) → ℝ)
    (hactive : ∀ i, (chosenContactClockTest input s (b.chart u)).active (fun k ↦ u (.inl k)) (fun k ↦ u (.inr k)) i ↔
      (chosenContactClockTest input s (a.chart t)).active (fun k ↦ t (.inl k)) (fun k ↦ t (.inr k)) i)
    (hnom : ∀ i, (chosenContactClockTest input s (a.chart t)).active (fun k ↦ t (.inl k)) (fun k ↦ t (.inr k)) i →
      b.nomination i = a.nomination i) :
    (chosenInsertionAtomSample input s b u).active = (chosenInsertionAtomSample input s a t).active := by
  classical
  unfold chosenInsertionAtomSample
  rw [SquareSample.fromExposure_active_eq,SquareSample.fromExposure_active_eq]
  change (Finset.univ.filter fun i : (Cen j) ↦
      (chosenContactClockTest input s (b.chart u)).active (fun k ↦ u (.inl k)) (fun k ↦ u (.inr k)) i).biUnion
      (fun i ↦ (b.nomination i).elim ∅ (fun v ↦ {v})) =
    (Finset.univ.filter fun i : (Cen j) ↦
      (chosenContactClockTest input s (a.chart t)).active (fun k ↦ t (.inl k)) (fun k ↦ t (.inr k)) i).biUnion
      (fun i ↦ (a.nomination i).elim ∅ (fun v ↦ {v}))
  simp_rw [hactive]
  apply Finset.biUnion_congr rfl
  intro i hi
  rw [hnom i (Finset.mem_filter.mp hi).2]

/-- Every contact-ring potential center of a good local circuit has
the needed upper mark bound. The local activity halo uses at most one
more block length beyond the circuit's window. -/
theorem chosenGoodWindow_contactMark (input : EnergyInput q hq n j) (s : ℝ)
    (code : Dart ↪ ℕ) (center : Vertex) (r₀ v count : ℕ)
    (o : ExposureOutcome (Cen j) input.sites) (w : Vertex)
    (hs : startTime q hq n j ≤ s) (hs₀ : 0 ≤ s) (hM : 2 ≤ moderate q hq n j)
    (hw : dist center.toPoint w.toPoint ≤ 4 * blockSide q hq n j s)
    (hgood : o ∉ chosenContactException input code center
      (chosenTrialRegion input center (4 * blockSide q hq n j s)) r₀ v count s 8) :
    ∀ i, s < o.2.2 (.inl i) →
      dist (chosenContactCenter input i) w.toPoint ≤ alpha q hq n j * proximity q hq n j s + mesh q hq n j →
      o.2.2 (.inr i) ≤ Real.log (moderate q hq n j) / 40 := by
  intro i hi hwi
  apply le_of_not_gt
  intro hbad
  have hhalo := chosenResampling_activity_halo_le hs hs₀ hM
  have hmesh : 0 ≤ mesh q hq n j := by unfold mesh; positivity
  have hg := proximity_nonneg q hq n (by linarith only [hM]) s
  have hL : 0 ≤ blockSide q hq n j s := by unfold blockSide lambda scale mesh; positivity
  have hdist := dist_triangle center.toPoint w.toPoint (chosenContactCenter input i)
  rw [dist_comm w.toPoint] at hdist
  exact hgood (Or.inr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
    change dist center.toPoint (chosenContactCenter input i) ≤ 8 * blockSide q hq n j s
    linarith only [hhalo,hmesh,hg,hw,hwi,hdist,hL]⟩,hi,hbad⟩)

/-- Reading the active nomination on a given restored circuit uses a
finite mask and is measurable on the fixed nomination atom. -/
theorem measurable_shiftCenterFromCircuit_atom {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    (D : ClockTest ι) (hS : D.start ≤ D.time) (hmono : Monotone D.threshold)
    (hg : 0 ≤ D.threshold D.time) (hα : 0 ≤ D.alpha) (circuit : Finset Vertex) (fallback : ι) :
    Measurable (fun t : ι ⊕ ι → ℝ ↦ shiftCenterFromCircuit D.nomination circuit fallback (D.observe t).active) := by
  letI : MeasurableSpace (Finset ι) := ⊤
  exact (measurable_of_finite (shiftCenterFromCircuit D.nomination circuit fallback)).comp
    (insertionActiveMask_measurable D hS hmono hg hα)

/-- The old atom selects an active nomination on its circuit by its
finite active-center mask. An empty candidate set produces no edit. -/
noncomputable def circuitActiveNominee {ι : Type*} (nomination : ι → Option Vertex)
    (circuit : Finset Vertex) (active : Finset ι) : Option ι :=
  let found := active.filter fun i ↦ ∃ x ∈ circuit, nomination i = some x
  if h : found.Nonempty then some h.choose else none

theorem circuitActiveNominee_eq_some_of_unique {ι : Type*} (nomination : ι → Option Vertex)
    (circuit : Finset Vertex) (active : Finset ι) (i : ι)
    (h : ∃! j, j ∈ active ∧ ∃ x ∈ circuit, nomination j = some x)
    (hi : i ∈ active) (hx : ∃ x ∈ circuit, nomination i = some x) :
    circuitActiveNominee nomination circuit active = some i := by
  unfold circuitActiveNominee
  have hex : (active.filter fun j ↦ ∃ x ∈ circuit, nomination j = some x).Nonempty :=
    ⟨i,Finset.mem_filter.mpr ⟨hi,hx⟩⟩
  rw [dite_eq_left hex]
  exact congrArg some (h.unique (Finset.mem_filter.mp hex.choose_spec) ⟨hi,hx⟩)

theorem circuitActiveNominee_spec {ι : Type*} (nomination : ι → Option Vertex)
    (circuit : Finset Vertex) (active : Finset ι) (i : ι)
    (h : circuitActiveNominee nomination circuit active = some i) :
    i ∈ active ∧ ∃ x ∈ circuit, nomination i = some x := by
  unfold circuitActiveNominee at h
  by_cases he : (active.filter fun j ↦ ∃ x ∈ circuit, nomination j = some x).Nonempty
  · rw [dite_eq_left he] at h
    exact Option.some.inj h ▸ Finset.mem_filter.mp he.choose_spec
  · rw [dite_eq_right he] at h
    cases h

theorem measurable_circuitActiveNominee {ι : Type*} [Fintype ι] [MeasurableSpace (Option ι)]
    (D : ClockTest ι) (hS : D.start ≤ D.time) (hmono : Monotone D.threshold)
    (hg : 0 ≤ D.threshold D.time) (hα : 0 ≤ D.alpha) (circuit : Finset Vertex) :
    Measurable (fun t : ι ⊕ ι → ℝ ↦ circuitActiveNominee D.nomination circuit (D.observe t).active) := by
  letI : MeasurableSpace (Finset ι) := ⊤
  exact (measurable_of_finite (circuitActiveNominee D.nomination circuit)).comp
    (insertionActiveMask_measurable D hS hmono hg hα)

/-- The rotated extreme places the actual retained switch far enough
from the physical marked head in the shifted-clock case. -/
theorem RetainedContactChart.SlabContact.physicalSite_mark_bounds
    {ω : Config} {tag : Dart} {mark : Vertex} {r v : ℕ}
    {C : RetainedContactChart ω tag mark r v} {k : Fin 256} {ret : (C.returns k).returns}
    (U : C.SlabContact k ret) (hb : circuitInBin (circuitTrace ω tag) v) (hv : 530 ≤ v)
    (hm : ∃ e ∈ circuitTrace ω tag, e.head = mark) :
    (2 : ℝ)^v / 4 ≤ dist mark.toPoint U.physicalSite.toPoint ∧
    dist mark.toPoint U.physicalSite.toPoint ≤ 2 * (2 : ℝ)^v := by
  obtain ⟨d,hd,heq⟩ := hm
  have hV : Function.RightInverse (rotateVertex.symm^[C.turn.val]) (rotateVertex^[C.turn.val]) :=
    Function.RightInverse.iterate (Equiv.apply_symm_apply rotateVertex) _
  have ha : U.returnDart ∈ U.slabStub.val.trace C.field := by rw [U.old_split]; simp
  have hfar := chosenRotatedContact_far_from_mark hv k C.near ((rotateVertex^[C.turn.val]) mark)
    C.mark_far U.returnDart ((C.slabReturns k).tube U.slabStub U.returnDart ha)
  have hFar : (2 : ℝ)^v / 4 ≤ dist mark.toPoint U.physicalSite.toPoint := by
    rw [← rotateVertex_dist_iterate C.turn.val]
    exact (show (rotateVertex^[C.turn.val]) U.physicalSite = U.returnDart.head from hV _).symm ▸ hfar
  obtain ⟨hf,_⟩ := U.physicalCircuit_eq_circuitTrace
  obtain ⟨_,_,_,hbHead,haHead⟩ := U.physicalSections
  have hx := point_mem_trimmedWhole hd (t := 1) (by norm_num)
  have hy := point_mem_trimmedWhole hf (t := 1) (by norm_num)
  have hX : mark.toPoint ∈ TraceSegment.trimmedPoints (circuitTrace ω tag) 0 1 := by
    simpa [Dart.point,heq] using hx
  have hY : U.physicalSite.toPoint ∈ TraceSegment.trimmedPoints (circuitTrace ω tag) 0 1 := by
    simpa [Dart.point,hbHead,haHead] using hy
  refine ⟨hFar,?_⟩
  rw [← pow_succ']
  exact (supdist_le_euclidean _ _).trans (hb.2 _ hX _ hY).le

set_option maxHeartbeats 680000 in
/-- The shifted atom of an actual retained small circuit keeps the
physical active mask. Every possible competing recovered nominee on
that circuit has its own unchanged good separation mark. -/
theorem chosenSmallRetainedClockEdit_eventually
    (h : Tendsto (fun j ↦ packing q hq n j / heightBudget (n j)) atTop atTop) :
    ∀ᶠ j in atTop, ∀ (input : EnergyInput q hq n j) (s : ℝ) (a : InsertionLawAtom input.tile input.sites)
      (t : (Cen j) ⊕ (Cen j) → ℝ) (code : Dart ↪ ℕ) (center : Vertex) (count v : ℕ) (tag : Dart) (x : Vertex),
      let ω := fill input.sites input.exterior a.field
      let D := chosenContactClockTest input s (a.chart t)
      let circuit := circuitTrace ω tag
      ∀ (C : RetainedContactChart ω tag x (energyRadius n j) v) (k : Fin 256)
        (ret : (C.returns k).returns) (U : C.SlabContact k ret) (w : input.sites) (i : (Cen j)) (dir : Bool),
        w.val = U.physicalSite → 530 ≤ v → startTime q hq n j ≤ s → 0 ≤ s →
        circuitInBin circuit v → 2 * (2 : ℝ)^v ≤ proximity q hq n j s * (moderate q hq n j)^(-(1/40 : ℝ)) / 10 →
        (∀ e ∈ circuit, e.head ∈ square input.anchor (energyRadius n j) ∧
          dist center.toPoint e.head.toPoint ≤ 4 * blockSide q hq n j s) →
        (∃ e ∈ circuit, e.head = x) → D.nomination i = some x →
        D.active (fun l ↦ t (.inl l)) (fun l ↦ t (.inr l)) i →
        (∀ l y, a.nomination l = some y → dist (chosenContactCenter input l) y.toPoint ≤ mesh q hq n j) →
        (∀ l, 0 ≤ t (.inr l)) →
        a.chart t ∉ chosenContactException input code center (chosenTrialRegion input center (4 * blockSide q hq n j s))
          (energyRadius n j) v count s 8 →
        let edit : InsertionAtomAction (Cen j) := .shift i
        let p := RetainedContactChart.SlabContact.physicalPairing (C := C) (if dir then U.pairing₂ else U.pairing₁)
        let out := edit.output a w p
        let u := edit.clocks t
        let T := chosenContactClockTest input s (out.chart u)
        let O := T.observe u
        (chosenInsertionAtomSample input s out u).active = (chosenInsertionAtomSample input s a t).active ∧
        i ∈ O.active ∧
        (∀ l ∈ O.active, l ≠ i → (∃ e ∈ circuit, T.nomination l = some e.head) →
          2 * mesh q hq n j + 2 * (2 : ℝ)^v ≤ T.threshold T.time * Real.exp (-O.mark l)) := by
  have hM := moderate_tendsto q hq n (packing_tendsto q hq n h)
  filter_upwards [chosenSmallInsertion_activity_eventually h,chosenContact_smallBudget_eventually q hq n h,
    hM.eventually_ge_atTop (2 : ℝ)] with j hEdit hBudget hM
  intro input s a t code center count v tag x ω D circuit C k ret U w i dir hw hv hS hs hbin
    hsmall hin hX hNom hActive hNear hNonneg hGood edit p out u T O
  have hM₀ : 0 < moderate q hq n j := by linarith only [hM]
  have hMesh : 0 ≤ mesh q hq n j := by unfold mesh; positivity
  have hL := (chosenResampling_activity_halo_le hS hs hM)
  have hg := proximity_nonneg q hq n hM₀ s
  have hα := alpha_nonneg q hq n j
  have hW : dist center.toPoint w.val.toPoint ≤ 4 * blockSide q hq n j s := by
    obtain ⟨hD,_⟩ := U.physicalCircuit_eq_circuitTrace
    rw [hw,← U.physicalSections.2.2.2.2,← U.physicalSections.2.2.2.1]
    exact (hin _ hD).2
  have hmark := chosenGoodWindow_contactMark input s code center (energyRadius n j) v count (a.chart t)
    w.val hS hs hM hW hGood
  have hdiam : diameterAtMost (2 * (2 : ℝ)^v) circuit := by
    intro e he f hf z hz t₀ ht₀
    have hD := (hbin.2 _ (point_mem_trimmedWhole he hz) _ (point_mem_trimmedWhole hf ht₀)).le
    simpa only [pow_succ'] using hD
  obtain ⟨b,hb,hXEq⟩ := hX
  have hReturn : ReturnWithin ω x D.inside (diameterAtMost (2 * (2 : ℝ)^v)) := by
    rw [← hXEq]
    exact containedCircuit_returnWithin ω tag b C.periodic_original hb (fun e he ↦ (hin e he).1) hdiam
  have hFar := U.physicalSite_mark_bounds hbin hv ⟨b,hb,hXEq⟩
  have hClock1 (l : (Cen j)) : u (.inl l) = t (.inl l) := by
    change insertionClockShift i t (.inl l) = _
    simp [insertionClockShift]
  have hClock2 : (fun l ↦ u (.inr l)) = Function.update (fun l ↦ t (.inr l)) i (t (.inr i) + Real.log 32) := by
    funext l
    by_cases hl : l = i
    · subst l
      change insertionClockShift i t (.inr i) = _
      simp [insertionClockShift]
    · change insertionClockShift i t (.inr l) = _
      simp [insertionClockShift,hl,Function.update_of_ne]
  have hT : T = {D with field := switch D.field w.val p} := by
    unfold T D out edit chosenContactClockTest
    simp only [InsertionLawAtom.chart,InsertionAtomAction.output_field,InsertionAtomAction.shift_output_nomination]
  have hPreserve (l : (Cen j)) : T.active (fun j ↦ u (.inl j)) (fun j ↦ u (.inr j)) l ↔
      D.active (fun j ↦ t (.inl j)) (fun j ↦ t (.inr j)) l := by
    rw [hT,hClock2,show (fun j ↦ u (.inl j)) = (fun j ↦ t (.inl j)) from funext hClock1]
    exact hEdit input s (a.chart t) i x w.val p ((2 : ℝ)^v) hS (by positivity) hsmall hNom hActive hReturn
      hNear hNonneg hmark (hw.symm ▸ hFar.1) (hw.symm ▸ hFar.2) l
  refine ⟨chosenInsertionSample_active_eq_of_active input s a out t u hPreserve (fun _ _ ↦ rfl),?_,?_⟩
  · exact (O.active_iff i).mpr ((hPreserve i).mpr hActive)
  · intro l hl hli hNomL
    obtain ⟨e,he,hNL⟩ := hNomL
    have hOld := (hPreserve l).mp ((O.active_iff l).mp hl)
    have hlive : s < t (.inl l) := hOld.1.1
    have hNext := (hin e he).2
    have hDist := dist_triangle center.toPoint e.head.toPoint (chosenContactCenter input l)
    rw [dist_comm e.head.toPoint] at hDist
    have hNearL := hNear l e.head hNL
    have hBad : t (.inr l) ≤ Real.log (moderate q hq n j) / 40 := by
      apply le_of_not_gt
      intro hbad
      have hEntry : l ∈ chosenCentersInBox q hq n j input.anchor center (8 * blockSide q hq n j s) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
        change dist center.toPoint (chosenContactCenter input l) ≤ 8 * blockSide q hq n j s
        linarith only [hDist,hNearL,hNext,hL,hg,hMesh,mul_nonneg hα hg]
      exact hGood (Or.inr ⟨l,hEntry,hlive,hbad⟩)
    have hRpow : (moderate q hq n j)^(-(1/40 : ℝ)) ≤ Real.exp (-(t (.inr l))) := by
      rw [Real.rpow_def_of_pos hM₀]
      exact Real.exp_le_exp.mpr (by linarith only [hBad])
    have hShifted : O.mark l = t (.inr l) := by
      change insertionClockShift i t (.inr l) = _
      simp [insertionClockShift,hli]
    rw [hShifted]
    change _ ≤ proximity q hq n j s * Real.exp (-(t (.inr l)))
    linarith only [hBudget s ((2 : ℝ)^v) hsmall,mul_le_mul_of_nonneg_left hRpow hg,
      mul_nonneg hg (Real.rpow_nonneg hM₀.le (-(1/40 : ℝ)))]

/-- A rounded chart reads the same lifetime and auxiliary clocks.
Only the physical field, cut and nomination locations are turned. -/
def turnContactClockTest {ι : Type*} (turn : ℕ) (D : ClockTest ι) : ClockTest ι :=
  {D with nomination := fun i ↦ (D.nomination i).map (rotateVertex^[turn])
          field := (rotateConfig^[turn]) D.field
          inside := (rotateVertex.symm^[turn]) ⁻¹' D.inside}

theorem turnContactClockTest_eq_iterate {ι : Type*} (turn : ℕ) (D : ClockTest ι) :
    turnContactClockTest turn D = (rotateContactClockTest^[turn]) D := by
  induction turn with
  | zero => cases D; simp [turnContactClockTest]
  | succ k ih =>
    rw [iterate_succ_apply',← ih]
    simp [rotateContactClockTest,turnContactClockTest,iterate_succ_apply',Option.map_map,
      Function.comp_def,Set.preimage_preimage]
    funext i
    congr 1
    funext x
    rw [← iterate_succ_apply (⇑rotateVertex) k x,iterate_succ_apply']

theorem turnContactClockTest_active_iff {ι : Type*} (turn : ℕ) (D : ClockTest ι)
    (life mark : ι → ℝ) (i : ι) :
    (turnContactClockTest turn D).active life mark i ↔ D.active life mark i := by
  rw [turnContactClockTest_eq_iterate]
  induction turn with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply',rotateContactClockTest_active]
    exact ih

/-- Changing the field and clearing the specified nomination entries
commutes with turning a physical chart. -/
theorem turnContactClockTest_switch_clear {ι : Type*} (turn : ℕ) (D : ClockTest ι) (x : Vertex)
    (p : Pairing) (clear : Finset ι) :
    turnContactClockTest turn ({D with
      field := switch D.field x p
      nomination := fun j ↦ if j ∈ clear then none else D.nomination j} : ClockTest ι) =
      {turnContactClockTest turn D with
        field := switch (turnContactClockTest turn D).field ((rotateVertex^[turn]) x) ((Pairing.swapTurns^[turn]) p)
        nomination := fun j ↦ if j ∈ clear then none else (turnContactClockTest turn D).nomination j} := by
  classical
  have hnom (i : ι) : (if i ∈ clear then none else D.nomination i).map (rotateVertex^[turn]) =
      (if i ∈ clear then none else (D.nomination i).map (rotateVertex^[turn])) := by
    split <;> rfl
  simp only [turnContactClockTest,rotateConfig_switch_iterate,hnom]

/-- The exact rejected nominees capable of reading the contact are
the same indices in the physical field and in its rounded chart. -/
theorem rejectedContactNominees_turn {ι : Type*} [Fintype ι] (turn : ℕ) (D : ClockTest ι)
    (life mark : ι → ℝ) (x : Vertex) :
    rejectedContactNominees (turnContactClockTest turn D) life mark ((rotateVertex^[turn]) x) =
      rejectedContactNominees D life mark x := by
  classical
  ext i
  simp only [rejectedContactNominees,Finset.mem_filter,Finset.mem_univ,true_and,
    turnContactClockTest_active_iff]
  change (Eligible life D.distance D.threshold mark D.start D.time i ∧ ¬ D.active life mark i ∧
    (∃ y, (D.nomination i).map (rotateVertex^[turn]) = some y ∧ _)) ↔ _
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨y,hy,hd⟩
    obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp hy
    exact ⟨z,hz,by simpa only [rotateVertex_dist_iterate,turnContactClockTest] using hd⟩
  · rintro ⟨z,hz,hd⟩
    exact ⟨_,by rw [hz,Option.map_some],by simpa only [rotateVertex_dist_iterate,turnContactClockTest] using hd⟩

theorem insertionClearCenter_turn {ι : Type*} [Fintype ι] (turn : ℕ)
    (s : ℝ) (life : ι → ℝ) (center : ι → Vertex) (w : Vertex) (radius : ℝ) :
    insertionClearCenter s life (fun i ↦ ((rotateVertex^[turn]) (center i)).toPoint)
      ((rotateVertex^[turn]) w).toPoint radius =
    insertionClearCenter s life (fun i ↦ (center i).toPoint) w.toPoint radius := by
  have he : insertionNearbyPotential s life (fun i ↦ ((rotateVertex^[turn]) (center i)).toPoint)
      ((rotateVertex^[turn]) w).toPoint radius =
    insertionNearbyPotential s life (fun i ↦ (center i).toPoint) w.toPoint radius := by
    ext i
    simp only [insertionNearbyPotential,Finset.mem_filter,rotateVertex_dist_iterate]
  unfold insertionClearCenter
  rw [he]

set_option maxHeartbeats 800000 in
/-- The actual large-circuit edit is decided in the rounded return
chart and applied to the original physical field. Both orientations
clear the same rejected index, when present, and preserve activity. -/
theorem RetainedContactChart.SlabContact.largeClockMask {ι : Type*} [Fintype ι]
    (D : ClockTest ι) (life mark : ι → ℝ) (center : ι → Vertex)
    (hDist : D.distance = fun i l ↦ dist (center i).toPoint (center l).toPoint)
    {tag : Dart} {x : Vertex} {r v : ℕ} {C : RetainedContactChart D.field tag x r v}
    {k : Fin 256} {ret : (C.returns k).returns} (U : C.SlabContact k ret)
    (tile : ι → NominationTile) (t : ι ⊕ ι → ℝ) (S : ℝ) (active : Finset Vertex)
    (hret : ret ∈ C.retainedReturns k (fun i ↦ (rotateContactTile^[C.turn.val]) (tile i)) S t
      (active.image (rotateVertex^[C.turn.val])))
    (hactive : ∀ i y, D.active life mark i → D.nomination i = some y → y ∈ active)
    (hb : circuitInBin (circuitTrace D.field tag) v) (hv : 530 ≤ v) (hs : D.start ≤ D.time)
    {tileRadius radius : ℝ}
    (hnear : ∀ i y, D.nomination i = some y → dist (center i).toPoint y.toPoint ≤ tileRadius)
    (hradius : ∀ i, Eligible life D.distance D.threshold mark D.start D.time i →
      D.alpha * (D.threshold D.time * Real.exp (-mark i)) + tileRadius ≤ radius)
    (hseparate : ∀ i, Eligible life D.distance D.threshold mark D.start D.time i →
      dist (center i).toPoint U.physicalSite.toPoint ≤ radius →
      2 * radius ≤ D.threshold D.time * Real.exp (-mark i))
    (hwidth : ∀ i, D.active life mark i →
      2 * (D.alpha * (D.threshold D.time * Real.exp (-mark i))) < (transportRouteUnit v k : ℝ)) :
    let E := rejectedContactNominees D life mark U.physicalSite
    E.card ≤ 1 ∧
    (∀ i ∈ E, insertionClearCenter D.time life (fun l ↦ (center l).toPoint) U.physicalSite.toPoint radius = some i) ∧
    ∀ dir : Bool, ∀ i,
      let p := RetainedContactChart.SlabContact.physicalPairing (C := C) (if dir then U.pairing₂ else U.pairing₁)
      ({D with
        field := switch D.field U.physicalSite p
        nomination := fun l ↦ if l ∈ E then none else D.nomination l} : ClockTest ι).active life mark i ↔
        D.active life mark i := by
  classical
  intro E
  let V := rotateVertex^[C.turn.val]
  let T := turnContactClockTest C.turn.val D
  let Z (i : ι) := (V (center i)).toPoint
  have hw : V U.physicalSite = U.returnDart.head :=
    Function.RightInverse.iterate (Equiv.apply_symm_apply rotateVertex) C.turn.val _
  have hTest : T.field = C.field := rfl
  have hDist' : T.distance = fun i l ↦ dist (Z i) (Z l) := by
    funext i l
    change D.distance i l = dist (V (center i)).toPoint (V (center l)).toPoint
    rw [rotateVertex_dist_iterate,hDist]
  have hNear (i : ι) (y : Vertex) (hy : T.nomination i = some y) :
      dist (Z i) y.toPoint ≤ tileRadius := by
    obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp hy
    change dist (V (center i)).toPoint (V z).toPoint ≤ tileRadius
    rw [rotateVertex_dist_iterate]
    exact hnear i z hz
  have hCommon := retainedReturn_no_common_active C k _ S t _ ret hret
  have hAvoid (i : ι) (y : Vertex) (hi : T.active life mark i) (hy : T.nomination i = some y) :
      y ∉ ((circuitTrace C.field C.start).map Dart.head).toFinset ∩
        ((U.slabStub.val.trace C.field).map Dart.head).toFinset := by
    intro hbad
    obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp hy
    rw [Finset.mem_inter,U.old_trace] at hbad
    exact hCommon ⟨_,Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ (hactive i z
      ((turnContactClockTest_active_iff C.turn.val D life mark i).mp hi) hz),hbad.1⟩,hbad.2⟩
  have hRadius (i : ι) (hi : Eligible life T.distance T.threshold mark T.start T.time i) :
      T.alpha * (T.threshold T.time * Real.exp (-mark i)) + tileRadius ≤ radius := hradius i hi
  have hSep (i : ι) (hi : Eligible life T.distance T.threshold mark T.start T.time i)
      (hd : dist (Z i) U.returnDart.head.toPoint ≤ radius) :
      2 * radius ≤ T.threshold T.time * Real.exp (-mark i) := by
    change dist (V (center i)).toPoint U.returnDart.head.toPoint ≤ radius at hd
    rw [← hw,rotateVertex_dist_iterate] at hd
    exact hseparate i hi hd
  have hWidth (i : ι) (hi : T.active life mark i) :
      2 * (T.alpha * (T.threshold T.time * Real.exp (-mark i))) < (transportRouteUnit v k : ℝ) :=
    hwidth i ((turnContactClockTest_active_iff C.turn.val D life mark i).mp hi)
  have hMin : C.near.2 ≤ U.circuitDart.head.2 := (C.lower _ (U.actual_circuit _ (by simp))).2
  have hDepth : (transportSlabDepth v k (C.row k)).level =
      (lowerSupportRow C.near.2 (transportRouteUnit v k) : ℝ) + 12 * (transportRouteUnit v k : ℝ) + 1/2 := by
    rw [transportSlabDepth_eq,C.lowerSupportRow_eq_row,Int.cast_mul,Int.cast_natCast]
  have hLarge (p : Pairing) (hp : p ≠ C.field U.returnDart.head) :=
    largeRegisteredInsertion_active_of_local_peers T life mark Z hDist' (by unfold transportRouteUnit; positivity)
      (C.slabReturns k) U.slabStub C.start U.returnDart U.circuitDart U.pre U.post U.middle p
      (transportSlabDepth v k (C.row k)) hs hNear hRadius hSep hWidth hp C.periodic
      (fun e he ↦ (C.confined_depthSlab hb hv k e he).1) U.actual_circuit hAvoid U.old_split
      U.circuit_follows U.circuit_bonds U.same_head hMin U.disjoint_bonds rfl hDepth U.deep_hit
  have hE : rejectedContactNominees T life mark U.returnDart.head = E := by
    rw [← hw]
    exact rejectedContactNominees_turn _ _ _ _ _
  have hClear := insertionClearCenter_turn C.turn.val D.time life center U.physicalSite radius
  change insertionClearCenter T.time life Z (V U.physicalSite).toPoint radius = _ at hClear
  rw [hw] at hClear
  have hOne := hLarge U.pairing₁ U.different₁
  dsimp only at hOne
  rw [hE] at hOne
  refine ⟨hOne.1,fun i hi ↦ hClear.symm.trans (hOne.2.1 i hi),?_⟩
  intro dir i p
  let p' := if dir then U.pairing₂ else U.pairing₁
  have hp' : p' ≠ C.field U.returnDart.head := by cases dir; exact U.different₁; exact U.different₂
  have hP : (Pairing.swapTurns^[C.turn.val]) p = p' :=
    Function.RightInverse.iterate (Equiv.apply_symm_apply Pairing.swapTurns) C.turn.val _
  have ho := turnContactClockTest_switch_clear C.turn.val D U.physicalSite p E
  rw [show (rotateVertex^[C.turn.val]) U.physicalSite = U.returnDart.head from hw,hP] at ho
  have hturn := turnContactClockTest_active_iff C.turn.val
    ({D with
      field := switch D.field U.physicalSite p
      nomination := fun l ↦ if l ∈ E then none else D.nomination l} : ClockTest ι) life mark i
  rw [ho] at hturn
  have hNow := hLarge p' hp'
  dsimp only at hNow
  rw [hE] at hNow
  exact hturn.symm.trans ((hNow.2.2 i).trans (turnContactClockTest_active_iff C.turn.val D life mark i))

/-- The real active mask contains the nominees of the centers passing
the exact physical clock test. -/
theorem chosenInsertionSample_activeNominee_mem (input : EnergyInput q hq n j) (s : ℝ)
    (a : InsertionLawAtom input.tile input.sites) (t : (Cen j) ⊕ (Cen j) → ℝ) (i : Cen j) (y : Vertex)
    (ha : (chosenContactClockTest input s (a.chart t)).active (fun l ↦ t (.inl l)) (fun l ↦ t (.inr l)) i)
    (hn : a.nomination i = some y) : y ∈ (chosenInsertionAtomSample input s a t).active := by
  unfold chosenInsertionAtomSample
  rw [SquareSample.fromExposure_active_eq]
  apply Finset.mem_biUnion.mpr
  refine ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩,?_⟩
  change y ∈ ((a.nomination i).elim (∅ : Finset Vertex) fun v ↦ {v})
  rw [hn]
  exact Finset.mem_singleton_self _

theorem chosenInsertionSample_exists_activeNominee (input : EnergyInput q hq n j) (s : ℝ)
    (a : InsertionLawAtom input.tile input.sites) (t : (Cen j) ⊕ (Cen j) → ℝ) (y : Vertex)
    (hy : y ∈ (chosenInsertionAtomSample input s a t).active) :
    ∃ i, (chosenContactClockTest input s (a.chart t)).active (fun l ↦ t (.inl l)) (fun l ↦ t (.inr l)) i ∧
      a.nomination i = some y := by
  unfold chosenInsertionAtomSample at hy
  rw [SquareSample.fromExposure_active_eq] at hy
  obtain ⟨i,hi,hn⟩ := Finset.mem_biUnion.mp hy
  refine ⟨i,(Finset.mem_filter.mp hi).2,?_⟩
  change y ∈ ((a.nomination i).elim (∅ : Finset Vertex) fun v ↦ {v}) at hn
  cases he : a.nomination i with
  | none => simp only [he,Option.elim_none,Finset.notMem_empty] at hn
  | some z => simpa only [he,Option.elim_some,Finset.mem_singleton,Option.some.injEq,eq_comm] using hn

set_option maxHeartbeats 650000 in
/-- Each good small contributing circuit selects a unique actual
active nomination. That center is the translated clock coordinate
and its nominated vertex selects the distant support chart. -/
theorem chosenSmallCircuit_uniqueActiveNominee_eventually
    (h : Tendsto (fun j ↦ packing q hq n j / heightBudget (n j)) atTop atTop) :
    ∀ᶠ j in atTop, ∀ (input : EnergyInput q hq n j) (s : ℝ) (a : InsertionLawAtom input.tile input.sites)
      (t : (Cen j) ⊕ (Cen j) → ℝ) (code : Dart ↪ ℕ) (center : Vertex) (count v : ℕ) (tag : Dart),
      let circuit := circuitTrace (fill input.sites input.exterior a.field) tag
      let D := chosenContactClockTest input s (a.chart t)
      let active := (chosenInsertionAtomSample input s a t).active
      startTime q hq n j ≤ s → 0 ≤ s →
      circuitInBin circuit v →
      0 < (circuitActiveHeads active circuit).length →
      2 * (2 : ℝ)^v ≤ proximity q hq n j s * (moderate q hq n j)^(-(1/40 : ℝ)) / 10 →
      (∀ e ∈ circuit, dist center.toPoint e.head.toPoint ≤ 4 * blockSide q hq n j s) →
      (∀ l y, a.nomination l = some y → dist (chosenContactCenter input l) y.toPoint ≤ mesh q hq n j) →
      a.chart t ∉ chosenContactException input code center (chosenTrialRegion input center (4 * blockSide q hq n j s))
        (energyRadius n j) v count s 8 →
      ∃! i, D.active (fun l ↦ t (.inl l)) (fun l ↦ t (.inr l)) i ∧
        ∃ e ∈ circuit, a.nomination i = some e.head := by
  have hM := moderate_tendsto q hq n (packing_tendsto q hq n h)
  filter_upwards [chosenContact_smallBudget_eventually q hq n h,hM.eventually_ge_atTop (2 : ℝ)]
    with j hBudget hM
  intro input s a t code center count v tag circuit D active hS hs hb hLen hSmall hWin hNear hGood
  have hMate : ∀ e ∈ circuit, ∀ f ∈ circuit, dist e.head.toPoint f.head.toPoint ≤ 2 * (2 : ℝ)^v := by
    intro e he f hf
    have he' : e.head.toPoint ∈ TraceSegment.trimmedPoints circuit 0 1 := by
      simpa [Dart.point] using point_mem_trimmedWhole he (t := 1) (by norm_num)
    have hf' : f.head.toPoint ∈ TraceSegment.trimmedPoints circuit 0 1 := by
      simpa [Dart.point] using point_mem_trimmedWhole hf (t := 1) (by norm_num)
    simpa only [pow_succ'] using (supdist_le_euclidean _ _).trans (hb.2 _ he' _ hf').le
  obtain ⟨y,hy⟩ := List.length_pos_iff_exists_mem.mp hLen
  obtain ⟨hA,e,he,hey⟩ := mem_circuitActiveHeads.mp hy
  obtain ⟨i,hi,hni⟩ := chosenInsertionSample_exists_activeNominee input s a t y hA
  have hiN : a.nomination i = some e.head := hey.symm ▸ hni
  refine ⟨i,⟨hi,e,he,hiN⟩,?_⟩
  rintro l ⟨hl,f,hf,hlN⟩
  by_contra hne
  have hI := hi.1
  have hILive := hI.1
  have hD := chosenCenterDistance_eq_dist (q := q) (hq := hq) (n := n) (j := j) input.anchor
  have hSpacing := hI.2 s ⟨hS,le_rfl⟩ l hne hl.1.1
  change proximity q hq n j s * Real.exp (-t (.inr i)) < D.distance i l at hSpacing
  change D.distance = fun i l ↦ dist (chosenContactCenter input i) (chosenContactCenter input l) at hD
  rw [hD] at hSpacing
  have hM₀ : 0 < moderate q hq n j := by linarith only [hM]
  have hg := proximity_nonneg q hq n hM₀ s
  have hα := alpha_nonneg q hq n j
  have hMesh : 0 ≤ mesh q hq n j := by unfold mesh; positivity
  have hHalo := chosenResampling_activity_halo_le hS hs hM
  have hMark := chosenGoodWindow_contactMark input s code center (energyRadius n j) v count (a.chart t)
    e.head hS hs hM (hWin e he) hGood i hILive
    ((hNear i e.head hiN).trans (le_add_of_nonneg_left (mul_nonneg hα hg)))
  change t (.inr i) ≤ Real.log (moderate q hq n j) / 40 at hMark
  have hExp : (moderate q hq n j)^(-(1/40 : ℝ)) ≤ Real.exp (-(t (.inr i))) := by
    rw [Real.rpow_def_of_pos hM₀]
    exact Real.exp_le_exp.mpr (by linarith only [hMark])
  have hTri := dist_triangle4 (chosenContactCenter input i) e.head.toPoint f.head.toPoint (chosenContactCenter input l)
  rw [dist_comm f.head.toPoint] at hTri
  linarith only [hSpacing,hTri,hNear i e.head hiN,hNear l f.head hlN,hMate e he f hf,
    hBudget s ((2 : ℝ)^v) hSmall,mul_le_mul_of_nonneg_left hExp hg,
    mul_nonneg hg (Real.rpow_nonneg hM₀.le (-(1/40 : ℝ)))]

/-- The actual large-output edit clears the one affected rejected
nominee, if present. The physical switch and its nomination edit use
unchanged clocks. -/
noncomputable def largeContactAtomAction {ι : Type*} [Fintype ι] (E : Finset ι) : InsertionAtomAction ι :=
  if h : E.Nonempty then .clear h.choose else .unchanged

theorem largeContactAtomAction_clocks {ι : Type*} [Fintype ι] (E : Finset ι) (t : ι ⊕ ι → ℝ) :
    (largeContactAtomAction E).clocks t = t := by
  unfold largeContactAtomAction
  split <;> rfl

theorem largeContactAtomAction_output_nomination {ι : Type*} [Fintype ι]
    {tile : ι → NominationTile} {sites : Finset Vertex}
    (E : Finset ι) (hE : E.card ≤ 1) (a : InsertionLawAtom tile sites) (w : sites) (p : Pairing) :
    ((largeContactAtomAction E).output a w p).nomination =
      (fun i ↦ if i ∈ E then none else a.nomination i) := by
  unfold largeContactAtomAction
  by_cases hn : E.Nonempty
  · rw [dif_pos hn,InsertionAtomAction.clear_output_nomination]
    have he : E = {hn.choose} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hn.choose_spec,fun i hi ↦ (Finset.card_le_one.mp hE) i hi _ hn.choose_spec⟩
    funext i
    have hMem : i ∈ E ↔ i = hn.choose := by
      constructor
      · intro hi
        exact (Finset.card_le_one.mp hE) i hi _ hn.choose_spec
      · rintro rfl
        exact hn.choose_spec
    by_cases hi : i = hn.choose
    · subst i
      rw [Function.update_self,if_pos hn.choose_spec]
    · rw [Function.update_of_ne hi,if_neg (fun h ↦ hi (hMem.mp h))]
  · rw [dif_neg hn,InsertionAtomAction.unchanged_output_nomination,Finset.not_nonempty_iff_eq_empty.mp hn]
    simp

/-- The cleared coordinate is a measurable function of the source
clock vector on a fixed physical and nomination atom. -/
theorem measurable_largeContactAtomAction {ι : Type*} [Fintype ι] [MeasurableSpace (InsertionAtomAction ι)]
    (D : ClockTest ι) (hS : D.start ≤ D.time) (hmono : Monotone D.threshold)
    (hg : 0 ≤ D.threshold D.time) (ha : 0 ≤ D.alpha) (w : Vertex) :
    Measurable (fun t : ι ⊕ ι → ℝ ↦ largeContactAtomAction
      (rejectedContactNominees D (fun i ↦ t (.inl i)) (fun i ↦ t (.inr i)) w)) := by
  letI : MeasurableSpace (Finset ι) := ⊤
  letI : MeasurableSingletonClass (Finset ι) := ⟨fun _ ↦ trivial⟩
  let mask (t : ι ⊕ ι → ℝ) := rejectedContactNominees D (fun i ↦ t (.inl i)) (fun i ↦ t (.inr i)) w
  have hMask : Measurable mask := by
    intro A _
    have hUnion : mask ⁻¹' A = ⋃ J : A, {t | mask t = J.val} := by ext t; simp
    rw [hUnion]
    apply MeasurableSet.iUnion
    intro J
    have hEq : {t | mask t = J.val} = ⋂ i : ι, {t | i ∈ mask t ↔ i ∈ J.val} := by
      ext t
      simp only [Set.mem_ofPred_eq,Set.mem_iInter,Finset.ext_iff]
    rw [hEq]
    apply MeasurableSet.iInter
    intro i
    have hAct : MeasurableSet {t : ι ⊕ ι → ℝ |
        D.active (fun l ↦ t (.inl l)) (fun l ↦ t (.inr l)) i} := by
      have hm₁ : Measurable (fun t : ι ⊕ ι → ℝ ↦ fun l : ι ↦ t (.inl l)) :=
        Measurable.of_eval fun l ↦ measurable_pi_apply (Sum.inl l)
      have hm₂ : Measurable (fun t : ι ⊕ ι → ℝ ↦ fun l : ι ↦ t (.inr l)) :=
        Measurable.of_eval fun l ↦ measurable_pi_apply (Sum.inr l)
      exact (D.measurableSet_active hS hmono hg ha i).preimage (hm₁.prodMk hm₂)
    have hRead : MeasurableSet {t : ι ⊕ ι → ℝ | ∃ x, D.nomination i = some x ∧
      dist x.toPoint w.toPoint ≤ D.alpha * (D.threshold D.time * Real.exp (-(t (.inr i))))} := by
      cases hn : D.nomination i with
      | none => simp [hn]
      | some x =>
        simp only [hn,Option.some.injEq,exists_eq_left']
        have hAux : Measurable (fun t : ι ⊕ ι → ℝ ↦ -t (.inr i)) :=
          (measurable_pi_apply (Sum.inr i : ι ⊕ ι)).neg
        exact measurableSet_le measurable_const (measurable_const.mul
          (measurable_const.mul (Real.measurable_exp.comp hAux)))
    have hMem : MeasurableSet {t | i ∈ mask t} := by
      simp only [mask,rejectedContactNominees,Finset.mem_filter,Finset.mem_univ,true_and]
      exact (measurableSet_entrance_eligible D hS hmono i).inter (hAct.compl.inter hRead)
    by_cases hi : i ∈ J.val
    · simpa [hi] using hMem
    · have hComp : MeasurableSet {t | i ∉ mask t} := hMem.compl
      simpa only [hi,iff_false] using hComp
  exact (measurable_of_finite largeContactAtomAction).comp hMask

end Lorentz.Transport
