module

public import Lorentz.Transport.ContactClockEdits

@[expose] public section

namespace Lorentz.Transport

open Exposure Geometry Surgery MeasureTheory Filter Network.PhysicalEnergy ScaleParameterBudget Function
open scoped Classical

variable {q : ℝ} {hq : 0 < q ∧ q < 1} {n : ℕ → ℕ} {j : ℕ}

local notation "Cen" j => Center q hq n j

private noncomputable def clockTestAfterClear {ι : Type*} (D : ClockTest ι) (w : Vertex) (p : Pairing)
    (E : Finset ι) : ClockTest ι :=
  {D with
    field := switch D.field w p
    nomination := fun i ↦ if i ∈ E then none else D.nomination i}

private theorem largeOutputAtom_active (input : EnergyInput q hq n j) (s : ℝ)
    (a : InsertionLawAtom input.tile input.sites) (t : (Cen j) ⊕ (Cen j) → ℝ)
    (E : Finset (Cen j)) (hE : E.card ≤ 1) (w : input.sites) (p : Pairing)
    (hMask : let D := chosenContactClockTest input s (a.chart t)
      ∀ i, (clockTestAfterClear D w.val p E).active (fun i ↦ t (.inl i)) (fun i ↦ t (.inr i)) i ↔
        D.active (fun i ↦ t (.inl i)) (fun i ↦ t (.inr i)) i)
    (hOnlyRejected : ∀ i ∈ E, ¬ (chosenContactClockTest input s (a.chart t)).active
      (fun i ↦ t (.inl i)) (fun i ↦ t (.inr i)) i) :
    let edit := largeContactAtomAction E
    let b := edit.output a w p
    (chosenInsertionAtomSample input s b (edit.clocks t)).active = (chosenInsertionAtomSample input s a t).active := by
  classical
  intro edit b
  let D := chosenContactClockTest input s (a.chart t)
  have hNom : b.nomination = (clockTestAfterClear D w.val p E).nomination := by
    funext i
    have he := congrFun (largeContactAtomAction_output_nomination E hE a w p) i
    by_cases hi : i ∈ E
    · simpa only [clockTestAfterClear,hi,ite_true] using he
    · rw [show (clockTestAfterClear D w.val p E).nomination i = a.nomination i by
        unfold clockTestAfterClear
        dsimp only
        split
        · exact (hi ‹i ∈ E›).elim
        · rfl]
      simpa only [if_neg hi] using he
  have hField : fill input.sites input.exterior b.field = (clockTestAfterClear D w.val p E).field :=
    edit.output_field a w p input.exterior
  have hT : chosenContactClockTest input s (b.chart t) = clockTestAfterClear D w.val p E := by
    calc
      _ = {D with field := fill input.sites input.exterior b.field, nomination := b.nomination} := rfl
      _ = {D with
          field := (clockTestAfterClear D w.val p E).field
          nomination := (clockTestAfterClear D w.val p E).nomination} :=
        congrArg₂ (fun (ω : Config) (nom : (Cen j) → Option Vertex) ↦ {D with field := ω, nomination := nom})
          hField hNom
      _ = _ := rfl
  rw [show edit.clocks t = t from largeContactAtomAction_clocks E t]
  apply chosenInsertionSample_active_eq_of_active input s a b t t
  · intro i
    rw [hT]
    exact hMask i
  · intro i hi
    have hi' : i ∉ E := fun h ↦ hOnlyRejected i h hi
    exact (congrFun hNom i).trans (by simp only [clockTestAfterClear,if_neg hi']; rfl)

set_option maxHeartbeats 500000 in
/-- The actual large-circuit atom preserves the physical active mask
and supplies the exact inverse certificate for its cleared branch. -/
theorem chosenLargeRetainedClockEdit_eventually
    (h : Tendsto (fun j ↦ packing q hq n j / heightBudget (n j)) atTop atTop) :
    ∀ᶠ j in atTop, ∀ (input : EnergyInput q hq n j) (s : ℝ) (a : InsertionLawAtom input.tile input.sites)
      (t : (Cen j) ⊕ (Cen j) → ℝ) (code : Dart ↪ ℕ) (center : Vertex) (count v : ℕ) (tag : Dart) (x : Vertex),
      let ω := fill input.sites input.exterior a.field
      let D := chosenContactClockTest input s (a.chart t)
      let active := (chosenInsertionAtomSample input s a t).active
      let life := fun l ↦ t (.inl l)
      let mark := fun l ↦ t (.inr l)
      let tileCenter (i : Cen j) := ArmCollisionSums.tileCenter input.anchor (selectedMeshIndex q hq n j) i.val
      let radius := alpha q hq n j * proximity q hq n j s + mesh q hq n j
      ∀ (C : RetainedContactChart ω tag x (energyRadius n j) v) (k : Fin 256)
        (ret : (C.returns k).returns) (U : C.SlabContact k ret) (w : input.sites) (dir : Bool),
        ret ∈ C.retainedReturns k (fun i ↦ (rotateContactTile^[C.turn.val]) (input.tile i))
          (startTime q hq n j) t (active.image (rotateVertex^[C.turn.val])) →
        t ∈ a.clockFiber (startTime q hq n j) →
        w.val = U.physicalSite → 530 ≤ v → startTime q hq n j ≤ s → 0 ≤ s →
        circuitInBin (circuitTrace ω tag) v →
        proximity q hq n j s * (moderate q hq n j)^(-(1/10 : ℝ)) ≤ (2 : ℝ)^v →
        proximity q hq n j s * (moderate q hq n j)^(-(1/40 : ℝ)) / 20 ≤ (2 : ℝ)^v →
        dist center.toPoint w.val.toPoint ≤ 4 * blockSide q hq n j s →
        (∀ l y, a.nomination l = some y → dist (tileCenter l).toPoint y.toPoint ≤ mesh q hq n j) →
        (∀ l, 0 ≤ mark l) →
        a.chart t ∉ chosenContactException input code center (chosenTrialRegion input center (4 * blockSide q hq n j s))
          (energyRadius n j) v count s 8 →
        let E := rejectedContactNominees D life mark w.val
        let edit := largeContactAtomAction E
        let p := RetainedContactChart.SlabContact.physicalPairing (C := C) (if dir then U.pairing₂ else U.pairing₁)
        let out := edit.output a w p
        (chosenInsertionAtomSample input s out (edit.clocks t)).active = active ∧
        (∀ i, edit = .clear i →
          i ∈ a.retained ∧ out.nomination i = none ∧
          insertionClearCenter s life (fun l ↦ (tileCenter l).toPoint) w.val.toPoint radius = some i ∧
          Eligible life D.distance D.threshold mark D.start D.time i ∧
          dist (tileCenter i).toPoint w.val.toPoint ≤ radius ∧
          2 * radius ≤ D.threshold D.time * Real.exp (-mark i)) := by
  have hM := moderate_tendsto q hq n (packing_tendsto q hq n h)
  filter_upwards [chosenLargeRegisteredContact_budgets_eventually h,hM.eventually_ge_atTop (2 : ℝ)]
    with j hBudget hM
  intro input s a t code center count v tag x ω D active life mark tileCenter radius
    C k ret U w dir hRet hFiber hw hv hS hs hbin hLow hLarge hNearW hNear hn hGood E edit p out
  have hmark := chosenGoodWindow_contactMark input s code center (energyRadius n j) v count (a.chart t)
    w.val hS hs hM hNearW hGood
  obtain ⟨hRadius,hSep,hWidth⟩ := hBudget input s v k (a.chart t) w.val hLow hLarge hn hmark
  have hDist : D.distance = fun i l ↦ dist (tileCenter i).toPoint (tileCenter l).toPoint :=
    chosenCenterDistance_eq_dist input.anchor
  obtain ⟨hCard,hClear,hMask⟩ := U.largeClockMask D life mark tileCenter hDist input.tile t
    (startTime q hq n j) active hRet (fun i y hi hy ↦ chosenInsertionSample_activeNominee_mem input s a t i y hi hy)
    hbin hv hS hNear (fun i _ ↦ hRadius i) (fun i hi hd ↦ hSep i hi (hw.symm ▸ hd)) (fun i _ ↦ hWidth i)
  have hE : rejectedContactNominees D life mark U.physicalSite = E :=
    congrArg (rejectedContactNominees D life mark) hw.symm
  have hCard' : E.card ≤ 1 := Eq.mp (congrArg (fun f : Finset (Cen j) ↦ f.card ≤ 1) hE) hCard
  have hAct (i : Cen j) : (clockTestAfterClear D w.val p E).active life mark i ↔ D.active life mark i := by
    have hChart := (hMask dir i : (clockTestAfterClear D U.physicalSite p
      (rejectedContactNominees D life mark U.physicalSite)).active life mark i ↔ D.active life mark i)
    have he := congrArg₂ (fun z F ↦ (clockTestAfterClear D z p F).active life mark i) hw hE.symm
    exact (Iff.of_eq he).trans hChart
  have hOld := largeOutputAtom_active input s a t E hCard' w p hAct (fun _ hi ↦ (Finset.mem_filter.mp hi).2.2.1)
  refine ⟨hOld,?_⟩
  · intro i hi
    have hiE : i ∈ E := by
      change largeContactAtomAction E = .clear i at hi
      unfold largeContactAtomAction at hi
      split at hi
      · exact (InsertionAtomAction.clear.inj hi) ▸ ‹E.Nonempty›.choose_spec
      · cases hi
    obtain ⟨helig,_,y,hy,hRead⟩ := (Finset.mem_filter.mp hiE).2
    have hNearI := hNear i y hy
    have hTri := dist_triangle (tileCenter i).toPoint y.toPoint w.val.toPoint
    have hRad : D.alpha * (D.threshold D.time * Real.exp (-mark i)) + mesh q hq n j ≤ radius := hRadius i
    have hNear' : dist (tileCenter i).toPoint w.val.toPoint ≤ radius := by
      linarith only [hTri,hNearI,hRead,hRad]
    have hRetained : i ∈ a.retained := by
      change insertionRetainedCenters (startTime q hq n j) t = a.retained at hFiber
      rw [← hFiber,insertionRetainedCenters]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hS.trans_lt helig.1⟩
    have hC := hClear i (hE.symm ▸ hiE)
    have hC' : insertionClearCenter s life (fun l ↦ (tileCenter l).toPoint) w.val.toPoint radius = some i :=
      congrArg (fun z : Vertex ↦ insertionClearCenter s life (fun l ↦ (tileCenter l).toPoint) z.toPoint radius) hw
        |>.trans hC
    have hNom : out.nomination i = none := by
      have he := congrFun (largeContactAtomAction_output_nomination E hCard' a w p) i
      exact he.trans (ite_eq_left hiE)
    exact ⟨hRetained,hNom,hC',helig,hNear',hSep i helig hNear'⟩

end Lorentz.Transport
