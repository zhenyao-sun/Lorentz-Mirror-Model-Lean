module

public import Lorentz.Transport.ContactTrialCircuitCover
public import Lorentz.Transport.InsertionAtomAction
public import Lorentz.Transport.InsertionOrientedDepthLaw
public import Lorentz.Transport.SlabContactScoring

@[expose] public section

namespace Lorentz.Transport

open Exposure Geometry ScaleParameterBudget MeasureTheory Surgery Function Network.PhysicalEnergy
open scoped Classical

variable {q : ℝ} {hq : 0 < q ∧ q < 1} {n : ℕ → ℕ} {j : ℕ}

local notation "I" => Center q hq n j

/-- Retention on an insertion atom reads only its discrete startup
mask and the actual sampled active vertices. The continuous age
coordinates have no further role in selecting the return. -/
theorem retainedReturns_eq_of_startupMask {ι : Type*} {ω : Config} {tag : Dart} {mark : Vertex}
    {r v : ℕ} (C : RetainedContactChart ω tag mark r v) (k : Fin 256)
    (tile : ι → NominationTile) (S : ℝ) {t u : ι ⊕ ι → ℝ}
    (h : ∀ i, S < t (.inl i) ↔ S < u (.inl i)) (active : Finset Vertex) :
    C.retainedReturns k tile S t active = C.retainedReturns k tile S u active := by
  ext ret
  unfold RetainedContactChart.retainedReturns
  simp only [Finset.mem_filter,h]

theorem retainedReturn_no_common_active {ι : Type*} {ω : Config} {tag : Dart} {mark : Vertex} {r v : ℕ}
    (C : RetainedContactChart ω tag mark r v) (k : Fin 256) (tile : ι → NominationTile)
    (S : ℝ) (t : ι ⊕ ι → ℝ) (active : Finset Vertex) (ret : (C.returns k).returns)
    (hret : ret ∈ C.retainedReturns k tile S t active) :
    ¬ ∃ x ∈ active ∩ ((circuitTrace C.field C.start).map Dart.head).toFinset,
      x ∈ ((ret.val.trace C.field).map Dart.head).toFinset :=
  (Finset.mem_filter.mp hret).2.2

/-- A fixed representative of the discrete startup clock fiber.
Only the lifetime coordinates are used in the retained-return test. -/
noncomputable def atomStartupClock {ι : Type*} (S : ℝ) (startup : Finset ι) : ι ⊕ ι → ℝ
  | .inl i => if i ∈ startup then S + 1 else S
  | .inr _ => 0

theorem lt_atomStartupClock_iff {ι : Type*} (S : ℝ) (startup : Finset ι) (i : ι) :
    S < atomStartupClock S startup (.inl i) ↔ i ∈ startup := by
  by_cases h : i ∈ startup <;> simp [atomStartupClock,h]

theorem retainedReturns_atom_clockFiber (input : EnergyInput q hq n j)
    (a : InsertionLawAtom input.tile input.sites) (t : I ⊕ I → ℝ)
    (ht : t ∈ a.clockFiber (startTime q hq n j))
    {tag : Dart} {mark : Vertex} {r v : ℕ}
    (C : RetainedContactChart (fill input.sites input.exterior a.field) tag mark r v)
    (k : Fin 256) (active : Finset Vertex) :
    C.retainedReturns k (fun i ↦ (rotateContactTile^[C.turn.val]) (input.tile i))
      (startTime q hq n j) t (active.image (rotateVertex^[C.turn.val])) =
    C.retainedReturns k (fun i ↦ (rotateContactTile^[C.turn.val]) (input.tile i))
      (startTime q hq n j) (atomStartupClock (startTime q hq n j) a.retained)
      (active.image (rotateVertex^[C.turn.val])) := by
  apply retainedReturns_eq_of_startupMask
  intro i
  rw [lt_atomStartupClock_iff]
  change insertionRetainedCenters (startTime q hq n j) t = a.retained at ht
  rw [← ht,insertionRetainedCenters]
  simp

/-- The actual retained-return source event is measurable inside
the clock fiber of a fixed physical and nomination atom. -/
theorem measurableSet_retainedReturn_atom (input : EnergyInput q hq n j) {s : ℝ}
    (hs : startTime q hq n j ≤ s) (hM : 0 < moderate q hq n j)
    (a : InsertionLawAtom input.tile input.sites)
    {tag : Dart} {mark : Vertex} {r v : ℕ}
    (C : RetainedContactChart (fill input.sites input.exterior a.field) tag mark r v)
    (k : Fin 256) (ret : (C.returns k).returns) :
    MeasurableSet {t : I ⊕ I → ℝ | t ∈ a.clockFiber (startTime q hq n j) ∧
      ret ∈ C.retainedReturns k (fun i ↦ (rotateContactTile^[C.turn.val]) (input.tile i))
        (startTime q hq n j) t ((chosenInsertionAtomSample input s a t).active.image
          (rotateVertex^[C.turn.val]))} := by
  let X (z : SquareSample (square input.anchor (energyRadius n j))) : Prop :=
    ret ∈ C.retainedReturns k (fun i ↦ (rotateContactTile^[C.turn.val]) (input.tile i))
      (startTime q hq n j) (atomStartupClock (startTime q hq n j) a.retained)
      (z.active.image (rotateVertex^[C.turn.val]))
  have hEq : {t : I ⊕ I → ℝ | t ∈ a.clockFiber (startTime q hq n j) ∧
      ret ∈ C.retainedReturns k (fun i ↦ (rotateContactTile^[C.turn.val]) (input.tile i))
        (startTime q hq n j) t ((chosenInsertionAtomSample input s a t).active.image
          (rotateVertex^[C.turn.val]))} =
      a.clockFiber (startTime q hq n j) ∩ (chosenInsertionAtomSample input s a) ⁻¹' {z | X z} := by
    ext t
    change (_ ∧ _) ↔ (_ ∧ X (chosenInsertionAtomSample input s a t))
    apply and_congr_right
    intro ht
    unfold X
    rw [retainedReturns_atom_clockFiber input a t ht C k]
  rw [hEq]
  exact (a.measurableSet_clockFiber _).inter ((measurable_chosenInsertionAtomSample input hs hM a) trivial)

/-- The exceptional-circuit event is measurable on a fixed old atom:
the only varying predicates are the actual local clock exceptions. -/
theorem measurableSet_circuitHasBadContactBox_atom (input : EnergyInput q hq n j)
    (code : Dart ↪ ℕ) (s : ℝ) (v count : ℕ) (a : InsertionLawAtom input.tile input.sites)
    (trace : List Dart) :
    MeasurableSet {t : I ⊕ I → ℝ | circuitHasBadContactBox input code s v count (a.chart t) trace} := by
  let L := blockSide q hq n j s
  let boxes := chosenResamplingBoxes input s
  let center (b : boxes) := contactTrialBoxCenter input s b.val
  let Near (b : boxes) := ∀ e ∈ trace,
    dist (center b).toPoint e.head.toPoint ≤ 3 * L ∧ dist (center b).toPoint e.tail.toPoint ≤ 3 * L
  let Bad (b : boxes) := chosenContactException input code (center b) (chosenTrialRegion input (center b) (4*L))
    (energyRadius n j) v count s 8
  have hE : {t : I ⊕ I → ℝ | circuitHasBadContactBox input code s v count (a.chart t) trace} =
      ⋃ b : boxes, if Near b then (a.chart ⁻¹' Bad b) else ∅ := by
    ext t
    simp only [Set.mem_iUnion,Set.mem_ofPred_eq,circuitHasBadContactBox]
    constructor
    · rintro ⟨b,hb,hN,hbad⟩
      exact ⟨⟨b,hb⟩,by rw [if_pos hN]; exact hbad⟩
    · rintro ⟨b,hb⟩
      by_cases he : Near b
      · rw [if_pos he] at hb
        exact ⟨b.val,b.property,he,hb⟩
      · simp [he] at hb
  rw [hE]
  apply MeasurableSet.iUnion
  intro b
  split
  · exact (measurableSet_chosenContactException _ _ _ _ _ _ _ _ _).preimage a.measurable_chart
  · exact MeasurableSet.empty

namespace RetainedContactChart.SlabContact

variable {ω : Config} {tag : Dart} {mark : Vertex} {r v : ℕ}
variable {C : RetainedContactChart ω tag mark r v} {k : Fin 256} {ret : (C.returns k).returns}

/-- A marked physical head away from the switch itself recovers the
same old field in either completed output. -/
theorem physicalHeadInverse_of_head_ne
    (U : SlabContact C k ret)
    (hb : circuitInBin (circuitTrace ω tag) v) (hv : 530 ≤ v) (dir : Bool)
    (y : Vertex) (hy' : y ≠ U.physicalSite) (hy : ∃ e ∈ circuitTrace ω tag, e.head = y) :
    let η := switch ω U.physicalSite (physicalPairing (C := C) (if dir then U.pairing₂ else U.pairing₁))
    ω ∈ orientedPassageCandidates r v η y := by
  intro η
  obtain ⟨w,p₁,p₂,base,hFirst,hSite,h₁,h₂,hDiff,_,hInv⟩ := C.registerBothPhysicalOutputs hb hv k ret
  have hbase := Option.some.inj (hFirst.symm.trans U.firstContact)
  have hV : Function.RightInverse (rotateVertex.symm^[C.turn.val]) (rotateVertex^[C.turn.val]) :=
    Function.RightInverse.iterate (Equiv.apply_symm_apply rotateVertex) _
  have hBaseSite : U.returnDart.head = U.base.site := by rw [← U.base_eq]; rfl
  have hw : U.physicalSite = w := (rotateVertex.injective.iterate C.turn.val)
    ((hV _).trans (hBaseSite.trans ((congrArg Arrival.site hbase.symm).trans hSite)))
  obtain ⟨hP,hQ⟩ := hInv y (hw ▸ hy') hy
  let p := physicalPairing (C := C) (if dir then U.pairing₂ else U.pairing₁)
  have hp : p ≠ ω w := by
    rw [← hw]
    cases dir
    · exact U.physicalPairing_ne_old _ U.different₁
    · exact U.physicalPairing_ne_old _ U.different₂
  change ω ∈ orientedPassageCandidates r v (switch ω U.physicalSite p) y
  rw [hw]
  rcases other_pairing_cases _ p₁ p₂ p h₁ h₂ hDiff hp with h | h
  · simpa only [h] using hP
  · simpa only [h] using hQ

/-- Every physical head charged by an actual score is away from the
inactive switch and therefore has the four-normal passage inverse. -/
theorem physicalHeadInverse {ι : Type*} {inside active : Finset Vertex}
    (U : SlabContact C k ret) (tile : ι → NominationTile) (S : ℝ) (t : ι ⊕ ι → ℝ)
    (hret : ret ∈ C.retainedReturns k (fun i ↦ (rotateContactTile^[C.turn.val]) (tile i)) S t
      (active.image (rotateVertex^[C.turn.val])))
    (hb : circuitInBin (circuitTrace ω tag) v) (hv : 530 ≤ v) (dir : Bool)
    (y : Active inside active) (hy : y ∈ contactArcHeads inside active (circuitTrace ω tag)) :
    let η := switch ω U.physicalSite (physicalPairing (C := C) (if dir then U.pairing₂ else U.pairing₁))
    ω ∈ orientedPassageCandidates r v η y.val :=
  U.physicalHeadInverse_of_head_ne hb hv dir y.val
    (fun h ↦ (U.physicalRetainedMask tile S t hret).1 (h ▸ (Finset.mem_inter.mp y.property).2))
    ((contactArcHeads_mem_iff _ _).mp hy)

/-- Both inward depth scores in the actual output have the same
four-field inverse. The inverse uses the rounded chart while the
score remains in the physical energy network. -/
theorem physicalScoringStubInverse (U : SlabContact C k ret) (dir reverse : Bool) :
    let η := switch ω U.physicalSite (physicalPairing (C := C) (if dir then U.pairing₂ else U.pairing₁))
    let a := if reverse then reverseStub U.physicalScoringStub η else U.physicalScoringStub
    ω ∈ orientedDepthStubCandidates (turnDepthStub r v C.turn k (C.row k) a) C.turn η
      (transportSlabDepth v k (C.row k)) := by
  intro η a
  have hd : turnDepthStub r v C.turn k (C.row k) U.physicalScoringStub = U.slabStub.val := by
    have ht := U.physicalScoringStub_dart
    change (turnDepthStub r v C.turn k (C.row k) U.physicalScoringStub).dart = U.slabStub.val.dart at ht
    generalize turnDepthStub r v C.turn k (C.row k) U.physicalScoringStub = x at ht ⊢
    generalize U.slabStub.val = y at ht ⊢
    cases x
    cases y
    congr 1
  have h : ω ∈ orientedDepthStubCandidates U.slabStub.val C.turn η (transportSlabDepth v k (C.row k)) := by
    cases dir
    · exact U.physicalInverse₁
    · exact U.physicalInverse₂
  cases reverse
  · change ω ∈ orientedDepthStubCandidates (turnDepthStub r v C.turn k (C.row k) U.physicalScoringStub)
      C.turn η (transportSlabDepth v k (C.row k))
    rwa [hd]
  · change ω ∈ orientedDepthStubCandidates (turnDepthStub r v C.turn k (C.row k) (reverseStub U.physicalScoringStub η))
      C.turn η (transportSlabDepth v k (C.row k))
    rwa [orientedDepthStubCandidates_turn_reverse,hd]

end RetainedContactChart.SlabContact

end Lorentz.Transport
