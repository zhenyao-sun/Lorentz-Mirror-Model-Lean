module

public import Lorentz.Transport.InsertionMeasuredDepth
public import Lorentz.Transport.OrientedDepthOutput

@[expose] public section

namespace Lorentz.Transport

open Exposure Geometry Network.PhysicalEnergy ScaleParameterBudget MeasureTheory UniqueRay Surgery Function
open scoped Classical ENNReal

variable {q : ℝ} {hq : 0 < q ∧ q < 1} {n : ℕ → ℕ} {j : ℕ}

local notation "I" => Center q hq n j

/-- Read an actual inward slab dart in the chart where the inverse is
computed. Its correct side on each endpoint follows from the pullback. -/
def turnDepthStub (r v : ℕ) (turn : Fin 4) (unit : Fin 256) (row : ℤ)
    (stub : CutStub (orientedDepthSlab r v turn unit row)) : CutStub (transportDepthSlab r v unit row) :=
  ⟨(Dart.rotate^[turn.val]) stub.dart,
    by rw [iterated_rotatedDart_head]; exact (mem_orientedDepthSlab _ _ _ _ _ _).mp stub.head_inside,
    by rw [iterated_rotatedDart_tail]; exact fun h ↦ stub.tail_outside ((mem_orientedDepthSlab _ _ _ _ _ _).mpr h)⟩

/-- The terminal trace of a physical inward stub becomes the same
terminal trace in its rounded chart. -/
theorem turnDepthStub_trace (r v : ℕ) (turn : Fin 4) (unit : Fin 256) (row : ℤ)
    (stub : CutStub (orientedDepthSlab r v turn unit row)) (ω : Config) :
    (turnDepthStub r v turn unit row stub).trace ((rotateConfig^[turn.val]) ω) =
      (stub.trace ω).map (Dart.rotate^[turn.val]) := by
  obtain ⟨a,ha,ht⟩ := pullbackCutStub_trace turn.val (mem_orientedDepthSlab r v turn unit row)
    (turnDepthStub r v turn unit row stub) ω
  have hD : a.dart = stub.dart := (rotateDart_injective.iterate turn.val) ha
  have he : a = stub := by cases a; cases stub; congr 1
  exact he ▸ ht

/-- Reversing either physical endpoint commutes with reading its
rounded chart. -/
theorem turnDepthStub_reverse (r v : ℕ) (turn : Fin 4) (unit : Fin 256) (row : ℤ)
    (stub : CutStub (orientedDepthSlab r v turn unit row)) (ω : Config) :
    turnDepthStub r v turn unit row (reverseStub stub ω) =
      reverseStub (turnDepthStub r v turn unit row stub) ((rotateConfig^[turn.val]) ω) := by
  let η := (rotateConfig^[turn.val]) ω
  have htrace :
      (turnDepthStub r v turn unit row (reverseStub stub ω)).trace η =
        (reverseStub (turnDepthStub r v turn unit row stub) η).trace η := by
    rw [turnDepthStub_trace,reverseStub_trace,reverseStub_trace,turnDepthStub_trace]
    rw [List.map_map,List.map_reverse,List.map_reverse,List.map_map]
    have h (d : Dart) :
        (Dart.rotate^[turn.val]) d.reverse = ((Dart.rotate^[turn.val]) d).reverse := by
      induction turn.val with
      | zero => rfl
      | succ n ih => rw [iterate_succ_apply',iterate_succ_apply',ih,rotatedDart_reverse]
    rw [show (Dart.rotate^[turn.val]) ∘ Dart.reverse = Dart.reverse ∘ (Dart.rotate^[turn.val]) from funext h]
  have hHead := congrArg List.head? htrace
  rw [terminal_head?_eq,terminal_head?_eq,Option.some.injEq] at hHead
  generalize turnDepthStub r v turn unit row (reverseStub stub ω) = a at hHead ⊢
  generalize reverseStub (turnDepthStub r v turn unit row stub) ((rotateConfig^[turn.val]) ω) = b at hHead ⊢
  cases a
  cases b
  congr 1

/-- The same four chart candidates pay either end of the physical
depth score. This is an equality at the actual output field. -/
theorem orientedDepthStubCandidates_turn_reverse (r v : ℕ) (turn : Fin 4) (unit : Fin 256) (row : ℤ)
    (stub : CutStub (orientedDepthSlab r v turn unit row)) (ω : Config) :
    orientedDepthStubCandidates (turnDepthStub r v turn unit row (reverseStub stub ω)) turn ω
      (transportSlabDepth v unit row) =
    orientedDepthStubCandidates (turnDepthStub r v turn unit row stub) turn ω
      (transportSlabDepth v unit row) := by
  unfold orientedDepthStubCandidates
  rw [turnDepthStub_reverse,depthStubCircuitCandidates,depthStubCircuitCandidates,reverseStub_involution,Finset.union_comm]

/-- A translated output is charged on its physical slab and decoded
in its rounded chart. The fixed inward dart has at most eight old
tagged records across the two traversal orientations. -/
theorem shiftedChosenInsertionAtom_orientedStub_le
    (input : EnergyInput q hq n j) (s : ℝ) (a : InsertionLawAtom input.tile input.sites)
    (code : Dart ↪ ℕ) (r v : ℕ) (turn : Fin 4) (unit : Fin 256) (row : ℤ)
    (stub : CutStub (orientedDepthSlab r v turn unit row))
    (axis : Bool) (region : Set Point) (cap : ℕ)
    (D : ClockTest I) (hDN : D.nomination = a.nomination)
    (center : I → Point) (hDist : D.distance = fun i k ↦ dist (center i) (center k))
    (hs : D.start ≤ D.time) (hmon : Monotone D.threshold) (hg : 0 ≤ D.threshold D.time)
    (hα : 0 ≤ D.alpha) (radius diam : ℝ) (fallback : I)
    (hnear : ∀ i x, D.nomination i = some x → dist (center i) x.toPoint ≤ radius)
    (records : Finset (RestoredContact (fill input.sites input.exterior a.field) × Dart))
    (hrecords : ∀ z ∈ records, z.1.old ∈ orientedDepthStubCandidates (turnDepthStub r v turn unit row stub) turn (fill input.sites input.exterior a.field) (transportSlabDepth v unit row))
    (hcircuits : ∀ z ∈ records, CircuitRepresentative code z.1.old z.2 ∧ ∃ f ∈ circuitTrace z.1.old z.2, f.head = z.1.site)
    (circuit : records → Finset Vertex) (source : records → I → Set (I ⊕ I → ℝ))
    (hsite : ∀ z : records, z.val.1.site ∈ input.sites)
    (htile : ∀ (z : records) i, i ∈ a.retained → z.val.1.site ∉ (input.tile i).sites)
    (hdiam : ∀ z : records, ∀ x ∈ circuit z, ∀ w ∈ circuit z, dist x.toPoint w.toPoint ≤ diam)
    (hsource : ∀ (z : records) i t, t ∈ source z i →
      let O := ({D with field := fill input.sites input.exterior a.field} : ClockTest I).observe (insertionClockShift i t)
      i ∈ O.active ∧ (∃ x ∈ circuit z, D.nomination i = some x) ∧
      ∀ l ∈ O.active, l ≠ i → (∃ y ∈ circuit z, D.nomination l = some y) →
        2 * radius + diam ≤ D.threshold D.time * Real.exp (-O.mark i) ∨
        2 * radius + diam ≤ D.threshold D.time * Real.exp (-O.mark l)) :
    let law := ∑ z : records,
      shiftedContactClockLaw input.exterior input.tile q input.mass a.retained a.field a.nomination z.val.1 (source z)
    (∫⁻ t in a.clockFiber (startTime q hq n j), chosenInsertionAtomStub input s a axis stub (orientedSlabDepth v turn unit row) region cap t ∂law) ≤
      (8 : ℝ≥0∞) * (finiteEnergy q * (32 : ℝ≥0∞)^4000) *
      insertionAtomWeight input.exterior input.tile q input.mass a.retained a.field a.nomination *
        ∫⁻ t in a.clockFiber (startTime q hq n j), chosenInsertionAtomStub input s a axis stub (orientedSlabDepth v turn unit row) region cap t ∂clockLaw I := by
  intro law
  have hcard : records.card ≤ 8 :=
    (restoredCircuitRepresentatives_card_le code records _ hrecords hcircuits).trans
      (Nat.mul_le_mul_left _ (orientedDepthStubCandidates_card_le _ turn _ _))
  have hdom := shiftedContactClockLaw_sum_le input.exterior input.tile q hq input.mass a.retained a.field
    D center hDist hs hmon hg hα radius diam fallback hnear records Prod.fst _ hcard circuit source hsite htile hdiam hsource
  rw [hDN] at hdom
  exact restricted_lintegral_le_weighted_clock (clockLaw I) (a.clockFiber (startTime q hq n j))
    (chosenInsertionAtomStub input s a axis stub (orientedSlabDepth v turn unit row) region cap) _ _ hdom

/-- A cleared output pays the same physical inward-stub score. -/
theorem clearedChosenInsertionAtom_orientedStub_le
    (input : EnergyInput q hq n j) (s : ℝ) (a : InsertionLawAtom input.tile input.sites)
    (code : Dart ↪ ℕ) (r v : ℕ) (turn : Fin 4) (unit : Fin 256) (row : ℤ)
    (stub : CutStub (orientedDepthSlab r v turn unit row))
    (axis : Bool) (region : Set Point) (cap : ℕ)
    (D : ClockTest I) (hDN : D.nomination = a.nomination)
    (center : I → Point) (hDist : D.distance = fun i k ↦ dist (center i) (center k))
    (hs : D.start ≤ D.time) (radius : ℝ)
    (records : Finset (RestoredContact (fill input.sites input.exterior a.field) × Dart))
    (hrecords : ∀ z ∈ records, z.1.old ∈ orientedDepthStubCandidates (turnDepthStub r v turn unit row stub) turn (fill input.sites input.exterior a.field) (transportSlabDepth v unit row))
    (hcircuits : ∀ z ∈ records, CircuitRepresentative code z.1.old z.2 ∧ ∃ f ∈ circuitTrace z.1.old z.2, f.head = z.1.site)
    (cleared : records → Finset a.retained)
    (restored : (z : records) → cleared z → Finset (Option Vertex))
    (source : (z : records) → cleared z → Option Vertex → Set (I ⊕ I → ℝ))
    (hsite : ∀ z : records, z.val.1.site ∈ input.sites)
    (htile : ∀ (z : records) i, i ∈ a.retained → z.val.1.site ∉ (input.tile i).sites)
    (hnom : ∀ (z : records) (i : cleared z), D.nomination i.val.val = none)
    (hsub : ∀ (z : records) (i : cleared z), restored z i ⊆ insert none ((input.tile i.val.val).sites.image some))
    (hold : ∀ (z : records) (i : cleared z), (∑ y ∈ (input.tile i.val.val).sites,
      (input.tile i.val.val).siteMass q input.mass z.val.1.old y) ≤ 1)
    (hnew : ∀ (z : records) (i : cleared z), (∑ y ∈ (input.tile i.val.val).sites,
      (input.tile i.val.val).siteMass q input.mass (fill input.sites input.exterior a.field) y) ≤ 1/2)
    (hsource : ∀ z i k t, t ∈ source z i k →
      Eligible (fun l ↦ t (.inl l)) D.distance D.threshold (fun l ↦ t (.inr l)) D.start D.time i.val.val ∧
      dist (center i.val.val) z.val.1.site.toPoint ≤ radius ∧
      2 * radius ≤ D.threshold D.time * Real.exp (-t (.inr i.val.val))) :
    let law := ∑ z : records, clearedContactClockLaw input.exterior input.tile q input.mass a.retained
      a.field a.nomination z.val.1 (cleared z) (restored z) (source z)
    (∫⁻ t in a.clockFiber (startTime q hq n j), chosenInsertionAtomStub input s a axis stub (orientedSlabDepth v turn unit row) region cap t ∂law) ≤
      (8 : ℝ≥0∞) * (2 * finiteEnergy q) *
      insertionAtomWeight input.exterior input.tile q input.mass a.retained a.field a.nomination *
        ∫⁻ t in a.clockFiber (startTime q hq n j), chosenInsertionAtomStub input s a axis stub (orientedSlabDepth v turn unit row) region cap t ∂clockLaw I := by
  letI : MeasurableSpace (Option I) := ⊤
  letI : MeasurableSingletonClass (Option I) := ⟨fun _ ↦ trivial⟩
  intro law
  have hcard : records.card ≤ 8 :=
    (restoredCircuitRepresentatives_card_le code records _ hrecords hcircuits).trans
      (Nat.mul_le_mul_left _ (orientedDepthStubCandidates_card_le _ turn _ _))
  have hdom := clearedContactClockLaw_sum_le input.exterior input.tile q hq input.mass a.retained a.field
    D center hDist hs radius records Prod.fst _ hcard cleared restored source hsite htile hnom hsub hold hnew hsource
  rw [hDN] at hdom
  exact restricted_lintegral_le_weighted_clock (clockLaw I) (a.clockFiber (startTime q hq n j))
    (chosenInsertionAtomStub input s a axis stub (orientedSlabDepth v turn unit row) region cap) _ _ hdom

/-- With the original nomination and clocks, the displayed physical
inward-stub score is transported by the single-site finite-energy factor. -/
theorem unchangedChosenInsertionAtom_orientedStub_le
    (input : EnergyInput q hq n j) (s : ℝ) (a : InsertionLawAtom input.tile input.sites)
    (code : Dart ↪ ℕ) (r v : ℕ) (turn : Fin 4) (unit : Fin 256) (row : ℤ)
    (stub : CutStub (orientedDepthSlab r v turn unit row)) (axis : Bool) (region : Set Point) (cap : ℕ)
    (records : Finset (RestoredContact (fill input.sites input.exterior a.field) × Dart))
    (hrecords : ∀ z ∈ records, z.1.old ∈ orientedDepthStubCandidates (turnDepthStub r v turn unit row stub) turn
      (fill input.sites input.exterior a.field) (transportSlabDepth v unit row))
    (hcircuits : ∀ z ∈ records, CircuitRepresentative code z.1.old z.2 ∧
      ∃ f ∈ circuitTrace z.1.old z.2, f.head = z.1.site)
    (source : records → Set (I ⊕ I → ℝ))
    (hsite : ∀ z : records, z.val.1.site ∈ input.sites)
    (htile : ∀ (z : records) i, i ∈ a.retained → z.val.1.site ∉ (input.tile i).sites) :
    let score := chosenInsertionAtomStub input s a axis stub (orientedSlabDepth v turn unit row) region cap
    let law := ∑ z : records, unchangedContactClockLaw input.exterior input.tile q input.mass a.retained
      a.field a.nomination z.val.1 (source z)
    (∫⁻ t in a.clockFiber (startTime q hq n j), score t ∂law) ≤
      (8 : ℝ≥0∞) * finiteEnergy q *
        insertionAtomWeight input.exterior input.tile q input.mass a.retained a.field a.nomination *
        ∫⁻ t in a.clockFiber (startTime q hq n j), score t ∂clockLaw I := by
  intro score law
  have hcard : records.card ≤ 8 :=
    (restoredCircuitRepresentatives_card_le code records _ hrecords hcircuits).trans
      (Nat.mul_le_mul_left _ (orientedDepthStubCandidates_card_le _ turn _ _))
  have hdom := unchangedContactClockLaw_sum_le input.exterior input.tile q hq input.mass a.retained a.field
    a.nomination records Prod.fst _ hcard source hsite htile
  exact restricted_lintegral_le_weighted_clock (clockLaw I) (a.clockFiber (startTime q hq n j)) score _ _ hdom

end Lorentz.Transport
