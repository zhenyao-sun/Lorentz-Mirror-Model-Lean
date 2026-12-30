module

public import Lorentz.Transport.InsertionMeasuredStars
public import Lorentz.Transport.OrientedContactInverse

@[expose] public section

namespace Lorentz.Transport

open Exposure Geometry ScaleParameterBudget MeasureTheory UniqueRay
open scoped Classical ENNReal

variable {q : ℝ} {hq : 0 < q ∧ q < 1} {n : ℕ → ℕ} {j : ℕ}

local notation "I" => Center q hq n j

/-- The worst marked-head inverse multiplicity across all four normals,
including both possible old circuit tags at a recovered contact. -/
def orientedHeadMultiplicity : ℕ := 2 * (4 * (256 * (transportLineBound * 8)))

private theorem orientedRestoredHeadRecords_card_le (input : EnergyInput q hq n j)
    (a : InsertionLawAtom input.tile input.sites) (code : Dart ↪ ℕ) (r v : ℕ) (hv : 530 ≤ v) (y : Vertex)
    (records : Finset (RestoredContact (fill input.sites input.exterior a.field) × Dart))
    (hrecords : ∀ z ∈ records, z.1.old ∈ orientedPassageCandidates r v (fill input.sites input.exterior a.field) y)
    (hcircuits : ∀ z ∈ records, CircuitRepresentative code z.1.old z.2 ∧
      ∃ f ∈ circuitTrace z.1.old z.2, f.head = z.1.site) : records.card ≤ orientedHeadMultiplicity :=
  (restoredCircuitRepresentatives_card_le code records _ hrecords hcircuits).trans
    (Nat.mul_le_mul_left _ (orientedPassageCandidates_card_le r v hv _ y))

/-- The actual translated source measures registered at a fixed inward
head have total weight controlled by the physical passage inverse.
The circuit tags are counted before summing over clock coordinates. -/
theorem shiftedChosenInsertionAtom_headScore_le
    (input : EnergyInput q hq n j) (a : InsertionLawAtom input.tile input.sites)
    (code : Dart ↪ ℕ) (r v : ℕ) (hv : 530 ≤ v) (y : Vertex) (score : (I ⊕ I → ℝ) → ℝ≥0∞)
    (D : ClockTest I) (hDN : D.nomination = a.nomination)
    (center : I → Point) (hDist : D.distance = fun i k ↦ dist (center i) (center k))
    (hs : D.start ≤ D.time) (hmon : Monotone D.threshold) (hg : 0 ≤ D.threshold D.time)
    (hα : 0 ≤ D.alpha) (radius diam : ℝ) (fallback : I)
    (hnear : ∀ i x, D.nomination i = some x → dist (center i) x.toPoint ≤ radius)
    (records : Finset (RestoredContact (fill input.sites input.exterior a.field) × Dart))
    (hrecords : ∀ z ∈ records, z.1.old ∈ orientedPassageCandidates r v (fill input.sites input.exterior a.field) y)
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
    (∫⁻ t in a.clockFiber (startTime q hq n j), score t ∂law) ≤
      (orientedHeadMultiplicity : ℝ≥0∞) * (finiteEnergy q * (32 : ℝ≥0∞)^4000) *
      insertionAtomWeight input.exterior input.tile q input.mass a.retained a.field a.nomination *
        ∫⁻ t in a.clockFiber (startTime q hq n j), score t ∂clockLaw I := by
  intro law
  have hcard := orientedRestoredHeadRecords_card_le input a code r v hv y records hrecords hcircuits
  have hdom := shiftedContactClockLaw_sum_le input.exterior input.tile q hq input.mass a.retained a.field
    D center hDist hs hmon hg hα radius diam fallback hnear records Prod.fst _ hcard circuit source hsite htile hdiam hsource
  rw [hDN] at hdom
  exact restricted_lintegral_le_weighted_clock (clockLaw I) (a.clockFiber (startTime q hq n j))
    score _ _ hdom

/-- The same fixed head charge for an output with a cleared nomination. -/
theorem clearedChosenInsertionAtom_headScore_le
    (input : EnergyInput q hq n j) (a : InsertionLawAtom input.tile input.sites)
    (code : Dart ↪ ℕ) (r v : ℕ) (hv : 530 ≤ v) (y : Vertex) (score : (I ⊕ I → ℝ) → ℝ≥0∞)
    (D : ClockTest I) (hDN : D.nomination = a.nomination)
    (center : I → Point) (hDist : D.distance = fun i k ↦ dist (center i) (center k))
    (hs : D.start ≤ D.time) (radius : ℝ)
    (records : Finset (RestoredContact (fill input.sites input.exterior a.field) × Dart))
    (hrecords : ∀ z ∈ records, z.1.old ∈ orientedPassageCandidates r v (fill input.sites input.exterior a.field) y)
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
    (∫⁻ t in a.clockFiber (startTime q hq n j), score t ∂law) ≤
      (orientedHeadMultiplicity : ℝ≥0∞) * (2 * finiteEnergy q) *
      insertionAtomWeight input.exterior input.tile q input.mass a.retained a.field a.nomination *
        ∫⁻ t in a.clockFiber (startTime q hq n j), score t ∂clockLaw I := by
  letI : MeasurableSpace (Option I) := ⊤
  letI : MeasurableSingletonClass (Option I) := ⟨fun _ ↦ trivial⟩
  intro law
  have hcard := orientedRestoredHeadRecords_card_le input a code r v hv y records hrecords hcircuits
  have hdom := clearedContactClockLaw_sum_le input.exterior input.tile q hq input.mass a.retained a.field
    D center hDist hs radius records Prod.fst _ hcard cleared restored source hsite htile hnom hsub hold hnew hsource
  rw [hDN] at hdom
  exact restricted_lintegral_le_weighted_clock (clockLaw I) (a.clockFiber (startTime q hq n j))
    score _ _ hdom
/-- When no nominee is cleared, the entire clock and nomination record
is preserved and only the one-site physical weight changes. -/
theorem unchangedChosenInsertionAtom_headScore_le
    (input : EnergyInput q hq n j) (a : InsertionLawAtom input.tile input.sites)
    (code : Dart ↪ ℕ) (r v : ℕ) (hv : 530 ≤ v) (y : Vertex) (score : (I ⊕ I → ℝ) → ℝ≥0∞)
    (records : Finset (RestoredContact (fill input.sites input.exterior a.field) × Dart))
    (hrecords : ∀ z ∈ records, z.1.old ∈ orientedPassageCandidates r v (fill input.sites input.exterior a.field) y)
    (hcircuits : ∀ z ∈ records, CircuitRepresentative code z.1.old z.2 ∧
      ∃ f ∈ circuitTrace z.1.old z.2, f.head = z.1.site)
    (source : records → Set (I ⊕ I → ℝ))
    (hsite : ∀ z : records, z.val.1.site ∈ input.sites)
    (htile : ∀ (z : records) i, i ∈ a.retained → z.val.1.site ∉ (input.tile i).sites) :
    let law := ∑ z : records, unchangedContactClockLaw input.exterior input.tile q input.mass a.retained
      a.field a.nomination z.val.1 (source z)
    (∫⁻ t in a.clockFiber (startTime q hq n j), score t ∂law) ≤
      (orientedHeadMultiplicity : ℝ≥0∞) * finiteEnergy q *
        insertionAtomWeight input.exterior input.tile q input.mass a.retained a.field a.nomination *
        ∫⁻ t in a.clockFiber (startTime q hq n j), score t ∂clockLaw I := by
  intro law
  have hcard := orientedRestoredHeadRecords_card_le input a code r v hv y records hrecords hcircuits
  have hdom := unchangedContactClockLaw_sum_le input.exterior input.tile q hq input.mass a.retained a.field
    a.nomination records Prod.fst _ hcard source hsite htile
  exact restricted_lintegral_le_weighted_clock (clockLaw I) (a.clockFiber (startTime q hq n j)) score _ _ hdom

end Lorentz.Transport
