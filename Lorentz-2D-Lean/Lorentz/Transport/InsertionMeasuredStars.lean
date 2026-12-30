module

public import Lorentz.Transport.InsertionPhysicalMeasure
public import Lorentz.Transport.ContactMultiplicity

@[expose] public section

namespace Lorentz.Transport

open Exposure Network.PhysicalEnergy ScaleParameterBudget MeasureTheory
open scoped Classical ENNReal

variable {q : ℝ} {hq : 0 < q ∧ q < 1} {n : ℕ → ℕ} {j : ℕ}

local notation "I" => Center q hq n j

/-- The pointwise output score at a marked physical active head on an
actual clock chart of the completed insertion field. -/
noncomputable def chosenInsertionAtomStar (input : EnergyInput q hq n j) (s : ℝ)
    (a : InsertionLawAtom input.tile input.sites) (y : Vertex) (t : I ⊕ I → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (physicalRegionalStar (energyGeometry q hq n input.anchor j) input.exterior {y}
    (chosenInsertionAtomSample input s a t))

private theorem restoredContacts_card_le_transportPassage (r v : ℕ) (hv : 530 ≤ v)
    (output : Config) (y : Vertex) (records : Finset (RestoredContact output))
    (hrecords : ∀ z ∈ records, z.old ∈ transportPassageCandidates r v output y) :
    records.card ≤ 256 * (transportLineBound * 8) :=
  (Finset.card_le_card_of_injOn RestoredContact.old hrecords RestoredContact.old_injective.injOn).trans
    (transportPassageCandidates_card_le r v hv output y)

theorem restricted_lintegral_le_weighted_clock
    (base : Measure (I ⊕ I → ℝ)) (fiber : Set (I ⊕ I → ℝ))
    (score : (I ⊕ I → ℝ) → ℝ≥0∞) (weight C : ℝ≥0∞) {μ : Measure (I ⊕ I → ℝ)}
    (hμ : μ ≤ C • (weight • base)) :
    (∫⁻ t in fiber, score t ∂μ) ≤ C * weight * (∫⁻ t in fiber, score t ∂base) := by
  apply (lintegral_mono' (Measure.restrict_mono_measure hμ _) le_rfl).trans_eq
  rw [Measure.restrict_smul,Measure.restrict_smul,lintegral_smul_measure,lintegral_smul_measure,
    smul_eq_mul,smul_eq_mul,mul_assoc]

/-- Charge the actual translated-clock input measures to the marked
head on their own output atom. The multiplicity is obtained from
the physical inverse, without counting translated coordinates. -/
theorem shiftedChosenInsertionAtom_star_le
    (input : EnergyInput q hq n j) (s : ℝ) (a : InsertionLawAtom input.tile input.sites)
    (r v : ℕ) (hv : 530 ≤ v) (y : Vertex)
    (D : ClockTest I) (hDN : D.nomination = a.nomination)
    (center : I → Point) (hDist : D.distance = fun i k ↦ dist (center i) (center k))
    (hs : D.start ≤ D.time) (hmon : Monotone D.threshold) (hg : 0 ≤ D.threshold D.time)
    (hα : 0 ≤ D.alpha) (radius diam : ℝ) (fallback : I)
    (hnear : ∀ i x, D.nomination i = some x → dist (center i) x.toPoint ≤ radius)
    (records : Finset (RestoredContact (fill input.sites input.exterior a.field)))
    (hrecords : ∀ z ∈ records, z.old ∈ transportPassageCandidates r v (fill input.sites input.exterior a.field) y)
    (circuit : records → Finset Vertex) (source : records → I → Set (I ⊕ I → ℝ))
    (hsite : ∀ z : records, z.val.site ∈ input.sites)
    (htile : ∀ (z : records) i, i ∈ a.retained → z.val.site ∉ (input.tile i).sites)
    (hdiam : ∀ z : records, ∀ x ∈ circuit z, ∀ w ∈ circuit z, dist x.toPoint w.toPoint ≤ diam)
    (hsource : ∀ (z : records) i t, t ∈ source z i →
      let O := ({D with field := fill input.sites input.exterior a.field} : ClockTest I).observe (insertionClockShift i t)
      i ∈ O.active ∧ (∃ x ∈ circuit z, D.nomination i = some x) ∧
      ∀ l ∈ O.active, l ≠ i → (∃ y ∈ circuit z, D.nomination l = some y) →
        2 * radius + diam ≤ D.threshold D.time * Real.exp (-O.mark i) ∨
        2 * radius + diam ≤ D.threshold D.time * Real.exp (-O.mark l)) :
    let law := ∑ z : records,
      shiftedContactClockLaw input.exterior input.tile q input.mass a.retained a.field a.nomination z.val (source z)
    (∫⁻ t in a.clockFiber (startTime q hq n j), chosenInsertionAtomStar input s a y t ∂law) ≤
      ((256 * (transportLineBound * 8) : ℕ) : ℝ≥0∞) * (finiteEnergy q * (32 : ℝ≥0∞)^4000) *
      insertionAtomWeight input.exterior input.tile q input.mass a.retained a.field a.nomination *
        ∫⁻ t in a.clockFiber (startTime q hq n j), chosenInsertionAtomStar input s a y t ∂clockLaw I := by
  intro law
  have hcard := restoredContacts_card_le_transportPassage r v hv _ y records hrecords
  have hdom := shiftedContactClockLaw_sum_le input.exterior input.tile q hq input.mass a.retained a.field
    D center hDist hs hmon hg hα radius diam fallback hnear records id _ hcard circuit source hsite htile hdiam hsource
  rw [hDN] at hdom
  exact restricted_lintegral_le_weighted_clock (clockLaw I) (a.clockFiber (startTime q hq n j))
    (chosenInsertionAtomStar input s a y) _ _ hdom

/-- Charge the actual cleared-nomination input measures to the marked
head on their own output atom. The cleared coordinate and its previous
value have already been absorbed in the branch measure bound. -/
theorem clearedChosenInsertionAtom_star_le
    (input : EnergyInput q hq n j) (s : ℝ) (a : InsertionLawAtom input.tile input.sites)
    (r v : ℕ) (hv : 530 ≤ v) (y : Vertex)
    (D : ClockTest I) (hDN : D.nomination = a.nomination)
    (center : I → Point) (hDist : D.distance = fun i k ↦ dist (center i) (center k))
    (hs : D.start ≤ D.time) (radius : ℝ)
    (records : Finset (RestoredContact (fill input.sites input.exterior a.field)))
    (hrecords : ∀ z ∈ records, z.old ∈ transportPassageCandidates r v (fill input.sites input.exterior a.field) y)
    (cleared : records → Finset a.retained)
    (restored : (z : records) → cleared z → Finset (Option Vertex))
    (source : (z : records) → cleared z → Option Vertex → Set (I ⊕ I → ℝ))
    (hsite : ∀ z : records, z.val.site ∈ input.sites)
    (htile : ∀ (z : records) i, i ∈ a.retained → z.val.site ∉ (input.tile i).sites)
    (hnom : ∀ (z : records) (i : cleared z), D.nomination i.val.val = none)
    (hsub : ∀ (z : records) (i : cleared z), restored z i ⊆ insert none ((input.tile i.val.val).sites.image some))
    (hold : ∀ (z : records) (i : cleared z), (∑ y ∈ (input.tile i.val.val).sites,
      (input.tile i.val.val).siteMass q input.mass z.val.old y) ≤ 1)
    (hnew : ∀ (z : records) (i : cleared z), (∑ y ∈ (input.tile i.val.val).sites,
      (input.tile i.val.val).siteMass q input.mass (fill input.sites input.exterior a.field) y) ≤ 1/2)
    (hsource : ∀ z i k t, t ∈ source z i k →
      Eligible (fun l ↦ t (.inl l)) D.distance D.threshold (fun l ↦ t (.inr l)) D.start D.time i.val.val ∧
      dist (center i.val.val) z.val.site.toPoint ≤ radius ∧
      2 * radius ≤ D.threshold D.time * Real.exp (-t (.inr i.val.val))) :
    let law := ∑ z : records, clearedContactClockLaw input.exterior input.tile q input.mass a.retained
      a.field a.nomination z.val (cleared z) (restored z) (source z)
    (∫⁻ t in a.clockFiber (startTime q hq n j), chosenInsertionAtomStar input s a y t ∂law) ≤
      ((256 * (transportLineBound * 8) : ℕ) : ℝ≥0∞) * (2 * finiteEnergy q) *
      insertionAtomWeight input.exterior input.tile q input.mass a.retained a.field a.nomination *
        ∫⁻ t in a.clockFiber (startTime q hq n j), chosenInsertionAtomStar input s a y t ∂clockLaw I := by
  letI : MeasurableSpace (Option I) := ⊤
  letI : MeasurableSingletonClass (Option I) := ⟨fun _ ↦ trivial⟩
  intro law
  have hcard := restoredContacts_card_le_transportPassage r v hv _ y records hrecords
  have hdom := clearedContactClockLaw_sum_le input.exterior input.tile q hq input.mass a.retained a.field
    D center hDist hs radius records id _ hcard cleared restored source hsite htile hnom hsub hold hnew hsource
  rw [hDN] at hdom
  exact restricted_lintegral_le_weighted_clock (clockLaw I) (a.clockFiber (startTime q hq n j))
    (chosenInsertionAtomStar input s a y) _ _ hdom

end Lorentz.Transport
