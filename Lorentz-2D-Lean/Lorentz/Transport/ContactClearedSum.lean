module

public import Lorentz.Transport.ContactShiftedSum

@[expose] public section

namespace Lorentz.Transport.ContactSourceLane

open Exposure Geometry MeasureTheory ScaleParameterBudget Surgery
open scoped Classical ENNReal

variable {q : ℝ} {hq : 0 < q ∧ q < 1} {n : ℕ → ℕ} {j : ℕ}
variable {input : EnergyInput q hq n j} {code : Dart ↪ ℕ} {v : ℕ} {hanchor : input.anchor = 0}

local notation "I" => Center q hq n j
local notation "Lane" => ContactSourceLane input code v hanchor
local notation "cut" => square input.anchor (energyRadius n j)
local notation "Atom" => InsertionLawAtom input.tile input.sites
local notation "Record" b => OutputContactRecord input b

/-- A clear can remove only the nomination of a retained center
which has no nominee in the completed atom. -/
noncomputable def clearedCenters (b : Atom) : Finset b.retained :=
  b.retained.attach.filter fun i ↦ b.nomination i.val = none

/-- The removed value is either empty or the location of an old
nominee in that center's actual nomination tile. -/
noncomputable def restoredNominees (i : I) : Finset (Option Vertex) :=
  insert none ((input.tile i).sites.image some)

theorem nomination_mem_restoredNominees (a : Atom) (i : I) :
    a.nomination i ∈ restoredNominees (input := input) i := by
  unfold InsertionLawAtom.nomination
  cases h : a.nominee i with
  | none => exact Finset.mem_insert_self _ _
  | some x => exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨x.val,x.property,rfl⟩)

set_option maxHeartbeats 750000 in
/-- At one fixed physical mark, all cleared centers and all removed
values at a restored contact are paid by one use of the measured
clear comparison. The actual source branch is used in each summand. -/
theorem transportedClearedLanes_le (F : Finset Lane) (hv : 530 ≤ v) (hin : cut ⊆ input.sites)
    (s : ℝ) (hs : startTime q hq n j ≤ s) (hM : 0 < moderate q hq n j) (count : ℕ)
    (b : Atom) (unit : Fin 256) (records : Finset (Record b)) (K : ℕ) (hcard : records.card ≤ K)
    (hRecord : ∀ z ∈ records, admissibleRestoredContact b z.1)
    (hF : ∀ x ∈ F, ∃ z ∈ records, ∃ i : clearedCenters b, ∃ oldNom ∈ restoredNominees (input := input) i.val.val,
      x.transportKey hv hin = TransportKey.ofRecord b z unit (.clear i.val.val) oldNom)
    (hCap : ∀ ω i, (∑ y ∈ (input.tile i).sites, (input.tile i).siteMass q input.mass ω y) ≤ 1/2)
    (hCert : ∀ x ∈ F, ∀ t, (∀ i, 0 ≤ t (.inr i)) →
      t ∈ x.sourceEvent hv s count (smallInsertionBin q hq n j s v) → LaneEditCertificate x hv hin s t) :
    (∑ x ∈ F, x.transportedClockLaw hv s count (smallInsertionBin q hq n j s v)) ≤
      ((K : ℝ≥0∞) * (2 * finiteEnergy q)) •
        (insertionAtomWeight input.exterior input.tile q input.mass b.retained b.field b.nomination • clockLaw I) := by
  classical
  let small := smallInsertionBin q hq n j s v
  let D := completedContactTest b s
  let radius := alpha q hq n j * proximity q hq n j s + mesh q hq n j
  let C := clearedCenters b
  let A := (Finset.univ : Finset C).sigma (fun i ↦ restoredNominees (input := input) i.val.val)
  let B := records ×ˢ A
  let mk (p : (Record b) × (Σ _i : C, Option Vertex)) :=
    TransportKey.ofRecord b p.1 unit (.clear p.2.1.val.val) p.2.2
  let E (z : records) (i : C) (o : Option Vertex) := sourceForKey F hv hin s count small (mk (z.val,⟨i,o⟩))
  have hKey (x : Lane) (hx : x ∈ F) : x.transportKey hv hin ∈ B.image mk := by
    obtain ⟨z,hz,i,o,ho,he⟩ := hF x hx
    exact Finset.mem_image.mpr ⟨(z,⟨i,o⟩),Finset.mem_product.mpr ⟨hz,Finset.mem_sigma.mpr ⟨Finset.mem_univ i,ho⟩⟩,he.symm⟩
  have hMk : Function.Injective mk := by
    intro z w he
    have he' : (z.1,InsertionAtomAction.clear z.2.1.val.val,z.2.2) =
        (w.1,InsertionAtomAction.clear w.2.1.val.val,w.2.2) :=
      TransportKey.ofRecord_injective b unit he
    have hz : z.2.1 = w.2.1 := Subtype.ext (Subtype.ext (InsertionAtomAction.clear.inj (congrArg (fun p ↦ p.2.1) he')))
    have hzRecord : z.1 = w.1 := congrArg (fun p : (Record b) × InsertionAtomAction I × Option Vertex ↦ p.1) he'
    refine Prod.ext hzRecord (Sigma.ext hz ?_)
    exact heq_of_eq (congrArg (fun p ↦ p.2.2) he')
  have hSource (z : records) (i : C) (o : Option Vertex) (t : I ⊕ I → ℝ) (ht : t ∈ E z i o) :
      Eligible (fun l ↦ t (.inl l)) D.distance D.threshold (fun l ↦ t (.inr l)) D.start D.time i.val.val ∧
      dist (chosenContactCenter input i.val.val) z.val.1.site.toPoint ≤ radius ∧
      2 * radius ≤ D.threshold D.time * Real.exp (-t (.inr i.val.val)) := by
    obtain ⟨hN,x,hx,hxKey,hTx⟩ := (mem_sourceForKey_iff F hv hin s count small (mk (z.val,⟨i,o⟩)) t).mp ht
    have he : x.2.2.2.1 = .clear i.val.val := congrArg TransportKey.edit hxKey
    have hOut : x.outputAtom hv hin = b := congrArg TransportKey.output hxKey
    have hW : (x.site hv hin).val = z.val.1.site := congrArg TransportKey.site hxKey
    have hC := (hCert x hx t hN hTx).clear i.val.val he
    dsimp only at hC
    rw [hOut,hW] at hC
    exact hC.2.2
  letI : MeasurableSpace (Option I) := ⊤
  letI : MeasurableSingletonClass (Option I) := ⟨fun _ ↦ trivial⟩
  have hDom := clearedContactClockLaw_sum_le input.exterior input.tile q hq input.mass b.retained b.field D
    (chosenContactCenter input) (chosenCenterDistance_eq_dist input.anchor) hs radius
    records Prod.fst K hcard (fun _ ↦ C) (fun _ i ↦ restoredNominees (input := input) i.val.val) E
    (fun z ↦ (hRecord z.val z.property).1) (fun z ↦ (hRecord z.val z.property).2)
    (fun _ i ↦ (Finset.mem_filter.mp i.property).2) (fun _ _ ↦ le_rfl)
    (fun z i ↦ (hCap z.val.1.old i.val.val).trans (by norm_num))
    (fun _ i ↦ hCap _ i.val.val) hSource
  rw [transportedClockLaw_sum_keys F hv hin s hs hM count small (B.image mk) hKey,
    Finset.sum_image (fun _ _ _ _ he ↦ hMk he)]
  refine le_trans (Eq.le ?_) hDom
  rw [show B = records ×ˢ A from rfl,Finset.sum_product,← Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro z _
  unfold clearedContactClockLaw
  rw [Measure.sum_fintype,show A = (Finset.univ : Finset C).sigma (fun i ↦ restoredNominees (input := input) i.val.val) from rfl,
    Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro o _
  change Measure.map id _ = _
  rw [Measure.map_id]
  unfold mk
  rw [TransportKey.ofRecord_sourceWeight_clear]
  congr 3
  funext l
  by_cases he : l = i.val.val
  · subst l
    simp only [Function.update_self]
  · unfold Function.update
    simp only [dite_eq_right he]
    rfl

end Lorentz.Transport.ContactSourceLane
