module

public import Lorentz.Transport.ContactClockRecord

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

/-- A fixed inverse clock test on the exact output atom. The arbitrary
argument is unused by the test. Its observations use the actual clocks. -/
noncomputable def completedContactTest (b : Atom) (s : ℝ) : ClockTest I :=
  chosenContactClockTest input s (b.chart (fun _ ↦ 0))

theorem completedContactTest_eq (b : Atom) (s : ℝ) (t : I ⊕ I → ℝ) :
    completedContactTest b s = chosenContactClockTest input s (b.chart t) := rfl

/-- The recorded physical circuit supplies the common geometric
support of its translated-coordinate recovery. -/
noncomputable def recordedCircuit (b : Atom) (z : Record b) : Finset Vertex :=
  ((circuitTrace z.1.old z.2).map Dart.head).toFinset

theorem recordedCircuit_diam_le (b : Atom) (z : Record b)
    (hb : circuitInBin (circuitTrace z.1.old z.2) v) (y w : Vertex)
    (hy : y ∈ recordedCircuit b z) (hw : w ∈ recordedCircuit b z) :
    dist y.toPoint w.toPoint ≤ 2 * (2 : ℝ)^v := by
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
  have hE : e.head.toPoint ∈ TraceSegment.trimmedPoints (circuitTrace z.1.old z.2) 0 1 := by
    simpa [Dart.point] using point_mem_trimmedWhole he (t := 1) (by norm_num)
  have hF : f.head.toPoint ∈ TraceSegment.trimmedPoints (circuitTrace z.1.old z.2) 0 1 := by
    simpa [Dart.point] using point_mem_trimmedWhole hf (t := 1) (by norm_num)
  have hd := (supdist_le_euclidean _ _).trans (hb.2 _ hE _ hF).le
  simpa only [pow_succ'] using hd

set_option maxHeartbeats 750000 in
/-- At one physical mark, translated lanes pay only the number of
restored contacts. The actual small-circuit certificate recovers the
translated index across all lanes of one restored circuit. -/
theorem transportedShiftLanes_le (F : Finset Lane) (hv : 530 ≤ v) (hin : cut ⊆ input.sites)
    (s : ℝ) (hs : startTime q hq n j ≤ s) (hM : 0 < moderate q hq n j) (count : ℕ)
    (b : Atom) (unit : Fin 256) (records : Finset (Record b)) (K : ℕ) (hcard : records.card ≤ K)
    (hRecord : ∀ z ∈ records, admissibleRestoredContact b z.1 ∧ circuitInBin (circuitTrace z.1.old z.2) v)
    (hF : ∀ x ∈ F, ∃ z ∈ records, ∃ i,
      x.transportKey hv hin = TransportKey.ofRecord b z unit (.shift i) none)
    (hTile : ∀ i x, b.nomination i = some x → dist (chosenContactCenter input i) x.toPoint ≤ mesh q hq n j)
    (hCert : ∀ x ∈ F, ∀ t, (∀ i, 0 ≤ t (.inr i)) →
      t ∈ x.sourceEvent hv s count (smallInsertionBin q hq n j s v) → LaneEditCertificate x hv hin s t)
    (fallback : I) :
    (∑ x ∈ F, x.transportedClockLaw hv s count (smallInsertionBin q hq n j s v)) ≤
      ((K : ℝ≥0∞) * (finiteEnergy q * (32 : ℝ≥0∞)^4000)) •
        (insertionAtomWeight input.exterior input.tile q input.mass b.retained b.field b.nomination • clockLaw I) := by
  classical
  let small := smallInsertionBin q hq n j s v
  let D := completedContactTest b s
  let mk (p : (Record b) × I) := TransportKey.ofRecord b p.1 unit (.shift p.2) none
  let B := records ×ˢ (Finset.univ : Finset I)
  let E (z : records) (i : I) := sourceForKey F hv hin s count small (mk (z.val,i))
  have hKey (x : Lane) (hx : x ∈ F) : x.transportKey hv hin ∈ B.image mk := by
    obtain ⟨z,hz,i,he⟩ := hF x hx
    exact Finset.mem_image.mpr ⟨(z,i),Finset.mem_product.mpr ⟨hz,Finset.mem_univ i⟩,he.symm⟩
  have hMk : Function.Injective mk := by
    intro z w he
    have he' : (z.1,InsertionAtomAction.shift z.2,(none : Option Vertex)) =
        (w.1,InsertionAtomAction.shift w.2,none) :=
      TransportKey.ofRecord_injective b unit he
    have hRecord : z.1 = w.1 := congrArg (fun p : (Record b) × InsertionAtomAction I × Option Vertex ↦ p.1) he'
    exact Prod.ext hRecord (InsertionAtomAction.shift.inj (congrArg (fun p ↦ p.2.1) he'))
  have hSource (z : records) (i : I) (t : I ⊕ I → ℝ) (ht : t ∈ E z i) :
      let O := ({D with field := fill input.sites input.exterior b.field} : ClockTest I).observe (insertionClockShift i t)
      i ∈ O.active ∧ (∃ x ∈ recordedCircuit b z.val, D.nomination i = some x) ∧
      ∀ l ∈ O.active, l ≠ i → (∃ y ∈ recordedCircuit b z.val, D.nomination l = some y) →
        2 * mesh q hq n j + 2 * (2 : ℝ)^v ≤ D.threshold D.time * Real.exp (-O.mark i) ∨
          2 * mesh q hq n j + 2 * (2 : ℝ)^v ≤ D.threshold D.time * Real.exp (-O.mark l) := by
    intro O
    obtain ⟨hN,x,hx,hxKey,hTx⟩ := (mem_sourceForKey_iff F hv hin s count small (mk (z.val,i)) t).mp ht
    have he : x.2.2.2.1 = .shift i := congrArg TransportKey.edit hxKey
    have hOut : x.outputAtom hv hin = b := congrArg TransportKey.output hxKey
    have hOld : fill input.sites input.exterior x.1.source.field = z.val.1.old := congrArg TransportKey.oldField hxKey
    have hTag : x.1.tag = z.val.2 := congrArg TransportKey.tag hxKey
    have hC := (hCert x hx t hN hTx).shift i he
    change _ at hC
    dsimp only at hC
    rw [hOut,hOld,hTag] at hC
    obtain ⟨hi,⟨f,hf,hNom⟩,hPeer⟩ := hC
    refine ⟨hi,⟨f.head,List.mem_toFinset.mpr (List.mem_map_of_mem hf),hNom⟩,?_⟩
    intro l hl hli hNomL
    obtain ⟨y,hy,hLy⟩ := hNomL
    obtain ⟨e,he,hey⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
    exact Or.inr (hPeer l hl hli ⟨e,he,by rw [hey]; exact hLy⟩)
  have hDom := shiftedContactClockLaw_sum_le input.exterior input.tile q hq input.mass b.retained b.field D
    (chosenContactCenter input) (chosenCenterDistance_eq_dist input.anchor) hs (proximity_mono q hq n hM)
    (proximity_nonneg q hq n hM s) (alpha_nonneg q hq n j) (mesh q hq n j) (2 * (2 : ℝ)^v) fallback hTile
    records Prod.fst K hcard (fun z ↦ recordedCircuit b z.val) E
    (fun z ↦ (hRecord z.val z.property).1.1) (fun z ↦ (hRecord z.val z.property).1.2)
    (fun z y hy w hw ↦ recordedCircuit_diam_le b z.val (hRecord z.val z.property).2 y w hy hw) hSource
  rw [transportedClockLaw_sum_keys F hv hin s hs hM count small (B.image mk) hKey,
    Finset.sum_image (fun _ _ _ _ he ↦ hMk he)]
  refine le_trans (Eq.le ?_) hDom
  rw [show B = records ×ˢ (Finset.univ : Finset I) from rfl,Finset.sum_product]
  rw [← Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro z _
  unfold shiftedContactClockLaw
  rw [Measure.sum_fintype]
  rfl

end Lorentz.Transport.ContactSourceLane
