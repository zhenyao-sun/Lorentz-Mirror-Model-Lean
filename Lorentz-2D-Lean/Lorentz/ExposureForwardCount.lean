module

public import Lorentz.ExposureBandCells
public import Lorentz.ExposureWeighted

@[expose] public section

namespace Lorentz.Exposure

open Classical Function
open scoped BigOperators

/-- The actual switch output chosen for a counted pair in one healthy
cell. The retained label is the label used by the weighted inverse. -/
structure EntranceForwardLabel {ι : Type*} [Fintype ι] [DecidableEq ι] {outer : Finset Vertex}
    (start : CutStub outer) (center : Vertex) (step cap : ℕ)
    (D : ClockTest ι) (clocks : ι ⊕ ι → ℝ) (centers : ι → Point) (d : ℝ)
    (shallow : Finset Vertex) (incoming : CutStub (entranceTestSquare center step))
    (pair : CutStub (entranceTestSquare center step) × CutStub (entranceTestSquare center step)) where
  changed : Finset Vertex
  output : Config
  nomination : ι → Option Vertex
  code : ℕ × EntranceLeftovers (entranceTestSquare center step)
  arriving : Dart
  changed_card : changed.card ≤ 2
  changed_subset : changed ⊆ entranceTestSquare center step
  test_square_subset : entranceTestSquare center step ⊆ outer
  changed_iff : ∀ y, y ∈ changed ↔ output y ≠ D.field y
  nomination_eq : ∀ i, nomination i =
    if i ∈ entranceClearedCenters D clocks centers (entranceInspectionLimit D clocks) d changed
      then none else D.nomination i
  code_mem : code ∈ entranceRecords (entranceLongStubs center step output) (Finset.range 9)
  output_cap : (entranceLongStubs center step output).card ≤ 2 * (cap + 4)
  label_valid : (⟨D.field, D.nomination, pair.1, pair.2⟩ :
    EntranceCountedWitness ι (entranceTestSquare center step)).ValidLabel D clocks incoming start
      (entranceActiveVertices ({D with field := output, nomination := nomination} : ClockTest ι) clocks ∅)
      output code.2
  arrival_eq : firstActiveArrival
    (entranceActiveVertices ({D with field := output, nomination := nomination} : ClockTest ι) clocks ∅)
      start output = some arriving
  arrival_cell : arriving.head ∈ entranceTestSquare center step
  shallow_reached : reachesCore start output shallow
    (entranceActiveVertices ({D with field := output, nomination := nomination} : ClockTest ι) clocks ∅)

/-- The two physical paths counted at one fixed local entrance. -/
noncomputable def countedEntrancePairs {ι : Type*} [Fintype ι] (center : Vertex) (step : ℕ)
    (D : ClockTest ι) (clocks : ι ⊕ ι → ℝ) (incoming : CutStub (entranceTestSquare center step)) :
    Finset (CutStub (entranceTestSquare center step) × CutStub (entranceTestSquare center step)) :=
  let ref (a : CutStub (entranceTestSquare center step)) :=
    ((successor D.field)^[a.exitIndex D.field] a.dart).tail.toPoint
  entranceWitnessPairs center step D clocks incoming (ref incoming) ref

/-- A simultaneous selection of actual switched outputs for all counted
pairs in the selected cells of one input atom. -/
structure EntranceForwardFamily {ι : Type*} [Fintype ι] [DecidableEq ι] {outer : Finset Vertex}
    (start : CutStub outer) (origin : Vertex) (step cap : ℕ)
    (D : ClockTest ι) (clocks : ι ⊕ ι → ℝ) (centers : ι → Point) (d : ℝ) (shallow : Finset Vertex) where
  cells : Finset Vertex
  incoming : ∀ cell : cells, CutStub (entranceTestSquare (entranceCellCenter origin step cell) step)
  selected : ∀ (cell : cells), (pair : countedEntrancePairs (entranceCellCenter origin step cell)
    step D clocks (incoming cell)) → EntranceForwardLabel start (entranceCellCenter origin step cell)
      step cap D clocks centers d shallow (incoming cell) pair

/-- One deep inactive entrance contributes actual counted witness pairs
from its healthy occupied cells. The entire collection can be selected
at once, using precisely the records and activity that enter inverse
weighting. -/
theorem reachesCore_has_counted_forward_witnesses {Ω ι : Type*}
    [Fintype ι] [DecidableEq ι] (bad : Vertex → Set Ω) (m : ℕ) {z : Ω}
    (origin : Vertex) (R step l w cap anchors routes : ℕ)
    (hstep : 4 ≤ step) (hr : 50 ≤ 8 * step) (hw : 3 * (882 + m) ≤ w)
    (hd : (l + w) * step ≤ R) (start : CutStub (square origin R))
    (D : ClockTest ι) (clocks : ι ⊕ ι → ℝ) (centers : ι → Point) (d : ℝ)
    (hz : z ∉ ⋃ n : ℕ, badConnectedCellEvent bad (entranceBandCellDomain R step) (882 + m + n))
    (hgood : ∀ cell, z ∉ bad cell →
      goodEntranceCell (entranceCellCenter origin step cell) step cap anchors routes D clocks)
    (hreach : reachesCore start D.field (square origin (R - (l+w)*step)) (entranceActiveVertices D clocks ∅))
    (hd₀ : 0 ≤ d) (hTime : D.start ≤ D.time) (hg : 0 ≤ D.threshold D.time) (hα : 0 ≤ D.alpha)
    (hclock : ∀ i, 0 ≤ clocks (.inr i))
    (hnom : ∀ i x, D.nomination i = some x → dist (centers i) x.toPoint ≤ d)
    (hmargin : 3*d + 2 + D.alpha * D.threshold D.time < (((8*step : ℕ) : ℝ) + 1/2) / 2) :
    ∃ family : EntranceForwardFamily start origin step cap D clocks centers d (square origin (R - l * step)),
      (w : ℝ) / 6 * anchors * routes ≤
        ((∑ cell : family.cells, (countedEntrancePairs (entranceCellCenter origin step cell)
          step D clocks (family.incoming cell)).card : ℕ) : ℝ) := by
  classical
  let shallow := square origin (R - l * step)
  have hshallow : shallow ⊆ square origin R := square_mono origin (Nat.sub_le _ _)
  let C (cell : Vertex) := entranceCellCenter origin step cell
  have ht : 0 < step := by omega
  obtain ⟨cells, J, hcard, hJ, hInactive, hvisits⟩ :=
    reachesCore_has_good_fixed_visits bad (entranceBandCellDomain R step) m hz origin R step l w
      ht hw hd start D.field (entranceActiveVertices D clocks ∅) hreach
      (fun _ hb ↦ entranceBandCells_subset_domain ht (by omega) start D.field hb)
  have hall (cell : cells) :
      ∃ a : CutStub (entranceTestSquare (C cell) step),
        let ref (p : CutStub (entranceTestSquare (C cell) step)) :=
          ((successor D.field)^[p.exitIndex D.field] p.dart).tail.toPoint
        let pairs := entranceWitnessPairs (C cell) step D clocks a (ref a) ref
        anchors * routes ≤ pairs.card ∧ ∀ pair : pairs,
          Nonempty (EntranceForwardLabel start (C cell) step cap D clocks centers d shallow a pair) := by
    obtain ⟨hhealthy, hcontain, houtside, n, hnJ, hvisit⟩ := hvisits cell cell.property
    have hsmall : entranceTestSquare (C cell) step ⊆ square (C cell) (8*step+1) :=
      square_mono (C cell) (by omega)
    obtain ⟨entry, a, _, _, hcount, hwitness⟩ := fixed_entrance_cell_visit_counted_witnesses
      start (C cell) step cap anchors routes D clocks centers d (hsmall.trans (hcontain.trans hshallow))
      hstep hr (entranceSquareDepth origin R) (((l : ℝ) + (w : ℝ) / 4) * step)
      (((l : ℝ) + 3 * (w : ℝ) / 4) * step) hvisit hnJ hJ
      (fun hy ↦ houtside (hsmall hy)) hInactive (hgood cell hhealthy) hd₀ hTime hg hα hclock hnom hmargin
    refine ⟨a, hcount, ?_⟩
    intro pair
    obtain ⟨changes, output, record, hc, hsub, he, hcap, hdecoded, hroute, hmarked, hcode, harrive⟩ :=
      hwitness pair pair.property
    obtain ⟨gap, hgap⟩ := hcode
    obtain ⟨arriving, harr, hcell⟩ := harrive
    let cleared := entranceClearedCenters D clocks centers (entranceInspectionLimit D clocks) d changes
    let nomination (i : ι) := if i ∈ cleared then none else D.nomination i
    exact ⟨⟨changes, output, nomination, (gap, record), arriving, hc, hsub,
      hsmall.trans (hcontain.trans hshallow), he, fun _ ↦ rfl,
      hgap, hcap, ⟨pair.property, hdecoded, hroute, hmarked⟩, harr, hcell,
      reachesCore_of_firstActiveArrival_cell start output arriving (C cell) step hshallow hcontain hcell harr⟩⟩
  choose incoming hfamily using hall
  refine ⟨⟨cells, incoming, fun cell pair ↦ Classical.choice ((hfamily cell).2 pair)⟩, ?_⟩
  dsimp only
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset cells))
    (fun cell _ ↦ (hfamily cell).1)
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe] at hsum
  have hsumR : (cells.card : ℝ) * ((anchors : ℝ) * routes) ≤
      ((∑ cell : cells, (countedEntrancePairs (C cell) step D clocks (incoming cell)).card : ℕ) : ℝ) := by
    exact_mod_cast hsum
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans hsumR

end Lorentz.Exposure
