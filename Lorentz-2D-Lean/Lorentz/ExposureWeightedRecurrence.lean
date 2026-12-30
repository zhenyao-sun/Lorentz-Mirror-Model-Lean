module

public import Lorentz.ExposureWeighted

@[expose] public section

namespace Lorentz.Exposure

open scoped ENNReal BigOperators

/-- Concrete data for the fibers of one modified start and one output
atom. A nonempty fiber is indexed by the actual cell and oriented
leftover record of its witnesses. -/
structure EntranceOutputFibers {ι : Type*} [Fintype ι] {outer : Finset Vertex}
    (D : ClockTest ι) (clocks : ι ⊕ ι → ℝ) (origin : Vertex) (step : ℕ)
    (start : CutStub outer) (sites : Finset Vertex) (tile : ι → NominationTile)
    (q : ℝ) (c : ℝ≥0∞) (cap : ℕ) (output : Config) (outNom : ι → Option Vertex) where
  active : Finset Vertex
  arriving : Dart
  cells : Finset Vertex
  arriving_eq : firstActiveArrival active start output = some arriving
  cell_contains : ∀ cell ∈ cells, arriving.head ∈ entranceTestSquare (entranceCellCenter origin step cell) step
  long_cap : ∀ cell ∈ cells, (entranceLongStubs (entranceCellCenter origin step cell) step output).card ≤ cap
  incoming : ∀ cell, Config → (ι → Option Vertex) → CutStub (entranceTestSquare (entranceCellCenter origin step cell) step)
  cleared : Config → Finset ι
  changes : Config → Finset Vertex
  witnesses : ∀ cell, (ℕ × EntranceLeftovers (entranceTestSquare (entranceCellCenter origin step cell) step)) →
    Finset (EntranceCountedWitness ι (entranceTestSquare (entranceCellCenter origin step cell) step))
  label_valid : ∀ cell code, ∀ w ∈ witnesses cell code,
    w.ValidLabel D clocks (incoming cell w.field w.nomination) start active output code.2
  pairings_and_tiles : ∀ cell code, ∀ w ∈ witnesses cell code,
    changes w.field ⊆ sites ∧ (changes w.field).card ≤ 2 ∧ (cleared w.field).card ≤ 2 ∧
      (∀ y ∉ changes w.field, w.field y = output y) ∧
      (∀ i ∉ cleared w.field, Disjoint (tile i).sites (changes w.field))
  nominations : ∀ cell code, ∀ w ∈ witnesses cell code, ∀ i,
    (i ∉ cleared w.field → w.nomination i = outNom i) ∧
    (i ∈ cleared w.field → w.nomination i ∈ insert none ((tile i).sites.image some))
  empty_output : ∀ cell code, ∀ w ∈ witnesses cell code, ∀ i ∈ cleared w.field, outNom i = none
  normalized_input : ∀ cell code, ∀ w ∈ witnesses cell code, ∀ i ∈ cleared w.field,
    (∑ x ∈ (tile i).sites, (tile i).siteMass q c w.field x) ≤ 1
  half_cap : ∀ cell code, ∀ w ∈ witnesses cell code, ∀ i ∈ cleared w.field,
    (∑ x ∈ (tile i).sites, (tile i).siteMass q c output x) ≤ 1 / 2

namespace EntranceOutputFibers

variable {ι : Type*} [Fintype ι] {outer : Finset Vertex}
  {D : ClockTest ι} {clocks : ι ⊕ ι → ℝ} {origin : Vertex} {step : ℕ}
  {start : CutStub outer} {sites : Finset Vertex} {tile : ι → NominationTile}
  {q : ℝ} {c : ℝ≥0∞} {cap : ℕ} {output : Config} {outNom : ι → Option Vertex}

/-- The source atoms are physical fields together with eligible nomination
vectors, including the empty outcomes. -/
abbrev Atom (ι : Type*) := Config × (ι → Option Vertex)

noncomputable def count
    (F : EntranceOutputFibers D clocks origin step start sites tile q c cap output outNom) (input : Atom ι) : ℕ :=
  open Classical in ∑ cell ∈ F.cells, ∑ code ∈ entranceRecords
    (entranceLongStubs (entranceCellCenter origin step cell) step output) (Finset.range 9),
    ((F.witnesses cell code).filter (fun w ↦ (w.field, w.nomination) = input)).card

noncomputable def totalWeight
    (F : EntranceOutputFibers D clocks origin step start sites tile q c cap output outNom)
    (hq : 0 < q ∧ q < 1) : ℝ≥0∞ :=
  ∑ cell ∈ F.cells, ∑ code ∈ entranceRecords
    (entranceLongStubs (entranceCellCenter origin step cell) step output) (Finset.range 9),
    ∑ w ∈ F.witnesses cell code, entranceAtomWeight q hq sites tile c w.field w.nomination

/-- The output total is bounded by the actual record count, the actual
first-arrival cell ambiguity and the actual restored nomination fibers. -/
theorem totalWeight_le [DecidableEq ι]
    (F : EntranceOutputFibers D clocks origin step start sites tile q c cap output outNom)
    (hq : 0 < q ∧ q < 1) (hstep : 0 < step) (hcap : 1 ≤ cap) :
    F.totalWeight hq ≤
      124848 * (cap : ℝ≥0∞) ^ 2 * finiteEnergy q ^ 2 * entranceAtomWeight q hq sites tile c output outNom := by
  classical
  apply entrance_actual_output_fibers_weight_le D clocks origin step hstep start F.active output F.arriving F.cells
    F.arriving_eq F.cell_contains F.incoming q hq c sites tile outNom F.cleared F.changes cap hcap F.long_cap
    F.witnesses F.label_valid _ F.nominations _ _ _
  · intro cell code ω hω
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hω
    exact F.pairings_and_tiles cell code w hw
  · intro cell code ω hω
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hω
    exact F.empty_output cell code w hw
  · intro cell code ω hω
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hω
    exact F.normalized_input cell code w hw
  · intro cell code ω hω
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hω
    exact F.half_cap cell code w hw

/-- Group the actual witness sum by source atoms; the multiplicity is the
number of labeled physical pair choices in the witness fibers. -/
theorem totalWeight_eq_counted_input_sum
    (F : EntranceOutputFibers D clocks origin step start sites tile q c cap output outNom)
    (hq : 0 < q ∧ q < 1) (inputs : Finset (Atom ι))
    (hsource : ∀ cell ∈ F.cells, ∀ code ∈ entranceRecords
      (entranceLongStubs (entranceCellCenter origin step cell) step output) (Finset.range 9),
      ∀ w ∈ F.witnesses cell code, (w.field, w.nomination) ∈ inputs) :
    F.totalWeight hq = ∑ input ∈ inputs, (F.count input : ℝ≥0∞) *
      entranceAtomWeight q hq sites tile c input.1 input.2 := by
  classical
  let mass (a : Atom ι) := entranceAtomWeight q hq sites tile c a.1 a.2
  let codes (cell : Vertex) := entranceRecords
    (entranceLongStubs (entranceCellCenter origin step cell) step output) (Finset.range 9)
  let source {cell : Vertex} (w : EntranceCountedWitness ι (entranceTestSquare (entranceCellCenter origin step cell) step)) :
      Atom ι := (w.field, w.nomination)
  have hsplit {cell : Vertex} (hc : cell ∈ F.cells) {code} (hr : code ∈ codes cell) :
      (∑ w ∈ F.witnesses cell code, mass (source w)) =
      ∑ input ∈ inputs, (((F.witnesses cell code).filter (fun w ↦ source w = input)).card : ℝ≥0∞) * mass input := by
    rw [← Finset.sum_fiberwise_of_maps_to (hsource cell hc code hr) (fun a ↦ mass (source a))]
    apply Finset.sum_congr rfl
    intro input _
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_congr rfl
    intro w hw
    exact congrArg mass (Finset.mem_filter.mp hw).2
  calc
    F.totalWeight hq = ∑ cell ∈ F.cells, ∑ code ∈ codes cell, ∑ input ∈ inputs,
        (((F.witnesses cell code).filter (fun w ↦ source w = input)).card : ℝ≥0∞) * mass input := by
      exact Finset.sum_congr rfl (fun _ hc ↦ Finset.sum_congr rfl (fun _ hr ↦ hsplit hc hr))
    _ = _ := by
      simp_rw [Finset.sum_comm (s := codes _) (t := inputs), Finset.sum_comm (s := F.cells) (t := inputs)]
      apply Finset.sum_congr rfl
      intro input _
      rw [count, Nat.cast_sum, Finset.sum_mul]
      simp_rw [Nat.cast_sum, Finset.sum_mul]
      rfl

end EntranceOutputFibers

/-- The actual finite weighted recurrence at one start. The forward count
uses the labeled physical witness fibers, and the inverse estimate is
proved from their records and nomination weights. -/
theorem entrance_finite_weighted_recurrence {ι : Type*} [Fintype ι] [DecidableEq ι]
    {outer : Finset Vertex} (D : ClockTest ι) (clocks : ι ⊕ ι → ℝ) (origin : Vertex) (step : ℕ)
    (start : CutStub outer) (sites : Finset Vertex) (tile : ι → NominationTile)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (c : ℝ≥0∞) (k w : ℕ) (hk : 0 < k) (hstep : 0 < step)
    (inputs outputs : Finset (EntranceOutputFibers.Atom ι))
    (fibers : ∀ out : outputs, EntranceOutputFibers D clocks origin step start sites tile q c k out.val.1 out.val.2)
    (hsource : ∀ (out : outputs) cell, cell ∈ (fibers out).cells → ∀ code ∈ entranceRecords
      (entranceLongStubs (entranceCellCenter origin step cell) step out.val.1) (Finset.range 9),
      ∀ x ∈ (fibers out).witnesses cell code, (x.field, x.nomination) ∈ inputs)
    (hForward : ∀ input ∈ inputs, w * k ^ 2 ≤ ∑ out : outputs, (fibers out).count input) :
    (w : ℝ≥0∞) * (∑ input ∈ inputs, entranceAtomWeight q hq sites tile c input.1 input.2) ≤
      124848 * finiteEnergy q ^ 2 *
        ∑ out ∈ outputs, entranceAtomWeight q hq sites tile c out.1 out.2 := by
  classical
  let mass (a : EntranceOutputFibers.Atom ι) := entranceAtomWeight q hq sites tile c a.1 a.2
  have hUpper : (∑ out : outputs, (fibers out).totalWeight hq) ≤
      124848 * (k : ℝ≥0∞) ^ 2 * finiteEnergy q ^ 2 * ∑ out ∈ outputs, mass out := by
    rw [Finset.mul_sum, ← Finset.sum_attach outputs
      (fun out ↦ 124848 * (k : ℝ≥0∞)^2 * finiteEnergy q^2 * mass out)]
    exact Finset.sum_le_sum (fun out _ ↦ (fibers out).totalWeight_le hq hstep hk)
  have hLower : (w : ℝ≥0∞) * (k : ℝ≥0∞)^2 * (∑ i ∈ inputs, mass i) ≤
      ∑ out : outputs, (fibers out).totalWeight hq := by
    simp_rw [EntranceOutputFibers.totalWeight_eq_counted_input_sum _ hq inputs (hsource _)]
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro input hi
    rw [← Finset.sum_mul]
    gcongr
    exact_mod_cast hForward input hi
  have hk₀ : (k : ℝ≥0∞)^2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hk.ne')
  have hkTop : (k : ℝ≥0∞)^2 ≠ ∞ := ENNReal.pow_ne_top (by simp)
  apply (ENNReal.mul_le_mul_iff_right hk₀ hkTop).mp
  simpa only [mass, mul_assoc, mul_left_comm, mul_comm] using hLower.trans hUpper

end Lorentz.Exposure
