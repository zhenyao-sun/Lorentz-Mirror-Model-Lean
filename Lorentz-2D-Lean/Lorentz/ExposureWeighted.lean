module

public import Lorentz.ExposureGapContact
public import Lorentz.ExposureLaw

@[expose] public section

namespace Lorentz.Exposure

open scoped ENNReal BigOperators
open MeasureTheory

/-- The physical and nomination factors in a finite exposure atom with
clock data held fixed. -/
noncomputable def entranceAtomWeight {ι : Type*} [Fintype ι]
    (q : ℝ) (hq : 0 < q ∧ q < 1) (sites : Finset Vertex) (tile : ι → NominationTile)
    (c : ℝ≥0∞) (ω : Config) (nom : ι → Option Vertex) : ℝ≥0∞ :=
  iidLaw q hq (patternCylinder sites ω) * ∏ i, (tile i).mass q c ω (nom i)

/-- The set of changed pairings is determined by the two fields whenever
all changes are genuine and lie inside the finite physical window. -/
theorem entrance_changes_eq_of_fields (sites changes : Finset Vertex) (old output : Config)
    (hsub : changes ⊆ sites) (hchanges : ∀ y, y ∈ changes ↔ output y ≠ old y) :
    changes = (open Classical in sites.filter (fun y ↦ output y ≠ old y)) := by
  classical
  ext y
  rw [Finset.mem_filter]
  exact ⟨fun h ↦ ⟨hsub h, (hchanges y).mp h⟩, fun h ↦ (hchanges y).mpr h.2⟩

/-- Sum the input atoms of a restored physical field over its actual
nomination antecedents. Their restriction to the cleared centers is
injective because every other nomination is fixed by the output. -/
theorem entrance_nomination_fiber_weight_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ℝ) (hq : 0 < q ∧ q < 1) (c : ℝ≥0∞) (old new : Config)
    (sites changes : Finset Vertex) (cleared : Finset ι) (tile : ι → NominationTile)
    (outNom : ι → Option Vertex) (oldNoms : Finset (ι → Option Vertex))
    (hchanges : changes ⊆ sites) (hc : changes.card ≤ 2) (hn : cleared.card ≤ 2)
    (hagree : ∀ x ∉ changes, old x = new x)
    (hkeep : ∀ i ∉ cleared, Disjoint (tile i).sites changes)
    (houtput : ∀ i ∈ cleared, outNom i = none)
    (hnom : ∀ f ∈ oldNoms, ∀ i, (i ∉ cleared → f i = outNom i) ∧
      (i ∈ cleared → f i ∈ insert none ((tile i).sites.image some)))
    (hold : ∀ i ∈ cleared, (∑ x ∈ (tile i).sites, (tile i).siteMass q c old x) ≤ 1)
    (hnew : ∀ i ∈ cleared, (∑ x ∈ (tile i).sites, (tile i).siteMass q c new x) ≤ 1 / 2) :
    (∑ f ∈ oldNoms, entranceAtomWeight q hq sites tile c old f) ≤
      4 * finiteEnergy q ^ 2 * entranceAtomWeight q hq sites tile c new outNom := by
  classical
  let choices (i : ι) := insert none ((tile i).sites.image some)
  let restrict (f : ι → Option Vertex) : cleared → Option Vertex := fun i ↦ f i
  let mass (i : cleared) (n : Option Vertex) := (tile i).mass q c old n
  let outside := ∏ i ∈ Finset.univ \ cleared, (tile i).mass q c old (outNom i)
  let phys := iidLaw q hq (patternCylinder sites old)
  have hinj : Set.InjOn restrict (↑oldNoms : Set (ι → Option Vertex)) := by
    intro f hf g hg he
    funext i
    by_cases hi : i ∈ cleared
    · exact congrFun he ⟨i, hi⟩
    · exact ((hnom f hf i).1 hi).trans (((hnom g hg i).1 hi).symm)
  have hsub : oldNoms.image restrict ⊆ Fintype.piFinset (fun i : cleared ↦ choices i) := by
    intro z hz
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hz
    exact Fintype.mem_piFinset.mpr (fun i ↦ (hnom f hf i).2 i.property)
  have hfactor (f : ι → Option Vertex) (hf : f ∈ oldNoms) :
      entranceAtomWeight q hq sites tile c old f = phys * outside * ∏ i : cleared, mass i (restrict f i) := by
    have hpart : (Finset.univ \ cleared) ∪ cleared = (Finset.univ : Finset ι) :=
      Finset.sdiff_union_of_subset (Finset.subset_univ _)
    have hout : (∏ i ∈ Finset.univ \ cleared, (tile i).mass q c old (f i)) = outside := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [((hnom f hf i).1 (Finset.mem_sdiff.mp hi).2)]
    unfold entranceAtomWeight
    rw [← hpart, Finset.prod_union disjoint_sdiff_self_left, hout, ← mul_assoc]
    congr 1
    exact (Finset.prod_attach cleared (fun i ↦ (tile i).mass q c old (f i))).symm
  have hsum : (∑ f ∈ oldNoms, ∏ i : cleared, mass i (restrict f i)) ≤
      ∏ i ∈ cleared, ∑ z ∈ choices i, (tile i).mass q c old z := by
    calc
      _ = ∑ z ∈ oldNoms.image restrict, ∏ i : cleared, mass i (z i) :=
        (Finset.sum_image (f := fun z : cleared → Option Vertex ↦ ∏ i : cleared, mass i (z i)) hinj).symm
      _ ≤ ∑ z ∈ Fintype.piFinset (fun i : cleared ↦ choices i), ∏ i : cleared, mass i (z i) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ zero_le)
      _ = _ := by
        rw [← Finset.prod_univ_sum]
        exact Finset.prod_attach cleared (fun i ↦ ∑ z ∈ choices i, (tile i).mass q c old z)
  have hfiber : (∑ f ∈ oldNoms, entranceAtomWeight q hq sites tile c old f) ≤
      phys * outside * ∏ i ∈ cleared, ∑ z ∈ choices i, (tile i).mass q c old z := by
    refine (Finset.sum_congr rfl hfactor).le.trans ?_
    rw [← Finset.mul_sum]
    gcongr
  refine hfiber.trans ((entrance_restored_weight_le q hq c old new sites changes cleared tile outNom choices
    hchanges hc hn hagree hkeep (fun _ _ ↦ le_rfl) hold hnew).trans_eq ?_)
  unfold entranceAtomWeight
  congr 2
  apply Finset.prod_congr rfl
  intro i hi
  by_cases h : i ∈ cleared
  · simp [h, houtput i h]
  · simp [h]

/-- One counted choice of two physical paths in a fixed cell, together
with the full input atom whose weight is charged. -/
structure EntranceCountedWitness (ι : Type*) (inside : Finset Vertex) where
  field : Config
  nomination : ι → Option Vertex
  marked : CutStub inside
  route : CutStub inside

private theorem entrance_touch_of_terminal_site {inside : Finset Vertex} (a : CutStub inside)
    (ω : Config) {x : Vertex} (h : x ∈ Surgery.terminalSites a ω) :
    ArmCollisionSums.touches x (a.trace ω) := by
  obtain ⟨e, he, hh⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
  exact ⟨e, List.mem_of_mem_dropLast he, Or.inl hh⟩

/-- Membership in the actual pair list together with a decoded marked
contact supplies the complete label for inverse counting. -/
def EntranceCountedWitness.ValidLabel {ι : Type*} [Fintype ι]
    {outer : Finset Vertex} {center : Vertex} {step : ℕ}
    (w : EntranceCountedWitness ι (entranceTestSquare center step))
    (D : ClockTest ι) (clocks : ι ⊕ ι → ℝ)
    (incoming : CutStub (entranceTestSquare center step)) (start : CutStub outer)
    (active : Finset Vertex) (output : Config) (record : EntranceLeftovers (entranceTestSquare center step)) : Prop :=
  let test : ClockTest ι := {D with field := w.field, nomination := w.nomination}
  let ref (a : CutStub (entranceTestSquare center step)) :=
    ((successor w.field)^[a.exitIndex w.field] a.dart).tail.toPoint
  (w.marked, w.route) ∈ entranceWitnessPairs center step test clocks incoming (ref incoming) ref ∧
    w.field ∈ entranceDecodedFields active start output record ∧
    (w.route = record.route ∨ w.route = LocalCounts.otherEnd record.route w.field) ∧
    ∃ hit, entranceMarkedContact active start w.field output record = some hit ∧
      hit.site ∈ Surgery.terminalSites w.route w.field ∧
      hit.site ∈ Surgery.terminalSites w.marked w.field

/-- An output record and a restored input atom have at most one of the
actual counted pairs. The marked contact is read from the modified first
arrival, so it does not add an extra witness choice. -/
theorem EntranceCountedWitness.eq_of_validLabel {ι : Type*} [Fintype ι]
    {outer : Finset Vertex} {center : Vertex} {step : ℕ}
    (D : ClockTest ι) (clocks : ι ⊕ ι → ℝ)
    (incoming : CutStub (entranceTestSquare center step)) (start : CutStub outer)
    (active : Finset Vertex) (output : Config) (record : EntranceLeftovers (entranceTestSquare center step))
    {w v : EntranceCountedWitness ι (entranceTestSquare center step)}
    (hw : w.ValidLabel D clocks incoming start active output record)
    (hv : v.ValidLabel D clocks incoming start active output record)
    (hfield : w.field = v.field) (hnom : w.nomination = v.nomination) : w = v := by
  obtain ⟨ω, f, b, q⟩ := w
  obtain ⟨ω', f', b', q'⟩ := v
  dsimp only at hfield hnom
  subst ω'
  subst f'
  obtain ⟨hp, _, hr, hit, hread, hqt, hbt⟩ := hw
  obtain ⟨hp', _, hr', hit', hread', _, hbt'⟩ := hv
  have hh : hit = hit' := Option.some.inj (hread.symm.trans hread')
  subst hit'
  have hinside : hit.site ∈ entranceTestSquare center step := by
    rw [terminalSites_eq_readSites] at hqt
    exact q.readSites_subset ω hqt
  have he := entranceWitnessPairs_eq_of_decoded_route_contact center step
    ({D with field := ω, nomination := f} : ClockTest ι) clocks incoming record.route _ _ hinside
    hp hp' hr hr' (entrance_touch_of_terminal_site q ω hqt) (entrance_touch_of_terminal_site b ω hbt)
    (entrance_touch_of_terminal_site b' ω hbt')
  cases he
  rfl

open Classical in
/-- The finite sum over actual counted witnesses in one output-record
fiber. Each physical field is a genuine decoded antecedent, and the
nomination fiber is summed exactly once using recovered pair uniqueness. -/
theorem entrance_actual_record_fiber_weight_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {outer : Finset Vertex} {center : Vertex} {step : ℕ}
    (D : ClockTest ι) (clocks : ι ⊕ ι → ℝ) (incoming : Config → (ι → Option Vertex) → CutStub (entranceTestSquare center step))
    (start : CutStub outer) (active : Finset Vertex) (output : Config) (record : EntranceLeftovers (entranceTestSquare center step))
    (q : ℝ) (hq : 0 < q ∧ q < 1) (c : ℝ≥0∞) (sites : Finset Vertex) (tile : ι → NominationTile)
    (outNom : ι → Option Vertex) (cleared : Config → Finset ι) (changes : Config → Finset Vertex)
    (W : Finset (EntranceCountedWitness ι (entranceTestSquare center step)))
    (hlabel : ∀ w ∈ W, w.ValidLabel D clocks (incoming w.field w.nomination) start active output record)
    (hphysical : ∀ ω ∈ W.image EntranceCountedWitness.field,
      changes ω ⊆ sites ∧ (changes ω).card ≤ 2 ∧ (cleared ω).card ≤ 2 ∧
        (∀ y ∉ changes ω, ω y = output y) ∧ (∀ i ∉ cleared ω, Disjoint (tile i).sites (changes ω)))
    (hnom : ∀ w ∈ W, ∀ i, (i ∉ cleared w.field → w.nomination i = outNom i) ∧
      (i ∈ cleared w.field → w.nomination i ∈ insert none ((tile i).sites.image some)))
    (houtput : ∀ ω ∈ W.image EntranceCountedWitness.field, ∀ i ∈ cleared ω, outNom i = none)
    (hold : ∀ ω ∈ W.image EntranceCountedWitness.field, ∀ i ∈ cleared ω,
      (∑ x ∈ (tile i).sites, (tile i).siteMass q c ω x) ≤ 1)
    (hnew : ∀ ω ∈ W.image EntranceCountedWitness.field, ∀ i ∈ cleared ω,
      (∑ x ∈ (tile i).sites, (tile i).siteMass q c output x) ≤ 1 / 2) :
    (∑ w ∈ W, entranceAtomWeight q hq sites tile c w.field w.nomination) ≤
      16 * finiteEnergy q ^ 2 * entranceAtomWeight q hq sites tile c output outNom := by
  classical
  let fields := W.image EntranceCountedWitness.field
  let fiber (ω : Config) := W.filter (fun w ↦ w.field = ω)
  let mass (w : EntranceCountedWitness ι (entranceTestSquare center step)) :=
    entranceAtomWeight q hq sites tile c w.field w.nomination
  have hdecode : fields ⊆ entranceDecodedFields active start output record := by
    intro ω hω
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hω
    exact (hlabel w hw).2.1
  have hsum : (∑ w ∈ W, mass w) = ∑ ω ∈ fields, ∑ w ∈ fiber ω, mass w := by
    symm
    exact Finset.sum_fiberwise_of_maps_to (fun w hw ↦ Finset.mem_image_of_mem _ hw) mass
  rw [show (∑ w ∈ W, entranceAtomWeight q hq sites tile c w.field w.nomination) = ∑ w ∈ W, mass w from rfl, hsum]
  apply entrance_record_weight_le _ _ _ _ fields _ _ q hdecode
  intro ω hω
  let noms := (fiber ω).image EntranceCountedWitness.nomination
  have hinj : Set.InjOn (fun w : EntranceCountedWitness ι (entranceTestSquare center step) ↦ w.nomination)
      (↑(fiber ω) : Set (EntranceCountedWitness ι (entranceTestSquare center step))) := by
    intro w hw v hv h
    obtain ⟨hw, hwω⟩ := Finset.mem_filter.mp hw
    obtain ⟨hv, hvω⟩ := Finset.mem_filter.mp hv
    apply EntranceCountedWitness.eq_of_validLabel D clocks (incoming w.field w.nomination) start active output record
      (hlabel w hw) _ (hwω.trans hvω.symm) h
    simpa only [hwω, hvω, h] using hlabel v hv
  have hmass : (∑ w ∈ fiber ω, mass w) = ∑ n ∈ noms, entranceAtomWeight q hq sites tile c ω n := by
    rw [Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro w hw
    unfold mass
    rw [(Finset.mem_filter.mp hw).2]
  rw [hmass]
  obtain ⟨hsub, hc, hn, hagree, hkeep⟩ := hphysical ω hω
  apply entrance_nomination_fiber_weight_le q hq c ω output sites (changes ω) (cleared ω) tile outNom noms
    hsub hc hn hagree hkeep (houtput ω hω) _ (hold ω hω) (hnew ω hω)
  intro f hf
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hf
  obtain ⟨hw, hω⟩ := Finset.mem_filter.mp hw
  simpa only [hω] using hnom w hw

open Classical in
/-- Sum the actual restored-atom fibers over all oriented long records
and candidate cells of one modified start. The inverse cost follows from
the decoded labels and the finite nomination kernel. -/
theorem entrance_actual_output_fibers_weight_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {outer : Finset Vertex} (D : ClockTest ι) (clocks : ι ⊕ ι → ℝ)
    (origin : Vertex) (step : ℕ) (hstep : 0 < step) (start : CutStub outer)
    (active : Finset Vertex) (output : Config) (arriving : Dart) (cells : Finset Vertex)
    (_harrival : firstActiveArrival active start output = some arriving)
    (hcell : ∀ cell ∈ cells,
      arriving.head ∈ entranceTestSquare (entranceCellCenter origin step cell) step)
    (incoming : ∀ cell, Config → (ι → Option Vertex) → CutStub (entranceTestSquare (entranceCellCenter origin step cell) step))
    (q : ℝ) (hq : 0 < q ∧ q < 1) (c : ℝ≥0∞) (sites : Finset Vertex) (tile : ι → NominationTile)
    (outNom : ι → Option Vertex) (cleared : Config → Finset ι) (changes : Config → Finset Vertex)
    (cap : ℕ) (hcap : 1 ≤ cap)
    (hLong : ∀ cell ∈ cells, (entranceLongStubs (entranceCellCenter origin step cell) step output).card ≤ cap)
    (W : ∀ cell, (ℕ × EntranceLeftovers (entranceTestSquare (entranceCellCenter origin step cell) step)) →
      Finset (EntranceCountedWitness ι (entranceTestSquare (entranceCellCenter origin step cell) step)))
    (hlabel : ∀ cell code, ∀ w ∈ W cell code,
      w.ValidLabel D clocks (incoming cell w.field w.nomination) start active output code.2)
    (hphysical : ∀ cell code, ∀ ω ∈ (W cell code).image EntranceCountedWitness.field,
      changes ω ⊆ sites ∧ (changes ω).card ≤ 2 ∧ (cleared ω).card ≤ 2 ∧
        (∀ y ∉ changes ω, ω y = output y) ∧ (∀ i ∉ cleared ω, Disjoint (tile i).sites (changes ω)))
    (hnom : ∀ cell code, ∀ w ∈ W cell code, ∀ i,
      (i ∉ cleared w.field → w.nomination i = outNom i) ∧
      (i ∈ cleared w.field → w.nomination i ∈ insert none ((tile i).sites.image some)))
    (houtput : ∀ cell code, ∀ ω ∈ (W cell code).image EntranceCountedWitness.field,
      ∀ i ∈ cleared ω, outNom i = none)
    (hold : ∀ cell code, ∀ ω ∈ (W cell code).image EntranceCountedWitness.field, ∀ i ∈ cleared ω,
      (∑ x ∈ (tile i).sites, (tile i).siteMass q c ω x) ≤ 1)
    (hnew : ∀ cell code, ∀ ω ∈ (W cell code).image EntranceCountedWitness.field, ∀ i ∈ cleared ω,
      (∑ x ∈ (tile i).sites, (tile i).siteMass q c output x) ≤ 1 / 2) :
    (∑ cell ∈ cells, ∑ code ∈ entranceRecords
      (entranceLongStubs (entranceCellCenter origin step cell) step output) (Finset.range 9),
      ∑ w ∈ W cell code, entranceAtomWeight q hq sites tile c w.field w.nomination) ≤
      124848 * (cap : ℝ≥0∞) ^ 2 * finiteEnergy q ^ 2 * entranceAtomWeight q hq sites tile c output outNom := by
  classical
  let U := 16 * finiteEnergy q ^ 2 * entranceAtomWeight q hq sites tile c output outNom
  let codes (cell : Vertex) := entranceRecords
    (entranceLongStubs (entranceCellCenter origin step cell) step output) (Finset.range 9)
  let cost (cell : Vertex) (code : ℕ × EntranceLeftovers (entranceTestSquare (entranceCellCenter origin step cell) step)) :=
    ∑ w ∈ W cell code, entranceAtomWeight q hq sites tile c w.field w.nomination
  have hc : cells.card ≤ 289 := entranceCellAmbiguity hstep arriving cells (fun cell hc ↦
    by simpa only [entranceTestSquare, Nat.mul_comm] using hcell cell hc)
  have hcode (cell : Vertex) (hm : cell ∈ cells) : (codes cell).card ≤ 27 * cap ^ 2 :=
    entranceRecords_card_le _ _ hcap (hLong cell hm) (by simp)
  have hlocal (cell : Vertex) (hm : cell ∈ cells) :
      (∑ code ∈ codes cell, cost cell code) ≤ ((27 * cap ^ 2 : ℕ) : ℝ≥0∞) * U := by
    calc
      _ ≤ ∑ _ ∈ codes cell, U := Finset.sum_le_sum fun code _ ↦
        entrance_actual_record_fiber_weight_le D clocks (incoming cell) start active output code.2
          q hq c sites tile outNom cleared changes (W cell code) (hlabel cell code)
          (hphysical cell code) (hnom cell code) (houtput cell code) (hold cell code) (hnew cell code)
      _ = ((codes cell).card : ℝ≥0∞) * U := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by
        gcongr
        exact_mod_cast hcode cell hm
  calc
    _ ≤ ∑ _ ∈ cells, ((27 * cap ^ 2 : ℕ) : ℝ≥0∞) * U := Finset.sum_le_sum hlocal
    _ = (cells.card : ℝ≥0∞) * (((27 * cap ^ 2 : ℕ) : ℝ≥0∞) * U) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (289 : ℝ≥0∞) * (((27 * cap ^ 2 : ℕ) : ℝ≥0∞) * U) := by
      gcongr
      exact_mod_cast hc
    _ = _ := by
      push_cast
      dsimp only [U]
      calc
        _ = (289 * 27 * 16 : ℝ≥0∞) * (cap : ℝ≥0∞)^2 * finiteEnergy q^2 *
            entranceAtomWeight q hq sites tile c output outNom := by ring
        _ = _ := by norm_num

end Lorentz.Exposure
