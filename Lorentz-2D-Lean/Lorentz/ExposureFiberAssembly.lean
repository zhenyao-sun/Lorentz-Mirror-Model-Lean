module

public import Lorentz.ExposureForwardCount
public import Lorentz.ExposureEligibleWeights
public import Lorentz.ExposureWeightedRecurrence

@[expose] public section

namespace Lorentz.Exposure

open Classical Function MeasureTheory
open scoped ENNReal BigOperators

private def entranceCellBaseStub (center : Vertex) (step : ℕ) :
    CutStub (entranceTestSquare center step) := by
  let dart : Dart := ⟨(center.1 - ((8 * step : ℕ) : ℤ) - 1, center.2), .east⟩
  refine ⟨dart, ?_, ?_⟩
  · simp only [entranceTestSquare, mem_square, dart, Dart.head, Direction.step,
      Prod.fst_add, Prod.snd_add]
    omega
  · simp only [entranceTestSquare, mem_square, dart]
    omega

/-- Group selected physical labels by their actual output and identify
the complete forward sum with the sum of its inverse-record fibers.
The number of witnesses at each input is the cardinality of the actual
pair lists. -/
theorem entrance_selected_families_weighted_step {ι : Type*} [Fintype ι] [DecidableEq ι]
    {outer : Finset Vertex} (start : CutStub outer) (origin : Vertex) (step cap w : ℕ)
    (hstep : 0 < step) (D : ClockTest ι) (clocks : ι ⊕ ι → ℝ)
    (sites : Finset Vertex) (hsite : outer ⊆ sites)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (Q : ι → NominationSquare) (capNom : ι → ℕ)
    (b : ℕ) (η C d : ℝ) (shallow : Finset Vertex)
    (hd : 1 ≤ d) (hg : 0 ≤ D.threshold D.time) (hα : 0 ≤ D.alpha ∧ D.alpha ≤ 1/4)
    (hdist : ∀ i j, D.distance i j = dist (Q i).center (Q j).center)
    (hsize : ∀ i, (Q i).size / 2 ≤ 2*d + 2)
    (hspace : ∀ i j, i ≠ j → 20*d ≤ dist (Q i).center (Q j).center)
    (hη : 0 ≤ η) (hscale : ∀ i, (capNom i : ℝ) ≤ C * κ q hq b) (hsmall : (4*C^2)*η ≤ 1/2)
    (inputs outputs : Finset (Config × (ι → Option Vertex)))
    (families : ∀ input : inputs, EntranceForwardFamily start origin step cap
      ({D with field := input.val.1, nomination := input.val.2} : ClockTest ι) clocks
      (fun i ↦ (Q i).center) d shallow)
    (hNom : ∀ input : inputs, ∀ i ∈ entranceEligibleCenters D clocks,
      input.val.2 i ∈ insert none ((Q i).rectangle.vertices.image some))
    (hOut : ∀ (input : inputs) (cell : (families input).cells)
      (pair : countedEntrancePairs (entranceCellCenter origin step cell) step
        ({D with field := input.val.1, nomination := input.val.2} : ClockTest ι) clocks
        ((families input).incoming cell)),
      let label := (families input).selected cell pair
      (label.output, label.nomination) ∈ outputs)
    (hmany : ∀ input : inputs, w ≤ ∑ cell : (families input).cells,
      (countedEntrancePairs (entranceCellCenter origin step cell) step
        ({D with field := input.val.1, nomination := input.val.2} : ClockTest ι) clocks
        ((families input).incoming cell)).card) :
    let tiles := retainedEntranceTiles (fun i ↦ (Q i).nominationTile (capNom i)) (entranceEligibleCenters D clocks)
    let c := nominationConstant q hq b η
    (w : ℝ≥0∞) * ∑ input ∈ inputs, entranceAtomWeight q hq sites tiles c input.1 input.2 ≤
      124848 * (2 * ((cap : ℝ≥0∞) + 4))^2 * finiteEnergy q^2 *
        ∑ out ∈ outputs, entranceAtomWeight q hq sites tiles c out.1 out.2 := by
  classical
  let Atom := Config × (ι → Option Vertex)
  let S (cell : Vertex) := entranceTestSquare (entranceCellCenter origin step cell) step
  let Code (cell : Vertex) := ℕ × EntranceLeftovers (S cell)
  let Witness (cell : Vertex) := EntranceCountedWitness ι (S cell)
  let Dinput (a : Atom) := ({D with field := a.1, nomination := a.2} : ClockTest ι)
  let E := entranceEligibleCenters D clocks
  let tiles := retainedEntranceTiles (fun i ↦ (Q i).nominationTile (capNom i)) E
  let c := nominationConstant q hq b η
  let mass (a : Atom) := entranceAtomWeight q hq sites tiles c a.1 a.2
  let P (a : inputs) (cell : (families a).cells) :=
    countedEntrancePairs (entranceCellCenter origin step cell) step (Dinput a) clocks
      ((families a).incoming cell)
  let J := Σ a : inputs, Σ cell : (families a).cells, P a cell
  let _ : Fintype J := Sigma.instFintype
  let source (j : J) : Atom := j.1.val
  let cell (j : J) : Vertex := j.2.1.val
  let selected (j : J) := (families j.1).selected j.2.1 j.2.2
  let target (j : J) : Atom := ((selected j).output, (selected j).nomination)
  let code (j : J) : Code (cell j) := (selected j).code
  let wit (j : J) : Witness (cell j) := ⟨(source j).1, (source j).2, j.2.2.val.1, j.2.2.val.2⟩
  let localIncoming (a : Atom) (v : Vertex) : CutStub (S v) :=
    if ha : a ∈ inputs then
      if hv : v ∈ (families ⟨a, ha⟩).cells then (families ⟨a, ha⟩).incoming ⟨v, hv⟩
      else entranceCellBaseStub (entranceCellCenter origin step v) step
    else entranceCellBaseStub (entranceCellCenter origin step v) step
  have hincoming (j : J) : localIncoming (source j) (cell j) = (families j.1).incoming j.2.1 := by
    simp only [localIncoming, source, cell, dite_eq_left j.1.property, dite_eq_left j.2.1.property]
  have hmaps (j : J) (_ : j ∈ Finset.univ) : target j ∈ outputs := hOut j.1 j.2.1 j.2.2
  have hlow : (w : ℝ≥0∞) * ∑ input ∈ inputs, mass input ≤ ∑ j : J, mass (source j) := by
    rw [Finset.mul_sum, ← Finset.sum_attach inputs (fun a ↦ (w : ℝ≥0∞) * mass a)]
    rw [show (∑ j : J, mass (source j)) = ∑ a : inputs, ∑ v : (families a).cells, ∑ _p : P a v, mass a by
      simp only [J, source, Fintype.sum_sigma]]
    apply Finset.sum_le_sum
    intro a _
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe, ← Finset.sum_mul]
    gcongr
    exact_mod_cast hmany a
  have hup (out : Atom) (_ : out ∈ outputs) :
      (∑ j ∈ (Finset.univ : Finset J).filter (fun j ↦ target j = out), mass (source j)) ≤
        124848 * ((2 * (cap + 4) : ℕ) : ℝ≥0∞)^2 * finiteEnergy q^2 * mass out := by
    let hits := (Finset.univ : Finset J).filter (fun j ↦ target j = out)
    by_cases hempty : hits = ∅
    · simp [hits, hempty]
    have hne : hits.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
    let R := hits.image cell
    let active := entranceActiveVertices (Dinput out) clocks ∅
    have ho (j : hits) : target j = out := (Finset.mem_filter.mp j.property).2
    let arriving := (selected hne.choose).arriving
    have harr (j : hits) : firstActiveArrival active start out.1 = some (selected j).arriving := by
      simpa only [selected, Dinput, active, ← ho j, target] using (selected j).arrival_eq
    have harrEq (j : hits) : (selected j).arriving = arriving :=
      Option.some.inj ((harr j).symm.trans (harr ⟨hne.choose, hne.choose_spec⟩))
    have hcell (v : Vertex) (hv : v ∈ R) : arriving.head ∈ S v := by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
      simpa only [harrEq ⟨j, hj⟩] using (selected j).arrival_cell
    have hcapOut (v : Vertex) (hv : v ∈ R) :
        (entranceLongStubs (entranceCellCenter origin step v) step out.1).card ≤ 2 * (cap + 4) := by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
      simpa only [← ho ⟨j, hj⟩, target] using (selected j).output_cap
    let H (v : Vertex) := hits.filter (fun j ↦ cell j = v)
    let equivCell {v : Vertex} (a : H v) : cell a = v := (Finset.mem_filter.mp a.property).2
    let localCode {v : Vertex} (a : H v) : Code v := equivCell a ▸ code a
    let localWitness {v : Vertex} (a : H v) : Witness v := equivCell a ▸ wit a
    let catalog (v : Vertex) :=
      entranceRecords (entranceLongStubs (entranceCellCenter origin step v) step out.1) (Finset.range 9)
    let F (v : Vertex) (r : Code v) := (Finset.univ : Finset (H v)).filter (fun a ↦ localCode a = r)
    let W (v : Vertex) (r : Code v) := (F v r).image (localWitness (v := v))
    have hcodeMem (v : Vertex) (a : H v) : localCode a ∈ catalog v := by
      have aux (j : J) {v : Vertex} (hc : cell j = v) (hj : target j = out) :
          (hc ▸ code j) ∈ catalog v := by
        subst v
        simpa only [catalog, ← hj, target] using (selected j).code_mem
      exact aux a (equivCell a) (ho ⟨a, (Finset.mem_filter.mp a.property).1⟩)
    have hwitSource {v : Vertex} (a : H v) :
        ((localWitness a).field, (localWitness a).nomination) = source a := by
      have aux (j : J) {v : Vertex} (hc : cell j = v) :
          ((hc ▸ wit j : Witness v).field, (hc ▸ wit j : Witness v).nomination) = source j := by
        subst v
        rfl
      exact aux a (equivCell a)
    have hwitInj (v : Vertex) : Injective (localWitness (v := v)) := by
      intro a a' he
      apply Subtype.ext
      have hsrc := (hwitSource a).symm.trans ((congrArg
        (fun x : Witness v ↦ (x.field, x.nomination)) he).trans (hwitSource a'))
      have hc := (equivCell a).trans (equivCell a').symm
      obtain ⟨⟨a₀, v₀, p₀⟩, ha⟩ := a
      obtain ⟨⟨a₁, v₁, p₁⟩, ha'⟩ := a'
      have ha₀ : a₀ = a₁ := Subtype.ext hsrc
      subst a₁
      have hv₀ : v₀ = v₁ := Subtype.ext hc
      subst v₁
      have hv : (v₀ : Vertex) = v := (Finset.mem_filter.mp ha).2
      subst v
      have hp : p₀ = p₁ := Subtype.ext (congrArg (fun x : Witness v₀ ↦ (x.marked, x.route)) he)
      subst p₁
      rfl
    have hsum :
        (∑ j ∈ hits, mass (source j)) =
          ∑ v ∈ R, ∑ r ∈ catalog v, ∑ x ∈ W v r, mass (x.field, x.nomination) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := cell) (t := R)
        (fun j hj ↦ Finset.mem_image_of_mem _ hj)]
      apply Finset.sum_congr rfl
      intro v _
      rw [← Finset.sum_attach (H v) (fun j ↦ mass (source j))]
      rw [← Finset.sum_fiberwise_of_maps_to (g := localCode (v := v)) (t := catalog v)
        (fun a _ ↦ hcodeMem v a)]
      apply Finset.sum_congr rfl
      intro r _
      rw [show (∑ x ∈ W v r, mass (x.field, x.nomination)) =
        ∑ a ∈ F v r, mass ((localWitness a).field, (localWitness a).nomination) from
          Finset.sum_image (hwitInj v).injOn]
      exact Finset.sum_congr rfl (fun a _ ↦ congrArg mass (hwitSource a).symm)
    change (∑ j ∈ hits, mass (source j)) ≤ _
    rw [hsum]
    have hlocal (v : Vertex) (r : Code v) : ∀ x ∈ W v r,
        x.ValidLabel D clocks (localIncoming (x.field, x.nomination) v) start active out.1 r.2 := by
      intro x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      have aux (j : J) {v : Vertex} (hv : cell j = v) (r : Code v) (hr : (hv ▸ code j) = r)
          (htarget : target j = out) :
          (hv ▸ wit j : Witness v).ValidLabel D clocks (localIncoming (source j) v)
            start active out.1 r.2 := by
        subst v
        subst r
        change (wit j).ValidLabel D clocks (localIncoming (source j) (cell j)) start active out.1 (code j).2
        rw [hincoming]
        simpa only [EntranceCountedWitness.ValidLabel, ← htarget, Dinput, active, target, wit, source]
          using (selected j).label_valid
      rw [show ((localWitness a).field, (localWitness a).nomination) = source a from hwitSource a]
      exact aux a (equivCell a) r (Finset.mem_filter.mp ha).2 (ho ⟨a, (Finset.mem_filter.mp a.property).1⟩)
    let change (a : Config) := sites.filter (fun y ↦ out.1 y ≠ a y)
    let clear (a : Config) := entranceClearedCenters D clocks (fun i ↦ (Q i).center)
      (entranceInspectionLimit D clocks) d (change a)
    have hdata (v : Vertex) (r : Code v) (x : Witness v) (hx : x ∈ W v r) :
        (change x.field).card ≤ 2 ∧ (∀ y ∉ change x.field, x.field y = out.1 y) ∧
          (∀ i ∈ E, x.nomination i ∈ insert none ((Q i).rectangle.vertices.image some)) ∧
          (∀ i, out.2 i = if i ∈ clear x.field then none else x.nomination i) := by
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
      have htarget := ho ⟨a, (Finset.mem_filter.mp a.property).1⟩
      have hsrc := hwitSource a
      have hfield : (localWitness a).field = (source a).1 := congrArg Prod.fst hsrc
      have hnom : (localWitness a).nomination = (source a).2 := congrArg Prod.snd hsrc
      have hchanges := entrance_changes_eq_of_fields sites (selected a).changed (source a).1
        (target a).1 ((selected a).changed_subset.trans ((selected a).test_square_subset.trans hsite))
          (selected a).changed_iff
      change (selected a).changed = sites.filter (fun y ↦ (target a).1 y ≠ (source a).1 y) at hchanges
      have hc : (selected a).changed = change (source a).1 := by simpa only [change, htarget] using hchanges
      rw [hfield, hnom, ← hc]
      refine ⟨(selected a).changed_card, ?_, hNom a.val.1, ?_⟩
      · intro y hy
        rw [← htarget]
        exact (not_ne_iff.mp (mt ((selected a).changed_iff y).mpr hy)).symm
      · intro i
        have hclear : clear (source a).1 =
            entranceClearedCenters (Dinput (source a)) clocks (fun j ↦ (Q j).center)
              (entranceInspectionLimit (Dinput (source a)) clocks) d (selected a).changed := by
          dsimp only [clear]
          rw [← hc]
          rfl
        rw [← htarget]
        change (selected a).nomination i = _
        rw [(selected a).nomination_eq]
        change (if i ∈ entranceClearedCenters (Dinput (source a)) clocks (fun j ↦ (Q j).center)
          (entranceInspectionLimit (Dinput (source a)) clocks) d (selected a).changed
          then none else (source a).2 i) = _
        by_cases hi : i ∈ clear (source a).1
        · have hit := hclear ▸ hi
          rw [ite_eq_left hit, ite_eq_left hi]
        · have hit := hclear ▸ hi
          rw [ite_eq_right hit, ite_eq_right hi]
    have hfit (a : Config) (i : ι) (hi : i ∈ clear a) :
        (∑ y ∈ (tiles i).sites, (tiles i).siteMass q c out.1 y) ≤ 1/2 := by
      have he : i ∈ E := entranceClearedCenters_subset_eligible D clocks _ d (change a) hi
      simp only [tiles, retainedEntranceTiles, ite_eq_left he]
      exact (Q i).nomination_mass_cap (capNom i) q hq b η C out.1 hη (hscale i) hsmall
    apply entrance_actual_output_fibers_weight_le D clocks origin step hstep start active out.1 arriving R
      (harr ⟨hne.choose, hne.choose_spec⟩) hcell (fun v a n ↦ localIncoming (a,n) v)
      q hq c sites tiles out.2 clear change (2 * (cap + 4)) (by omega) hcapOut W
      hlocal _ _ _ _ _
    · intro v r a ha
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨hc, hrestore, _, _⟩ := hdata v r x hx
      exact ⟨Finset.filter_subset _ _, hc,
        (entranceClearedCenters_card_le_changes D clocks _ _ d hd hg hα.2 hdist hspace).trans hc,
        hrestore, entrance_retained_nominationTile_disjoint_changes D clocks Q capNom
          (change x.field) d hg hα.1 hdist hsize⟩
    · intro v r x hx i
      obtain ⟨_, _, hlegal, he⟩ := hdata v r x hx
      refine ⟨fun hi ↦ by simpa only [ite_eq_right hi] using (he i).symm, ?_⟩
      intro hi
      have hE : i ∈ E := entranceClearedCenters_subset_eligible D clocks _ d (change x.field) hi
      simp only [tiles, retainedEntranceTiles, ite_eq_left hE]
      change x.nomination i ∈ insert none ((Q i).rectangle.vertices.image some)
      exact hlegal i hE
    · intro v r a ha i hi
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      exact ((hdata v r x hx).2.2.2 i).trans (ite_eq_left hi)
    · intro v r a _ i hi
      have hE : i ∈ E := entranceClearedCenters_subset_eligible D clocks _ d (change a) hi
      simp only [tiles, retainedEntranceTiles, ite_eq_left hE]
      exact ((Q i).nomination_mass_cap (capNom i) q hq b η C a hη (hscale i) hsmall).trans (by norm_num)
    · intro _ _ a _ i hi
      exact hfit a i hi
  have htotal : (∑ j : J, mass (source j)) ≤
      124848 * ((2 * (cap + 4) : ℕ) : ℝ≥0∞)^2 * finiteEnergy q^2 * ∑ out ∈ outputs, mass out := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun j ↦ mass (source j)), Finset.mul_sum]
    exact Finset.sum_le_sum hup
  simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, tiles, c, E, mass] using hlow.trans htotal

end Lorentz.Exposure
