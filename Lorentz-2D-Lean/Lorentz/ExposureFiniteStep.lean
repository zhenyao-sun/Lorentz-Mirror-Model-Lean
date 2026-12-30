module

public import Lorentz.ExposureFiberAssembly

@[expose] public section

namespace Lorentz.Exposure

open Classical Function
open scoped ENNReal BigOperators

/-- All finite field fillings and supported eligible nominations, with
ineligible nominations integrated out. -/
noncomputable def entranceProjectedAtoms {ι : Type*} [Fintype ι]
    (sites : Finset Vertex) (exterior : Config) (Q : ι → NominationSquare) (eligible : Finset ι) :
    Finset (Config × (ι → Option Vertex)) :=
  let choices (i : ι) := if i ∈ eligible then insert none ((Q i).rectangle.vertices.image some) else {none}
  ((Finset.univ : Finset (sites → Pairing)).product (Fintype.piFinset choices)).image
    (fun a ↦ (fill sites exterior a.1, a.2))

theorem mem_entranceProjectedAtoms {ι : Type*} [Fintype ι]
    {sites : Finset Vertex} {exterior : Config} {Q : ι → NominationSquare} {eligible : Finset ι}
    {ω : Config} {nom : ι → Option Vertex} :
    (ω, nom) ∈ entranceProjectedAtoms sites exterior Q eligible ↔
      (∀ y ∉ sites, ω y = exterior y) ∧ (∀ i, nom i ∈
        if i ∈ eligible then insert none ((Q i).rectangle.vertices.image some) else {none}) := by
  classical
  constructor
  · intro h
    obtain ⟨⟨x, n⟩, hn, hpair⟩ := Finset.mem_image.mp h
    have hω : fill sites exterior x = ω := congrArg Prod.fst hpair
    have hn' : n = nom := congrArg Prod.snd hpair
    exact ⟨fun y hy ↦ hω ▸ fill_visible sites exterior x hy,
      hn' ▸ Fintype.mem_piFinset.mp (Finset.mem_product.mp hn).2⟩
  · rintro ⟨hout, hnom⟩
    let x (v : sites) := ω v
    have hω : fill sites exterior x = ω := by
      funext v
      by_cases hv : v ∈ sites
      · simp only [fill, dite_eq_left hv, x]
      · exact (fill_visible sites exterior x hv).trans (hout v hv).symm
    exact Finset.mem_image.mpr ⟨(x, nom), Finset.mem_product.mpr
      ⟨Finset.mem_univ _, Fintype.mem_piFinset.mpr hnom⟩, by rw [hω]⟩

/-- The physical one-step inequality for the projected finite exposure
atoms at fixed clocks. The good part uses the actual connected-cell
exception and all selected switches. -/
theorem entrance_projected_finite_step {ι : Type*} [Fintype ι] [DecidableEq ι]
    (origin : Vertex) (R step l w cap anchors routes m : ℕ)
    (hstep : 4 ≤ step) (hr : 50 ≤ 8 * step) (hw : 3 * (882 + m) ≤ w)
    (hdepth : (l + w) * step ≤ R) (start : CutStub (square origin R))
    (D : ClockTest ι) (clocks : ι ⊕ ι → ℝ)
    (sites : Finset Vertex) (hsite : square origin R ⊆ sites) (exterior : Config)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (Q : ι → NominationSquare) (capNom : ι → ℕ)
    (b : ℕ) (η C d : ℝ)
    (hd : 1 ≤ d) (hTime : D.start ≤ D.time) (hg : 0 ≤ D.threshold D.time)
    (hα : 0 ≤ D.alpha ∧ D.alpha ≤ 1/4) (hclock : ∀ i, 0 ≤ clocks (.inr i))
    (hdist : ∀ i j, D.distance i j = dist (Q i).center (Q j).center)
    (hsize : ∀ i, (Q i).size / 2 ≤ 2*d + 2)
    (hnomSize : ∀ i, (Q i).size / 2 ≤ d)
    (hspace : ∀ i j, i ≠ j → 20*d ≤ dist (Q i).center (Q j).center)
    (hmargin : 3*d + 2 + D.alpha * D.threshold D.time < (((8*step : ℕ) : ℝ) + 1/2) / 2)
    (hη : 0 ≤ η) (hscale : ∀ i, (capNom i : ℝ) ≤ C * κ q hq b) (hsmall : (4*C^2)*η ≤ 1/2) :
    let E := entranceEligibleCenters D clocks
    let tiles := retainedEntranceTiles (fun i ↦ (Q i).nominationTile (capNom i)) E
    let c := nominationConstant q hq b η
    let atoms := entranceProjectedAtoms sites exterior Q E
    let test (a : Config × (ι → Option Vertex)) := ({D with field := a.1, nomination := a.2} : ClockTest ι)
    let active (a : Config × (ι → Option Vertex)) := entranceActiveVertices (test a) clocks ∅
    let bad (cell : Vertex) := {a | ¬ goodEntranceCell (entranceCellCenter origin step cell)
      step cap anchors routes (test a) clocks}
    let exception := ⋃ n : ℕ, badConnectedCellEvent bad (entranceBandCellDomain R step) (882 + m + n)
    let deep := atoms.filter (fun a ↦ a ∉ exception ∧
      reachesCore start a.1 (square origin (R - (l + w) * step)) (active a))
    let shallow := atoms.filter (fun a ↦ reachesCore start a.1 (square origin (R - l * step)) (active a))
    ((w * anchors * routes / 6 : ℕ) : ℝ≥0∞) *
      ∑ a ∈ deep, entranceAtomWeight q hq sites tiles c a.1 a.2 ≤
      124848 * (2 * ((cap : ℝ≥0∞) + 4))^2 * finiteEnergy q^2 *
        ∑ a ∈ shallow, entranceAtomWeight q hq sites tiles c a.1 a.2 := by
  classical
  let Atom := Config × (ι → Option Vertex)
  let E := entranceEligibleCenters D clocks
  let tiles := retainedEntranceTiles (fun i ↦ (Q i).nominationTile (capNom i)) E
  let c := nominationConstant q hq b η
  let atoms := entranceProjectedAtoms sites exterior Q E
  let test (a : Atom) := ({D with field := a.1, nomination := a.2} : ClockTest ι)
  let active (a : Atom) := entranceActiveVertices (test a) clocks ∅
  let bad (cell : Vertex) : Set Atom :=
    {a | ¬ goodEntranceCell (entranceCellCenter origin step cell) step cap anchors routes (test a) clocks}
  let exception := ⋃ n : ℕ, badConnectedCellEvent bad (entranceBandCellDomain R step) (882 + m + n)
  let deep := atoms.filter (fun a ↦ a ∉ exception ∧
    reachesCore start a.1 (square origin (R - (l + w) * step)) (active a))
  let shallow := atoms.filter (fun a ↦ reachesCore start a.1 (square origin (R - l * step)) (active a))
  let mass (a : Atom) := entranceAtomWeight q hq sites tiles c a.1 a.2
  change ((w * anchors * routes / 6 : ℕ) : ℝ≥0∞) * ∑ a ∈ deep, mass a ≤
    124848 * (2 * ((cap : ℝ≥0∞) + 4))^2 * finiteEnergy q^2 * ∑ a ∈ shallow, mass a
  have ha (a : deep) : a.val ∈ atoms := (Finset.mem_filter.mp a.property).1
  have hlegal (a : deep) (i : ι) (hi : i ∈ E) :
      a.val.2 i ∈ insert none ((Q i).rectangle.vertices.image some) := by
    simpa only [ite_eq_left hi] using (mem_entranceProjectedAtoms.mp (ha a)).2 i
  have hnear (a : deep) (i : ι) (x : Vertex) (hx : a.val.2 i = some x) :
      dist (Q i).center x.toPoint ≤ d := by
    have hi : i ∈ E := by
      by_contra! h
      have hh := (mem_entranceProjectedAtoms.mp (ha a)).2 i
      simp only [ite_eq_right h, hx, Finset.mem_singleton, Option.some_ne_none] at hh
    have hxmem : x ∈ (Q i).rectangle.vertices := by
      have hn := hlegal a i hi
      simpa only [hx, Finset.mem_insert, Option.some_ne_none, false_or, Finset.mem_image,
        Option.some.injEq, exists_eq_right] using hn
    exact ((Q i).dist_center_to_nominationTile_site (capNom i) hxmem).trans (hnomSize i)
  have hfamilies (a : deep) :=
    reachesCore_has_counted_forward_witnesses bad m origin R step l w cap anchors routes hstep hr hw hdepth
      start (test a) clocks (fun i ↦ (Q i).center) d (Finset.mem_filter.mp a.property).2.1
      (fun v hv ↦ not_not.mp hv) (Finset.mem_filter.mp a.property).2.2 (by linarith) hTime hg
      hα.1 hclock (hnear a) hmargin
  choose families hmany using hfamilies
  have hOut (a : deep) (cell : (families a).cells)
      (pair : countedEntrancePairs (entranceCellCenter origin step cell) step (test a) clocks
        ((families a).incoming cell)) :
      let out := (families a).selected cell pair
      (out.output, out.nomination) ∈ shallow := by
    dsimp only
    let out := (families a).selected cell pair
    refine Finset.mem_filter.mpr ⟨mem_entranceProjectedAtoms.mpr ⟨?_, ?_⟩, out.shallow_reached⟩
    · intro y hy
      have hchange : y ∉ out.changed := fun h ↦ hy
        (hsite (out.test_square_subset (out.changed_subset h)))
      exact (not_ne_iff.mp (mt (out.changed_iff y).mpr hchange)).trans
        ((mem_entranceProjectedAtoms.mp (ha a)).1 y hy)
    · intro i
      rw [out.nomination_eq]
      by_cases hc : i ∈ entranceClearedCenters (test a) clocks (fun i ↦ (Q i).center)
          (entranceInspectionLimit (test a) clocks) d out.changed
      · rw [ite_eq_left hc]
        by_cases he : i ∈ E <;> simp [he]
      · rw [ite_eq_right hc]
        exact (mem_entranceProjectedAtoms.mp (ha a)).2 i
  have hcount (a : deep) : w * anchors * routes / 6 ≤ ∑ cell : (families a).cells,
      (countedEntrancePairs (entranceCellCenter origin step cell) step (test a) clocks
        ((families a).incoming cell)).card := by
    have hwprod : (6 : ℝ) * ((w * anchors * routes / 6 : ℕ) : ℝ) ≤
        ((w * anchors * routes : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_div_le (w * anchors * routes) 6)
    push_cast at hwprod
    have hcast : ((w * anchors * routes / 6 : ℕ) : ℝ) ≤ (w : ℝ) / 6 * anchors * routes := by
      linarith only [hwprod]
    exact_mod_cast hcast.trans (hmany a)
  exact entrance_selected_families_weighted_step start origin step cap _ (by omega) D clocks
    sites hsite q hq Q capNom b η C d (square origin (R - l * step)) hd hg hα hdist hsize hspace
    hη hscale hsmall deep shallow families hlegal hOut hcount

end Lorentz.Exposure
