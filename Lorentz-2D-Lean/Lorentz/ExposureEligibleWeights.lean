module

public import Lorentz.ExposureWeighted
public import Lorentz.ExposureClockFirst

@[expose] public section

namespace Lorentz.Exposure

open MeasureTheory Function
open scoped ENNReal BigOperators

/-- The nomination kernel of a center whose nomination is integrated out
and replaced by the empty outcome. -/
def NominationTile.empty : NominationTile where
  sites := ∅
  choices := fun _ ↦ ∅
  choices_subset := fun _ ↦ le_rfl
  choices_congr := fun _ ↦ rfl
  choice_update := fun h _ ↦ (Finset.notMem_empty _ h).elim

@[simp] theorem NominationTile.empty_mass_none (q : ℝ) (c : ℝ≥0∞) (ω : Config) :
    NominationTile.empty.mass q c ω none = 1 := by
  simp [NominationTile.empty, NominationTile.mass, NominationTile.emptyMass]

@[simp] theorem NominationTile.empty_mass_some (q : ℝ) (c : ℝ≥0∞) (ω : Config) (v : Vertex) :
    NominationTile.empty.mass q c ω (some v) = 0 := by
  simp [NominationTile.empty, NominationTile.mass, NominationTile.siteMass]

/-- After fixing the retained centers, rejected nominations can be
represented by deterministic empty kernels on the same index type. -/
noncomputable def retainedEntranceTiles {ι : Type*} (tiles : ι → NominationTile)
    (retained : Finset ι) (i : ι) : NominationTile :=
  open Classical in if i ∈ retained then tiles i else NominationTile.empty

private theorem nominationsLaw_restrict_fiber {ι : Type*} [Fintype ι]
    (tiles : ι → NominationTile) (q : ℝ) (c : ℝ≥0∞) (ω : Config)
    (hcap : ∀ i, (∑ v ∈ (tiles i).sites, (tiles i).siteMass q c ω v) ≤ 1)
    (retained : Finset ι) (nom : ι → Option Vertex) :
    nominationsLaw tiles q c ω hcap
      ((retained.restrict : (ι → Option Vertex) → retained → Option Vertex) ⁻¹'
        ({fun i : retained ↦ nom i.val} : Set (retained → Option Vertex))) =
      ∏ i ∈ retained, (tiles i).mass q c ω (nom i) := by
  classical
  have hm : Measurable (retained.restrict : (ι → Option Vertex) → (retained → Option Vertex)) :=
    Measurable.of_eval (fun i : retained ↦ measurable_pi_apply i.val)
  rw [← Measure.map_apply hm (measurableSet_singleton _), nominationsLaw_map_restrict, Measure.pi_singleton]
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), NominationTile.law_apply]
  exact Finset.prod_attach retained (fun i ↦ (tiles i).mass q c ω (nom i))

/-- At fixed clocks, the masked input atom for the weighted count has the
actual projected exposure mass. The coordinates outside `retained` are
integrated over their whole probability spaces. -/
theorem entranceAtomWeight_eq_projected_exposure_atom {ι : Type*} [Fintype ι]
    (q : ℝ) (hq : 0 < q ∧ q < 1) (sites : Finset Vertex) (exterior : Config)
    (tiles : ι → NominationTile) (c : ℝ≥0∞)
    (hcap : ∀ (x : sites → Pairing) i,
      (∑ v ∈ (tiles i).sites, (tiles i).siteMass q c (fill sites exterior x) v) ≤ 1)
    (retained : Finset ι) (x : sites → Pairing) (nom : ι → Option Vertex)
    (hnom : ∀ i ∉ retained, nom i = none) :
    fieldNominationLaw sites exterior tiles q hq c hcap
      ({x} ×ˢ ((retained.restrict : (ι → Option Vertex) → retained → Option Vertex) ⁻¹'
        ({fun i : retained ↦ nom i.val} : Set (retained → Option Vertex)))) =
      entranceAtomWeight q hq sites (retainedEntranceTiles tiles retained) c (fill sites exterior x) nom := by
  classical
  let μ := Measure.pi fun _ : sites ↦ pairingLaw q hq
  let N := (retained.restrict : (ι → Option Vertex) → retained → Option Vertex) ⁻¹'
    ({fun i : retained ↦ nom i.val} : Set (retained → Option Vertex))
  have hN : MeasurableSet N := (measurableSet_singleton _).preimage
    (Measurable.of_eval (fun i : retained ↦ measurable_pi_apply i.val))
  have hμ : μ {x} = iidLaw q hq (patternCylinder sites (fill sites exterior x)) := by
    have hpre : (sites.restrict : Config → sites → Pairing) ⁻¹' ({x} : Set (sites → Pairing)) =
        patternCylinder sites (fill sites exterior x) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, patternCylinder, Set.mem_pi]
      constructor
      · intro he y hy
        have hy' : y ∈ sites := hy
        exact (congrFun he ⟨y, hy'⟩).trans (by simp [fill, hy'])
      · intro h
        funext y
        simpa [fill, y.property] using h y y.property
    have hm : Measurable (sites.restrict : Config → sites → Pairing) :=
      Measurable.of_eval (fun i : sites ↦ measurable_pi_apply i.val)
    rw [← hpre, ← Measure.map_apply hm (measurableSet_singleton _), iidLaw, Measure.infinitePi_map_restrict]
  change fieldNominationLaw sites exterior tiles q hq c hcap ({x} ×ˢ N) = _
  rw [fieldNominationLaw_apply_sections _ _ _ _ _ _ _ ((measurableSet_singleton x).prod hN)]
  have hsection : (fun y : sites → Pairing ↦
      nominationsLaw tiles q c (fill sites exterior y) (hcap y) (Prod.mk y ⁻¹' ({x} ×ˢ N))) =
      ({x} : Set (sites → Pairing)).indicator
        (fun _ ↦ ∏ i ∈ retained, (tiles i).mass q c (fill sites exterior x) (nom i)) := by
    funext y
    by_cases he : y = x
    · subst y
      rw [Set.indicator_of_mem (Set.mem_singleton x)]
      have hs : Prod.mk x ⁻¹' ({x} ×ˢ N) = N := by ext n; simp
      rw [hs]
      exact nominationsLaw_restrict_fiber tiles q c (fill sites exterior x) (hcap x) retained nom
    · have hs : Prod.mk y ⁻¹' ({x} ×ˢ N) = ∅ := by ext n; simp [he]
      simp [hs, he]
  rw [hsection, lintegral_indicator_const (measurableSet_singleton x)]
  change (∏ i ∈ retained, (tiles i).mass q c (fill sites exterior x) (nom i)) * μ {x} = _
  rw [hμ, mul_comm, entranceAtomWeight]
  congr 1
  rw [← Finset.prod_subset (show retained ⊆ Finset.univ from Finset.subset_univ retained)]
  · exact Finset.prod_congr rfl (fun i hi ↦ by simp [retainedEntranceTiles, hi])
  · intro i _ hi
    simp [retainedEntranceTiles, hi, hnom i hi]

/-- Every site queried by the actual four-window nomination rule is
within the half-width of its tile center in sup distance. -/
theorem NominationSquare.dist_center_to_nominationTile_site (Q : NominationSquare) (cap : ℕ)
    {y : Vertex} (hy : y ∈ (Q.nominationTile cap).sites) :
    dist Q.center y.toPoint ≤ Q.size / 2 := by
  change y ∈ Q.rectangle.vertices at hy
  have h := (Q.rectangle.mem_vertices y).mp hy
  change (Q.rectangle.left.level < (y.1 : ℝ) ∧ (y.1 : ℝ) < Q.rectangle.right.level) ∧
    (Q.rectangle.bottom.level < (y.2 : ℝ) ∧ (y.2 : ℝ) < Q.rectangle.top.level) at h
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff]
  simp only [NominationSquare.center, Vertex.toPoint, abs_le]
  exact ⟨⟨by linarith [Q.width, h.1.2], by linarith [Q.width, h.1.1]⟩,
    ⟨by linarith [Q.height, h.2.2], by linarith [Q.height, h.2.1]⟩⟩

/-- The actual cleared-center rule covers every affected retained
four-window nomination tile. A noneligible kernel queries no sites. -/
theorem entrance_retained_nominationTile_disjoint_changes {ι : Type*} [Fintype ι]
    (D : ClockTest ι) (clocks : ι ⊕ ι → ℝ) (Q : ι → NominationSquare) (cap : ι → ℕ)
    (changes : Finset Vertex) (d : ℝ) (hg : 0 ≤ D.threshold D.time) (hα : 0 ≤ D.alpha)
    (hdist : ∀ i j, D.distance i j = dist (Q i).center (Q j).center)
    (hsize : ∀ i, (Q i).size / 2 ≤ 2*d + 2)
    (i : ι) (hkeep : i ∉ entranceClearedCenters D clocks (fun i ↦ (Q i).center)
      (entranceInspectionLimit D clocks) d changes) :
    Disjoint ((retainedEntranceTiles (fun i ↦ (Q i).nominationTile (cap i))
      (entranceEligibleCenters D clocks) i).sites) changes := by
  classical
  by_cases hi : i ∈ entranceEligibleCenters D clocks
  · simp only [retainedEntranceTiles, ite_eq_left hi, Finset.disjoint_left]
    intro y hy hyChange
    apply hkeep
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2, y, hyChange, ?_⟩
    have hR := inspectionLimit_nonneg D clocks (fun i ↦ (Q i).center) i hg hdist
    have hmin : 0 ≤ min (D.threshold D.time) (entranceInspectionLimit D clocks i) := le_min hg hR
    exact ((Q i).dist_center_to_nominationTile_site (cap i) hy).trans ((hsize i).trans
      (le_add_of_nonneg_right (mul_nonneg hα hmin)))
  · simp [retainedEntranceTiles, hi, NominationTile.empty]

/-- The clock-only projection onto a center's eligibility is measurable
because its full history is tested at the endpoint and rational times. -/
theorem measurableSet_entrance_eligible {ι : Type*} [Finite ι] (D : ClockTest ι)
    (hstart : D.start ≤ D.time) (hmono : Monotone D.threshold) (i : ι) :
    MeasurableSet {t : ι ⊕ ι → ℝ | Eligible (fun j ↦ t (.inl j)) D.distance D.threshold
      (fun j ↦ t (.inr j)) D.start D.time i} := by
  have hpotential (s : ℝ) (j : ι) : MeasurableSet
      {t : ι ⊕ ι → ℝ | Potential (fun j ↦ t (.inl j)) s j} :=
    measurableSet_lt measurable_const (measurable_pi_apply (Sum.inl j : ι ⊕ ι))
  have hmark : Measurable (fun t : ι ⊕ ι → ℝ ↦ Real.exp (-t (.inr i))) :=
    Real.measurable_exp.comp (measurable_pi_apply (Sum.inr i : ι ⊕ ι)).neg
  have htest (s : ℝ) : MeasurableSet {t : ι ⊕ ι → ℝ | ∀ j, j ≠ i → t (.inl j) > s →
      D.threshold s * Real.exp (-t (.inr i)) < D.distance i j} := by
    rw [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro j
    by_cases hji : j = i
    · simp [hji]
    · rw [show {t : ι ⊕ ι → ℝ | j ≠ i → t (.inl j) > s →
          D.threshold s * Real.exp (-t (.inr i)) < D.distance i j} =
        {t | Potential (fun j ↦ t (.inl j)) s j}ᶜ ∪
          {t | D.threshold s * Real.exp (-t (.inr i)) < D.distance i j} by
          ext t; simp [hji, Potential, imp_iff_not_or]]
      exact (hpotential s j).compl.union (measurableSet_lt (measurable_const.mul hmark) measurable_const)
  have hrat : MeasurableSet {t : ι ⊕ ι → ℝ | ∀ s : ℚ, (s : ℝ) ∈ Set.Icc D.start D.time →
      ∀ j, j ≠ i → t (.inl j) > s → D.threshold s * Real.exp (-t (.inr i)) < D.distance i j} := by
    rw [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro s
    by_cases hs : (s : ℝ) ∈ Set.Icc D.start D.time
    · simpa [hs] using htest (s : ℝ)
    · simp [hs]
  convert (hpotential D.time i).inter ((htest D.time).inter hrat) using 1
  ext t
  exact eligible_iff_rat (fun j ↦ t (.inl j)) D.distance (fun j ↦ t (.inr j)) D.threshold hstart hmono i

/-- Masking nominations by clock eligibility is a measurable operation on
the actual field, nomination and clock sample. -/
theorem measurable_entrance_nomination_mask {ι : Type*} [Fintype ι] {sites : Finset Vertex}
    (D : ClockTest ι) (hstart : D.start ≤ D.time) (hmono : Monotone D.threshold) :
    Measurable (open Classical in fun a : ExposureOutcome ι sites ↦
      fun i ↦ if i ∈ entranceEligibleCenters D a.2.2 then a.2.1 i else none) := by
  classical
  apply Measurable.of_eval
  intro i
  have hM := (measurableSet_entrance_eligible D hstart hmono i).preimage
    (measurable_snd.comp measurable_snd : Measurable (fun a : ExposureOutcome ι sites ↦ a.2.2))
  have hEq : {a : ExposureOutcome ι sites | i ∈ entranceEligibleCenters D a.2.2} =
      (fun a : ExposureOutcome ι sites ↦ a.2.2) ⁻¹' {t | Eligible (fun j ↦ t (.inl j))
        D.distance D.threshold (fun j ↦ t (.inr j)) D.start D.time i} := by
    ext a
    simp [entranceEligibleCenters]
  exact Measurable.ite (hEq.symm ▸ hM)
    ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)) measurable_const

open Classical in
/-- The record inverse bound for the actual four-window tile kernels and
clock-selected nominations. The changed pairings determine the cleared
centers, so no clearing set is counted as an extra inverse choice. -/
theorem entrance_square_record_fiber_weight_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {outer : Finset Vertex} {center : Vertex} {step : ℕ}
    (D : ClockTest ι) (clocks : ι ⊕ ι → ℝ) (incoming : Config → (ι → Option Vertex) → CutStub (entranceTestSquare center step))
    (start : CutStub outer) (active : Finset Vertex) (output : Config)
    (record : EntranceLeftovers (entranceTestSquare center step)) (sites : Finset Vertex)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (Q : ι → NominationSquare) (cap : ι → ℕ)
    (b : ℕ) (η C d : ℝ) (outNom : ι → Option Vertex)
    (hd : 1 ≤ d) (hg : 0 ≤ D.threshold D.time) (hα : 0 ≤ D.alpha ∧ D.alpha ≤ 1 / 4)
    (hdist : ∀ i j, D.distance i j = dist (Q i).center (Q j).center)
    (hsize : ∀ i, (Q i).size / 2 ≤ 2*d + 2)
    (hspace : ∀ i j, i ≠ j → 20*d ≤ dist (Q i).center (Q j).center)
    (hη : 0 ≤ η) (hscale : ∀ i, (cap i : ℝ) ≤ C * κ q hq b) (hsmall : (4*C^2)*η ≤ 1/2)
    (W : Finset (EntranceCountedWitness ι (entranceTestSquare center step)))
    (hlabel : ∀ w ∈ W, w.ValidLabel D clocks (incoming w.field w.nomination) start active output record)
    (hOutside : ∀ w ∈ W, ∀ y ∉ sites, w.field y = output y)
    (hChanged : ∀ w ∈ W, (sites.filter (fun y ↦ output y ≠ w.field y)).card ≤ 2)
    (hNom : ∀ w ∈ W, ∀ i ∈ entranceEligibleCenters D clocks,
      w.nomination i ∈ insert none ((Q i).rectangle.vertices.image some))
    (hOutput : ∀ w ∈ W, ∀ i,
      outNom i = if i ∈ entranceClearedCenters D clocks (fun j ↦ (Q j).center)
        (entranceInspectionLimit D clocks) d (sites.filter (fun y ↦ output y ≠ w.field y))
        then none else w.nomination i) :
    let tiles := retainedEntranceTiles (fun i ↦ (Q i).nominationTile (cap i)) (entranceEligibleCenters D clocks)
    let c := nominationConstant q hq b η
    (∑ w ∈ W, entranceAtomWeight q hq sites tiles c w.field w.nomination) ≤
      16 * finiteEnergy q^2 * entranceAtomWeight q hq sites tiles c output outNom := by
  classical
  let E := entranceEligibleCenters D clocks
  let tiles := retainedEntranceTiles (fun i ↦ (Q i).nominationTile (cap i)) E
  let changes (ω : Config) := sites.filter (fun y ↦ output y ≠ ω y)
  let cleared (ω : Config) := entranceClearedCenters D clocks (fun i ↦ (Q i).center)
    (entranceInspectionLimit D clocks) d (changes ω)
  let c := nominationConstant q hq b η
  have hEligible (ω : Config) : cleared ω ⊆ E :=
    entranceClearedCenters_subset_eligible D clocks _ d _
  have hCap (ω old : Config) (i : ι) (hi : i ∈ cleared old) :
      (∑ y ∈ (tiles i).sites, (tiles i).siteMass q c ω y) ≤ 1 / 2 := by
    have hi' : i ∈ E := hEligible old hi
    simp only [tiles, retainedEntranceTiles, ite_eq_left hi']
    exact (Q i).nomination_mass_cap (cap i) q hq b η C ω hη (hscale i) hsmall
  change (∑ w ∈ W, entranceAtomWeight q hq sites tiles c w.field w.nomination) ≤ _
  apply entrance_actual_record_fiber_weight_le D clocks incoming start active output record q hq c sites tiles outNom
    cleared changes W hlabel
  · intro ω hω
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hω
    have hCd := entranceClearedCenters_card_le_changes D clocks (fun i ↦ (Q i).center)
      (changes w.field) d hd hg hα.2 hdist hspace
    refine ⟨Finset.filter_subset _ _, hChanged w hw, hCd.trans (hChanged w hw), ?_, ?_⟩
    · intro y hy
      by_cases h : y ∈ sites
      · exact (not_ne_iff.mp (fun hne ↦ hy (Finset.mem_filter.mpr ⟨h, hne⟩))).symm
      · exact hOutside w hw y h
    · intro i hi
      exact entrance_retained_nominationTile_disjoint_changes D clocks Q cap (changes w.field) d hg hα.1 hdist hsize i hi
  · intro w hw i
    have he : outNom i = if i ∈ cleared w.field then none else w.nomination i := hOutput w hw i
    refine ⟨fun hi ↦ by simpa only [ite_eq_right hi] using he.symm, ?_⟩
    intro hi
    have hi' : i ∈ E := hEligible w.field hi
    simp only [tiles, retainedEntranceTiles, ite_eq_left hi']
    exact hNom w hw i hi'
  · intro ω hω i hi
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hω
    have he : outNom i = if i ∈ cleared w.field then none else w.nomination i := hOutput w hw i
    exact he.trans (ite_eq_left hi)
  · intro ω _ i hi
    exact (hCap ω ω i hi).trans (by norm_num)
  · intro ω _ i hi
    exact hCap output ω i hi

end Lorentz.Exposure
