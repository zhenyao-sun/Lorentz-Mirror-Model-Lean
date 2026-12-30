module

public import Lorentz.ExposureFiniteStep

@[expose] public section

namespace Lorentz.Exposure

open Classical MeasureTheory ProbabilityTheory ArmCollisionSums
open scoped ENNReal BigOperators

/-- Complete the sampled finite filling and discard the nominations at
centers that are ineligible under the fixed clock test. -/
noncomputable def projectEntranceAtom {ι : Type*} (sites : Finset Vertex) (exterior : Config)
    (eligible : Finset ι) (a : (sites → Pairing) × (ι → Option Vertex)) : Config × (ι → Option Vertex) :=
  (fill sites exterior a.1, fun i ↦ if i ∈ eligible then a.2 i else none)

/-- Removing ineligible nominations preserves the actual activity
decision, including the return test at any eligible nominee. -/
noncomputable def eligibleEntranceClockTest {ι : Type*} [Fintype ι]
    (D : ClockTest ι) (clocks : ι ⊕ ι → ℝ) : ClockTest ι :=
  {D with nomination := fun i ↦ if i ∈ entranceEligibleCenters D clocks then D.nomination i else none}

theorem activeAnchorMask_erase_ineligible {ι : Type*} [Fintype ι]
    (D : ClockTest ι) (clocks : ι ⊕ ι → ℝ) (i : ι) :
    activeAnchorMask (eligibleEntranceClockTest D clocks) clocks i = activeAnchorMask D clocks i := by
  classical
  have hiff : ∀ a b : Bool, (a = true ↔ b = true) → a = b := by decide
  apply hiff
  rw [activeAnchorMask_eq_true, activeAnchorMask_eq_true]
  by_cases hi : i ∈ entranceEligibleCenters D clocks
  · simp only [eligibleEntranceClockTest, ClockTest.active, SampledActive, ite_eq_left hi]
  · have hnot : ¬ Eligible (fun j ↦ clocks (.inl j)) D.distance D.threshold
        (fun j ↦ clocks (.inr j)) D.start D.time i := by
      simpa [entranceEligibleCenters] using hi
    simp only [eligibleEntranceClockTest, ClockTest.active, SampledActive, hnot, false_and]

theorem entranceActiveVertices_erase_ineligible {ι : Type*} [Fintype ι]
    (D : ClockTest ι) (clocks : ι ⊕ ι → ℝ) :
    entranceActiveVertices (eligibleEntranceClockTest D clocks) clocks ∅ =
      entranceActiveVertices D clocks ∅ := by
  classical
  ext x
  rw [mem_entranceActiveVertices, mem_entranceActiveVertices]
  apply exists_congr
  intro i
  rw [activeAnchorMask_erase_ineligible]
  by_cases hi : i ∈ entranceEligibleCenters D clocks
  · simp only [eligibleEntranceClockTest, ite_eq_left hi]
  · have hnot : ¬ D.active (fun j ↦ clocks (.inl j)) (fun j ↦ clocks (.inr j)) i :=
      fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1⟩)
    simp only [activeAnchorMask_eq_true, hnot, and_false, false_and]

theorem goodEntranceCell_erase_ineligible {ι : Type*} [Fintype ι]
    (D : ClockTest ι) (clocks : ι ⊕ ι → ℝ) (center : Vertex) (step cap anchors routes : ℕ) :
    goodEntranceCell center step cap anchors routes (eligibleEntranceClockTest D clocks) clocks ↔
      goodEntranceCell center step cap anchors routes D clocks := by
  classical
  let D' := eligibleEntranceClockTest D clocks
  have hm : markedTerminals (entranceTestSquare center step) (entranceAnchorCore center step)
      D.field D'.nomination (activeAnchorMask D' clocks) =
    markedTerminals (entranceTestSquare center step) (entranceAnchorCore center step)
      D.field D.nomination (activeAnchorMask D clocks) := by
    ext a
    rw [mem_markedTerminals, mem_markedTerminals]
    apply and_congr_right
    intro _
    apply exists_congr
    intro i
    rw [activeAnchorMask_erase_ineligible]
    apply and_congr_right
    intro ha
    have hi : i ∈ entranceEligibleCenters D clocks :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((activeAnchorMask_eq_true D clocks i).mp ha).1⟩
    unfold terminalUses terminalUsesNominee
    simp only [D', eligibleEntranceClockTest, ite_eq_left hi]
  unfold goodEntranceCell
  change (_ ∧ anchors ≤ (markedTerminals (entranceTestSquare center step) (entranceAnchorCore center step)
    D.field D'.nomination (activeAnchorMask D' clocks)).card ∧ _) ↔ _
  rw [hm]
  rfl

theorem measurable_projectEntranceAtom {ι : Type*} (sites : Finset Vertex) (exterior : Config)
    (eligible : Finset ι) : Measurable (projectEntranceAtom sites exterior eligible) := by
  classical
  apply Measurable.prodMk
  · apply Measurable.of_eval
    intro i
    by_cases hi : i ∈ sites
    · simpa only [projectEntranceAtom, fill, dite_eq_left hi, Function.comp_def] using
        (measurable_pi_apply (⟨i, hi⟩ : sites)).comp measurable_fst
    · simpa only [projectEntranceAtom, fill, dite_eq_right hi] using
        (measurable_const : Measurable (fun _ : (sites → Pairing) × (ι → Option Vertex) ↦ exterior i))
  · apply Measurable.of_eval
    intro i
    by_cases hi : i ∈ eligible
    · simpa only [projectEntranceAtom, ite_eq_left hi, Function.comp_def] using (measurable_pi_apply i).comp
        (measurable_snd (α := sites → Pairing) (β := ι → Option Vertex))
    · simpa only [projectEntranceAtom, ite_eq_right hi] using
        (measurable_const : Measurable (fun _ : (sites → Pairing) × (ι → Option Vertex) ↦ (none : Option Vertex)))

private theorem entranceProjectedAtoms_full_measure {ι : Type*} [Fintype ι]
    (sites : Finset Vertex) (exterior : Config) (Q : ι → NominationSquare) (cap : ι → ℕ)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (c : ℝ≥0∞)
    (hcap : ∀ (x : sites → Pairing) i, (∑ y ∈ ((Q i).nominationTile (cap i)).sites,
      ((Q i).nominationTile (cap i)).siteMass q c (fill sites exterior x) y) ≤ 1)
    (eligible : Finset ι) :
    ((fieldNominationLaw sites exterior (fun i ↦ (Q i).nominationTile (cap i)) q hq c hcap).map
      (projectEntranceAtom sites exterior eligible))
      (entranceProjectedAtoms sites exterior Q eligible) = 1 := by
  classical
  let tiles i := (Q i).nominationTile (cap i)
  let N (i : ι) : Set (Option Vertex) := ↑(insert none ((Q i).rectangle.vertices.image some))
  let projection := projectEntranceAtom sites exterior eligible
  let μ := fieldNominationLaw sites exterior tiles q hq c hcap
  have hmeas := measurable_projectEntranceAtom (ι := ι) sites exterior eligible
  have hmA : MeasurableSet (↑(entranceProjectedAtoms sites exterior Q eligible) : Set (Config × (ι → Option Vertex))) :=
    (entranceProjectedAtoms sites exterior Q eligible).finite_toSet.measurableSet
  rw [Measure.map_apply hmeas hmA, fieldNominationLaw_apply_sections _ _ _ _ _ _ _ (hmeas hmA)]
  have hsection (x : sites → Pairing) :
      (nominationsLaw tiles q c (fill sites exterior x) (hcap x))
        (Prod.mk x ⁻¹' (projection ⁻¹' ↑(entranceProjectedAtoms sites exterior Q eligible))) = 1 := by
    have hsub : Set.univ.pi N ⊆
        Prod.mk x ⁻¹' (projection ⁻¹' ↑(entranceProjectedAtoms sites exterior Q eligible)) := by
      intro nom hn
      change (fill sites exterior x, fun i ↦ if i ∈ eligible then nom i else none) ∈
        entranceProjectedAtoms sites exterior Q eligible
      refine mem_entranceProjectedAtoms.mpr ⟨fun y hy ↦ fill_visible _ _ _ hy, ?_⟩
      intro i
      by_cases hi : i ∈ eligible
      · simpa only [ite_eq_left hi, N, Finset.mem_coe] using hn i (Set.mem_univ i)
      · simp only [ite_eq_right hi, Finset.mem_singleton]
    have hone : nominationsLaw tiles q c (fill sites exterior x) (hcap x) (Set.univ.pi N) = 1 := by
      rw [nominationsLaw, Measure.pi_pi]
      apply Finset.prod_eq_one
      intro i _
      let T := tiles i
      change (T.law q c (fill sites exterior x) (hcap x i)).toMeasure
        (↑(insert none (T.sites.image some)) : Set (Option Vertex)) = 1
      rw [PMF.toMeasure_apply_eq_one_iff _ (Finset.finite_toSet _).measurableSet]
      intro n hn
      unfold NominationTile.law at hn
      exact ((PMF.mem_support_ofFinset_iff _ _ n).mp hn).1
    exact le_antisymm ((measure_mono (Set.subset_univ _)).trans_eq measure_univ) (hone ▸ measure_mono hsub)
  calc
    _ = ∫⁻ _ : sites → Pairing, (1 : ℝ≥0∞) ∂(Measure.pi fun _ : sites ↦ pairingLaw q hq) :=
      lintegral_congr hsection
    _ = 1 := by simp

/-- A fixed-clock integral under the true field and nomination law is
exactly the finite sum of projected atoms used in the one-step estimate. -/
theorem lintegral_entranceProjectedAtoms {ι : Type*} [Fintype ι]
    (sites : Finset Vertex) (exterior : Config) (Q : ι → NominationSquare) (cap : ι → ℕ)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (c : ℝ≥0∞)
    (hcap : ∀ (x : sites → Pairing) i, (∑ y ∈ ((Q i).nominationTile (cap i)).sites,
      ((Q i).nominationTile (cap i)).siteMass q c (fill sites exterior x) y) ≤ 1)
    (eligible : Finset ι) (f : Config × (ι → Option Vertex) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ a, f (projectEntranceAtom sites exterior eligible a)
      ∂fieldNominationLaw sites exterior (fun i ↦ (Q i).nominationTile (cap i)) q hq c hcap) =
    ∑ a ∈ entranceProjectedAtoms sites exterior Q eligible,
      f a * entranceAtomWeight q hq sites (retainedEntranceTiles (fun i ↦ (Q i).nominationTile (cap i)) eligible)
        c a.1 a.2 := by
  classical
  let T (i : ι) := (Q i).nominationTile (cap i)
  let projection := projectEntranceAtom sites exterior eligible
  let μ := fieldNominationLaw sites exterior T q hq c hcap
  let ν := μ.map projection
  let atoms := entranceProjectedAtoms sites exterior Q eligible
  have hmeas := measurable_projectEntranceAtom (ι := ι) sites exterior eligible
  have hν : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  have hsupport : ν (atoms : Set _) = 1 :=
    entranceProjectedAtoms_full_measure sites exterior Q cap q hq c hcap eligible
  have hrestrict : ν.restrict (atoms : Set _) = ν := by
    apply Measure.restrict_eq_self_of_ae_mem
    exact (ae_mem_iff_measure_eq atoms.finite_toSet.measurableSet.nullMeasurableSet).mpr
      (hsupport.trans measure_univ.symm)
  rw [← lintegral_map hf hmeas, ← show ν = μ.map projection from rfl]
  calc
    _ = ∫⁻ a in atoms, f a ∂ν := by rw [hrestrict]
    _ = ∑ a ∈ atoms, f a * ν {a} := lintegral_finset atoms f
    _ = _ := by
      apply Finset.sum_congr rfl
      rintro ⟨ω, nom⟩ ha
      congr 1
      let x (v : sites) := ω v
      have hmask (i : ι) (hi : i ∉ eligible) : nom i = none := by
        simpa only [ite_eq_right hi, Finset.mem_singleton] using
          (mem_entranceProjectedAtoms.mp ha).2 i
      have hω : fill sites exterior x = ω := by
        funext v
        by_cases hv : v ∈ sites
        · simp only [fill, dite_eq_left hv, x]
        · exact (fill_visible _ _ _ hv).trans ((mem_entranceProjectedAtoms.mp ha).1 v hv).symm
      have hpre : projection ⁻¹' ({(ω, nom)} : Set _) =
          {x} ×ˢ ((eligible.restrict : (ι → Option Vertex) → eligible → Option Vertex) ⁻¹'
            ({fun i : eligible ↦ nom i.val} : Set (eligible → Option Vertex))) := by
        ext ⟨y, n⟩
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod, projection, projectEntranceAtom, Prod.mk.injEq]
        constructor
        · rintro ⟨h₁, h₂⟩
          refine ⟨?_, ?_⟩
          · funext v
            simpa only [fill, dite_eq_left v.property, x] using congrFun h₁ v.val
          · funext i
            simpa only [Finset.restrict, ite_eq_left i.property] using congrFun h₂ i.val
        · rintro ⟨rfl, he⟩
          refine ⟨hω, ?_⟩
          funext i
          by_cases hi : i ∈ eligible
          · simpa only [ite_eq_left hi, Finset.restrict] using congrFun he ⟨i, hi⟩
          · simp only [ite_eq_right hi, hmask i hi]
      rw [show ν = μ.map projection from rfl, Measure.map_apply hmeas (measurableSet_singleton _), hpre]
      simpa only [μ, T, hω] using
        entranceAtomWeight_eq_projected_exposure_atom q hq sites exterior T c hcap eligible x nom hmask

/-- Under the actual time evolution, first integrate the continuously
sampled clocks and use the finite eligible atom sum at each clock value. -/
theorem lintegral_finiteExposureLaw_projected_clock_first {ι : Type*} [Fintype ι]
    (sites : Finset Vertex) (exterior : Config) (Q : ι → NominationSquare) (cap : ι → ℕ)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (c : ℝ≥0∞)
    (hcap : ∀ (x : sites → Pairing) i, (∑ y ∈ ((Q i).nominationTile (cap i)).sites,
      ((Q i).nominationTile (cap i)).siteMass q c (fill sites exterior x) y) ≤ 1)
    (D : ClockTest ι) (hTime : D.start ≤ D.time) (hmono : Monotone D.threshold)
    (f : (Config × (ι → Option Vertex)) × (ι ⊕ ι → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ a, f (projectEntranceAtom sites exterior (entranceEligibleCenters D a.2.2) (a.1, a.2.1), a.2.2)
      ∂finiteExposureLaw sites exterior (fun i ↦ (Q i).nominationTile (cap i)) q hq c hcap) =
    ∫⁻ t, ∑ a ∈ entranceProjectedAtoms sites exterior Q (entranceEligibleCenters D t),
      f (a, t) * entranceAtomWeight q hq sites
        (retainedEntranceTiles (fun i ↦ (Q i).nominationTile (cap i)) (entranceEligibleCenters D t))
        c a.1 a.2 ∂clockLaw ι := by
  let T (i : ι) := (Q i).nominationTile (cap i)
  let K (a : ExposureOutcome ι sites) :=
    (projectEntranceAtom sites exterior (entranceEligibleCenters D a.2.2) (a.1, a.2.1), a.2.2)
  have hfield : Measurable (fun a : ExposureOutcome ι sites ↦ fill sites exterior a.1) := by
    have h := (measurable_fst : Measurable
      (Prod.fst : Config × (ι → Option Vertex) → Config)).comp
      (measurable_projectEntranceAtom (ι := ι) sites exterior ∅)
    exact h.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hK : Measurable K := by
    exact (hfield.prodMk (measurable_entrance_nomination_mask D hTime hmono)).prodMk
      (measurable_snd.comp measurable_snd)
  rw [show (fun a : ExposureOutcome ι sites ↦ f
      (projectEntranceAtom sites exterior (entranceEligibleCenters D a.2.2) (a.1, a.2.1), a.2.2)) = f ∘ K from rfl,
    lintegral_finiteExposureLaw_clock_first sites exterior T q hq c hcap (f ∘ K) (hf.comp hK)]
  apply lintegral_congr
  intro t
  exact lintegral_entranceProjectedAtoms sites exterior Q cap q hq c hcap
    (entranceEligibleCenters D t) (fun a ↦ f (a, t)) (hf.comp measurable_prodMk_right)

/-- An event on the projected physical atom and its clocks, read on
samples of the original finite exposure law. -/
noncomputable def projectedEntranceEvent {ι : Type*} [Fintype ι]
    (sites : Finset Vertex) (exterior : Config) (Q : ι → NominationSquare) (D : ClockTest ι)
    (P : Config × (ι → Option Vertex) → Set (ι ⊕ ι → ℝ)) : Set (ExposureOutcome ι sites) :=
  let project (a : ExposureOutcome ι sites) :=
    (projectEntranceAtom sites exterior (entranceEligibleCenters D a.2.2) (a.1, a.2.1), a.2.2)
  project ⁻¹' ⋃ atom ∈ entranceProjectedAtoms sites exterior Q Finset.univ, {atom} ×ˢ P atom

/-- The measure of a projected entrance event is the clock integral of
exact supported atom masses. The event can be tested with measurable clock
sections on the fixed finite physical catalog. -/
theorem finiteExposureLaw_projectedEntranceEvent {ι : Type*} [Fintype ι]
    (sites : Finset Vertex) (exterior : Config) (Q : ι → NominationSquare) (cap : ι → ℕ)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (c : ℝ≥0∞)
    (hcap : ∀ (x : sites → Pairing) i, (∑ y ∈ ((Q i).nominationTile (cap i)).sites,
      ((Q i).nominationTile (cap i)).siteMass q c (fill sites exterior x) y) ≤ 1)
    (D : ClockTest ι) (hTime : D.start ≤ D.time) (hmono : Monotone D.threshold)
    (P : Config × (ι → Option Vertex) → Set (ι ⊕ ι → ℝ)) (hP : ∀ a, MeasurableSet (P a)) :
    finiteExposureLaw sites exterior (fun i ↦ (Q i).nominationTile (cap i)) q hq c hcap
      (projectedEntranceEvent sites exterior Q D P) =
    ∫⁻ t, ∑ a ∈ (entranceProjectedAtoms sites exterior Q (entranceEligibleCenters D t)).filter
        (fun a ↦ t ∈ P a),
      entranceAtomWeight q hq sites
        (retainedEntranceTiles (fun i ↦ (Q i).nominationTile (cap i)) (entranceEligibleCenters D t))
        c a.1 a.2 ∂clockLaw ι := by
  classical
  let Atom := Config × (ι → Option Vertex)
  let T (i : ι) := (Q i).nominationTile (cap i)
  let catalog := entranceProjectedAtoms sites exterior Q (Finset.univ : Finset ι)
  let project (a : ExposureOutcome ι sites) :=
    (projectEntranceAtom sites exterior (entranceEligibleCenters D a.2.2) (a.1, a.2.1), a.2.2)
  let event : Set (Atom × (ι ⊕ ι → ℝ)) := ⋃ atom ∈ catalog, {atom} ×ˢ P atom
  have hmeasEvent : MeasurableSet event :=
    catalog.measurableSet_biUnion fun a _ ↦ (measurableSet_singleton a).prod (hP a)
  have hmeasProject : Measurable project := by
    have hfield : Measurable (fun a : ExposureOutcome ι sites ↦ fill sites exterior a.1) := by
      have h := (measurable_fst : Measurable (Prod.fst : Atom → Config)).comp
        (measurable_projectEntranceAtom (ι := ι) sites exterior ∅)
      exact h.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    exact (hfield.prodMk (measurable_entrance_nomination_mask D hTime hmono)).prodMk
      (measurable_snd.comp measurable_snd)
  let μ := finiteExposureLaw sites exterior T q hq c hcap
  have hI : Measurable (event.indicator (fun _ ↦ (1 : ℝ≥0∞))) := measurable_const.indicator hmeasEvent
  change μ (project ⁻¹' event) = _
  rw [← lintegral_indicator_one (hmeasProject hmeasEvent)]
  have heq : (project ⁻¹' event).indicator (1 : ExposureOutcome ι sites → ℝ≥0∞) =
      fun a ↦ event.indicator (fun _ ↦ (1 : ℝ≥0∞)) (project a) := rfl
  rw [heq, lintegral_finiteExposureLaw_projected_clock_first sites exterior Q cap q hq c hcap
    D hTime hmono _ hI]
  apply lintegral_congr
  intro t
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a ha
  have hau : a ∈ catalog := by
    rcases a with ⟨ω, nom⟩
    obtain ⟨hext, hnom⟩ := mem_entranceProjectedAtoms.mp ha
    refine mem_entranceProjectedAtoms.mpr ⟨hext, ?_⟩
    intro i
    by_cases hi : i ∈ entranceEligibleCenters D t
    · simpa only [ite_eq_left hi, ite_eq_left (Finset.mem_univ i)] using hnom i
    · have he : nom i = none := by simpa only [ite_eq_right hi, Finset.mem_singleton] using hnom i
      simp only [ite_eq_left (Finset.mem_univ i), he, Finset.mem_insert, true_or]
  have ht : (a,t) ∈ event ↔ t ∈ P a := by
    simp [event, hau]
  by_cases h : t ∈ P a
  · simp only [Set.indicator_of_mem (ht.mpr h), ite_eq_left h, one_mul]
  · simp only [Set.indicator_of_notMem (ht.not.mpr h), ite_eq_right h, zero_mul]

theorem finiteExposureLaw_ae_projectedEntranceEvent_iff {ι : Type*} [Fintype ι]
    (sites : Finset Vertex) (exterior : Config) (Q : ι → NominationSquare) (cap : ι → ℕ)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (c : ℝ≥0∞)
    (hcap : ∀ (x : sites → Pairing) i, (∑ y ∈ ((Q i).nominationTile (cap i)).sites,
      ((Q i).nominationTile (cap i)).siteMass q c (fill sites exterior x) y) ≤ 1)
    (D : ClockTest ι) (hTime : D.start ≤ D.time) (hmono : Monotone D.threshold)
    (P : Config × (ι → Option Vertex) → Set (ι ⊕ ι → ℝ)) :
    ∀ᵐ a ∂finiteExposureLaw sites exterior (fun i ↦ (Q i).nominationTile (cap i)) q hq c hcap,
      a ∈ projectedEntranceEvent sites exterior Q D P ↔
        a.2.2 ∈ P (projectEntranceAtom sites exterior (entranceEligibleCenters D a.2.2) (a.1, a.2.1)) := by
  classical
  let μ := finiteExposureLaw sites exterior (fun i ↦ (Q i).nominationTile (cap i)) q hq c hcap
  let full := projectedEntranceEvent sites exterior Q D (fun _ ↦ Set.univ)
  have he : μ full = 1 := by
    rw [show μ full = _ from finiteExposureLaw_projectedEntranceEvent sites exterior Q cap q hq c hcap
      D hTime hmono (fun _ ↦ Set.univ) (fun _ ↦ MeasurableSet.univ)]
    have hsum (t : ι ⊕ ι → ℝ) :
        ∑ a ∈ (entranceProjectedAtoms sites exterior Q (entranceEligibleCenters D t)).filter
          (fun _ ↦ t ∈ (Set.univ : Set (ι ⊕ ι → ℝ))),
          entranceAtomWeight q hq sites
            (retainedEntranceTiles (fun i ↦ (Q i).nominationTile (cap i)) (entranceEligibleCenters D t))
            c a.1 a.2 = 1 := by
      simpa using (lintegral_entranceProjectedAtoms sites exterior Q cap q hq c hcap
        (entranceEligibleCenters D t) (fun _ ↦ 1) measurable_const).symm
    calc
      _ = ∫⁻ _ : ι ⊕ ι → ℝ, (1 : ℝ≥0∞) ∂clockLaw ι := by
        apply lintegral_congr
        intro t
        simpa using hsum t
      _ = 1 := by simp
  have hm : MeasurableSet full := by
    let Atom := Config × (ι → Option Vertex)
    let mask (a : ExposureOutcome ι sites) :=
      projectEntranceAtom sites exterior (entranceEligibleCenters D a.2.2) (a.1, a.2.1)
    have hfield : Measurable (fun a : ExposureOutcome ι sites ↦ fill sites exterior a.1) := by
      have h := (measurable_fst : Measurable (Prod.fst : Atom → Config)).comp
        (measurable_projectEntranceAtom (ι := ι) sites exterior ∅)
      exact h.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    have hmask : Measurable mask := hfield.prodMk (measurable_entrance_nomination_mask D hTime hmono)
    have heq : full = mask ⁻¹' ↑(entranceProjectedAtoms sites exterior Q (Finset.univ : Finset ι)) := by
      ext a
      simp [full, projectedEntranceEvent, mask]
    rw [heq]
    exact hmask (entranceProjectedAtoms sites exterior Q Finset.univ).finite_toSet.measurableSet
  have hae : ∀ᵐ a ∂μ, a ∈ full :=
    (ae_mem_iff_measure_eq hm.nullMeasurableSet).mpr (he.trans measure_univ.symm)
  filter_upwards [hae] with a ha
  have hmember : projectEntranceAtom sites exterior (entranceEligibleCenters D a.2.2) (a.1, a.2.1) ∈
      entranceProjectedAtoms sites exterior Q (Finset.univ : Finset ι) := by
    simpa [full, projectedEntranceEvent] using ha
  simp [projectedEntranceEvent, hmember]

/-- Before eligibility is read, every nonempty physical nomination is in
the corresponding tile's support. -/
theorem finiteExposureLaw_ae_nomination_in_tile {ι : Type*} [Fintype ι]
    (sites : Finset Vertex) (exterior : Config) (Q : ι → NominationSquare) (cap : ι → ℕ)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (c : ℝ≥0∞)
    (hcap : ∀ (x : sites → Pairing) i, (∑ y ∈ ((Q i).nominationTile (cap i)).sites,
      ((Q i).nominationTile (cap i)).siteMass q c (fill sites exterior x) y) ≤ 1) :
    ∀ᵐ a ∂finiteExposureLaw sites exterior (fun i ↦ (Q i).nominationTile (cap i)) q hq c hcap,
      ∀ i x, a.2.1 i = some x → x ∈ (Q i).rectangle.vertices := by
  classical
  let T (i : ι) := (Q i).nominationTile (cap i)
  let μ := finiteExposureLaw sites exterior T q hq c hcap
  let ν := fieldNominationLaw sites exterior T q hq c hcap
  let R (a : ExposureOutcome ι sites) := (a.1, a.2.1)
  let projection := projectEntranceAtom sites exterior (Finset.univ : Finset ι)
  let catalog := entranceProjectedAtoms sites exterior Q (Finset.univ : Finset ι)
  have hR : Measurable R := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hmap : μ.map R = ν := by
    change μ.map (Prod.fst ∘ MeasurableEquiv.prodAssoc.symm) = ν
    rw [← Measure.map_map measurable_fst MeasurableEquiv.prodAssoc.symm.measurable,
      finiteExposureLaw_clock_first, Measure.map_fst_prod, measure_univ, one_smul]
  have hproj : Measurable projection := measurable_projectEntranceAtom sites exterior _
  have hmeas : MeasurableSet (↑catalog : Set (Config × (ι → Option Vertex))) := catalog.finite_toSet.measurableSet
  have hone : μ ((projection ∘ R) ⁻¹' ↑catalog) = 1 := by
    rw [← Measure.map_apply (hproj.comp hR) hmeas, ← Measure.map_map hproj hR, hmap]
    exact entranceProjectedAtoms_full_measure sites exterior Q cap q hq c hcap _
  have hae := (ae_mem_iff_measure_eq ((hproj.comp hR) hmeas).nullMeasurableSet).mpr
    (hone.trans (measure_univ (μ := μ)).symm)
  filter_upwards [hae] with a ha i x hx
  have hm : (fill sites exterior a.1, a.2.1) ∈ catalog := by
    simpa only [Set.mem_preimage, Function.comp_def, projection, R, projectEntranceAtom,
      Finset.mem_univ, ite_true, Finset.mem_coe] using ha
  have h := (mem_entranceProjectedAtoms.mp hm).2 i
  simpa only [ite_eq_left (Finset.mem_univ i), hx, Finset.mem_insert, Option.some_ne_none,
    false_or, Finset.mem_image, Option.some.injEq, exists_eq_right] using h

end Lorentz.Exposure
