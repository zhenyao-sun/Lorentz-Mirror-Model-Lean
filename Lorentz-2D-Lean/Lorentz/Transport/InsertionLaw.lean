module

public import Lorentz.Transport.LocalComparison

@[expose] public section

namespace Lorentz.Transport

open MeasureTheory ProbabilityTheory Lorentz.Exposure Network.PhysicalEnergy
open scoped ENNReal

variable {ι : Type*}

/-- Nominations are sampled at the starting time only for centers whose
lifetime survives that time. All centers still carry their original clocks. -/
noncomputable def insertionRetainedCenters [Fintype ι] (S : ℝ) (t : ι ⊕ ι → ℝ) : Finset ι :=
  open Classical in Finset.univ.filter fun i => S < t (.inl i)

noncomputable def retainInsertionNominations (retained : Finset ι) (n : ι → Option Vertex) :
    ι → Option Vertex :=
  open Classical in fun i => if i ∈ retained then n i else none

noncomputable def insertionSampledOutcome [Fintype ι] {sites : Finset Vertex} (S : ℝ)
    (o : ExposureOutcome ι sites) : ExposureOutcome ι sites :=
  (o.1, retainInsertionNominations (insertionRetainedCenters S o.2.2) o.2.1, o.2.2)

theorem measurable_insertionRetainedCenters [Fintype ι] [MeasurableSpace (Finset ι)]
    [MeasurableSingletonClass (Finset ι)] (S : ℝ) : Measurable (insertionRetainedCenters (ι := ι) S) := by
  classical
  apply measurable_to_countable'
  intro R
  have hset : insertionRetainedCenters (ι := ι) S ⁻¹' {R} =
      ⋂ i : ι, {t | (i ∈ R ↔ S < t (.inl i))} := by
    ext t
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro rfl i
      simp [insertionRetainedCenters]
    · intro h
      ext i
      simpa [insertionRetainedCenters] using (h i).symm
  rw [hset]
  refine MeasurableSet.iInter fun i => ?_
  have hlt : MeasurableSet {t : ι ⊕ ι → ℝ | S < t (.inl i)} :=
    measurableSet_lt measurable_const (measurable_pi_apply (.inl i : ι ⊕ ι))
  by_cases h : i ∈ R
  · simpa [h] using hlt
  · simp only [h, false_iff]
    exact hlt.compl

theorem measurable_insertionSampledOutcome [Fintype ι] {sites : Finset Vertex} (S : ℝ) :
    Measurable (insertionSampledOutcome (ι := ι) (sites := sites) S) := by
  refine measurable_fst.prodMk ((Measurable.of_eval fun i => ?_).prodMk
    (measurable_snd.comp measurable_snd))
  have hc : Measurable fun o : ExposureOutcome ι sites => o.2.2 (.inl i) :=
    (measurable_pi_apply _).comp (measurable_snd.comp measurable_snd)
  have hn : Measurable fun o : ExposureOutcome ι sites => o.2.1 i :=
    (measurable_pi_apply _).comp (measurable_fst.comp measurable_snd)
  change Measurable fun o : ExposureOutcome ι sites =>
    retainInsertionNominations (insertionRetainedCenters S o.2.2) o.2.1 i
  simpa [retainInsertionNominations, insertionRetainedCenters] using
    (Measurable.ite (measurableSet_lt measurable_const hc) hn (measurable_const (a := none)))

/-- Dropping the unused nominations changes neither the activity mask nor
any part of the actual finite energy sample at a later time. -/
theorem squareSample_insertionSampledOutcome [Fintype ι] (sites inside : Finset Vertex)
    (exterior : Config) (window : Finset ι) (distance : ι → ι → ℝ) (g : ℝ → ℝ)
    (S s α : ℝ) (hs : S ≤ s) (o : ExposureOutcome ι sites) :
    SquareSample.fromExposure sites inside exterior window distance g S s α (insertionSampledOutcome S o) =
      SquareSample.fromExposure sites inside exterior window distance g S s α o := by
  classical
  let retained := insertionRetainedCenters S o.2.2
  let trimmed := retainInsertionNominations retained o.2.1
  let clocks := o.2.2
  let ω := fill sites exterior o.1
  have hnom (i : ι) (he : Eligible (fun j => clocks (.inl j)) distance g
      (fun j => clocks (.inr j)) S s i) : trimmed i = o.2.1 i := by
    have hi : i ∈ retained := by
      simpa [retained, insertionRetainedCenters, clocks] using hs.trans_lt he.1
    simp [trimmed, retainInsertionNominations, hi]
  have hactive (i : ι) :
      SampledActive (fun j => clocks (.inl j)) distance g (fun j => clocks (.inr j)) S s α trimmed ω inside i ↔
      SampledActive (fun j => clocks (.inl j)) distance g (fun j => clocks (.inr j)) S s α o.2.1 ω inside i := by
    unfold SampledActive
    constructor <;> rintro ⟨he, x, hx, hni, hr⟩
    · exact ⟨he, x, hx, (hnom i he).symm.trans hni, hr⟩
    · exact ⟨he, x, hx, (hnom i he).trans hni, hr⟩
  have hset : sampledActiveVertices window clocks distance g S s α trimmed ω inside =
      sampledActiveVertices window clocks distance g S s α o.2.1 ω inside := by
    refine Finset.Subset.antisymm ?_ ?_
    · intro v hv
      obtain ⟨i, hi, hn⟩ := Finset.mem_biUnion.mp hv
      obtain ⟨hw, he⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨hw, (hactive i).mp he⟩,
        (hnom i he.1) ▸ hn⟩
    · intro v hv
      obtain ⟨i, hi, hn⟩ := Finset.mem_biUnion.mp hv
      obtain ⟨hw, he⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨hw, (hactive i).mpr he⟩,
        (hnom i he.1).symm ▸ hn⟩
  unfold SquareSample.fromExposure insertionSampledOutcome
  change SquareSample.mk _ (Finset.univ.filter fun v => v.val ∈
      sampledActiveVertices window clocks distance g S s α trimmed ω inside) =
    SquareSample.mk _ (Finset.univ.filter fun v => v.val ∈
      sampledActiveVertices window clocks distance g S s α o.2.1 ω inside)
  rw [hset]

/-- The projected law for insertion records has exactly the same physical
energy marginal as the original finite exposure law at a later time. -/
theorem insertionSampledLaw_physicalEnergyLaw [Fintype ι] (sites inside : Finset Vertex)
    (exterior : Config) (tile : ι → NominationTile) (q : ℝ) (hq : 0 < q ∧ q < 1) (mass : ℝ≥0∞)
    (hcap : ∀ (x : sites → Pairing) i,
      (∑ y ∈ (tile i).sites, (tile i).siteMass q mass (fill sites exterior x) y) ≤ 1)
    (window : Finset ι) (distance : ι → ι → ℝ) (g : ℝ → ℝ) (S s α : ℝ)
    (hstart : S ≤ s) (hmono : Monotone g) (hg : 0 ≤ g s) (hα : 0 ≤ α) :
    ((finiteExposureLaw sites exterior tile q hq mass hcap).map (insertionSampledOutcome S)).map
      (SquareSample.fromExposure sites inside exterior window distance g S s α) =
      physicalEnergyLaw sites inside exterior tile q hq mass hcap window distance g S s α := by
  rw [Measure.map_map (SquareSample.measurable_fromExposure sites inside exterior window distance g S s α
    hstart hmono hg hα) (measurable_insertionSampledOutcome S)]
  have he : SquareSample.fromExposure sites inside exterior window distance g S s α ∘ insertionSampledOutcome S =
      SquareSample.fromExposure sites inside exterior window distance g S s α := by
    funext o
    exact squareSample_insertionSampledOutcome sites inside exterior window distance g S s α hstart o
  rw [he]
  rfl

/-- Physical iid weight and the product of nomination weights for exactly
the centers retained by the initial clock test. -/
noncomputable def insertionAtomWeight {sites : Finset Vertex} (exterior : Config)
    (tile : ι → NominationTile) (q : ℝ) (mass : ℝ≥0∞) (retained : Finset ι)
    (x : sites → Pairing) (nom : ι → Option Vertex) : ℝ≥0∞ :=
  (∏ v : sites, pairingWeight q (x v)) *
    ∏ i : retained, (tile i.val).mass q mass (fill sites exterior x) (nom i.val)

private theorem nominationsLaw_retained_cylinder [Fintype ι] (tile : ι → NominationTile)
    (q : ℝ) (mass : ℝ≥0∞) (ω : Config)
    (hcap : ∀ i, (∑ y ∈ (tile i).sites, (tile i).siteMass q mass ω y) ≤ 1)
    (retained : Finset ι) (nom : ι → Option Vertex)
    (hsupp : ∀ i ∉ retained, nom i = none) :
    nominationsLaw tile q mass ω hcap (retainInsertionNominations retained ⁻¹' {nom}) =
      ∏ i : retained, (tile i.val).mass q mass ω (nom i.val) := by
  classical
  have he : retainInsertionNominations retained ⁻¹' {nom} = (retained.restrict : (ι → Option Vertex) → (retained → Option Vertex)) ⁻¹' {retained.restrict nom} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      funext i
      simpa [retainInsertionNominations, i.property] using congrFun h i.val
    · intro h
      funext i
      by_cases hi : i ∈ retained
      · simpa [retainInsertionNominations, hi] using congrFun h ⟨i, hi⟩
      · simp [retainInsertionNominations, hi, hsupp i hi]
  have hm : Measurable (retained.restrict : (ι → Option Vertex) → (retained → Option Vertex)) :=
    Measurable.of_eval fun i => measurable_pi_apply i.val
  rw [he, ← Measure.map_apply hm (measurableSet_singleton _), nominationsLaw_map_restrict,
    Measure.pi_singleton]
  exact Finset.prod_congr rfl fun i _ => by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), NominationTile.law_apply]
    rfl

/-- The projected finite exposure record has the exact retained-nomination
atom weight on a clock fiber. No unused nomination weight enters it. -/
theorem insertionSampledLaw_atom_clock [Fintype ι] (sites : Finset Vertex) (exterior : Config)
    (tile : ι → NominationTile) (q : ℝ) (hq : 0 < q ∧ q < 1) (mass : ℝ≥0∞)
    (hcap : ∀ (x : sites → Pairing) i,
      (∑ y ∈ (tile i).sites, (tile i).siteMass q mass (fill sites exterior x) y) ≤ 1)
    (S : ℝ) (retained : Finset ι) (x : sites → Pairing) (nom : ι → Option Vertex)
    (hsupp : ∀ i ∉ retained, nom i = none) (C : Set (ι ⊕ ι → ℝ)) (hC : MeasurableSet C)
    (hfiber : ∀ t ∈ C, insertionRetainedCenters S t = retained) :
    ((finiteExposureLaw sites exterior tile q hq mass hcap).map (insertionSampledOutcome S))
      ({x} ×ˢ ({nom} ×ˢ C)) = insertionAtomWeight exterior tile q mass retained x nom * clockLaw ι C := by
  let P := retainInsertionNominations retained ⁻¹' ({nom} : Set (ι → Option Vertex))
  have hP : MeasurableSet P := (Set.to_countable _).measurableSet
  have he : insertionSampledOutcome S ⁻¹' ({x} ×ˢ ({nom} ×ˢ C)) = {x} ×ˢ (P ×ˢ C) := by
    ext o
    change (o.1 = x ∧ (retainInsertionNominations (insertionRetainedCenters S o.2.2) o.2.1 = nom ∧ o.2.2 ∈ C)) ↔
      o.1 = x ∧ (o.2.1 ∈ P ∧ o.2.2 ∈ C)
    constructor
    · rintro ⟨hx, hn, ht⟩
      refine ⟨hx, ?_, ht⟩
      change retainInsertionNominations retained o.2.1 = nom
      rwa [hfiber _ ht] at hn
    · rintro ⟨hx, hn, ht⟩
      refine ⟨hx, ?_, ht⟩
      rw [hfiber _ ht]
      exact hn
  rw [Measure.map_apply (measurable_insertionSampledOutcome S)
    ((measurableSet_singleton x).prod ((measurableSet_singleton nom).prod hC)), he]
  rw [finiteExposureLaw, Measure.bind_apply ((measurableSet_singleton x).prod (hP.prod hC))
    (measurable_of_finite _).aemeasurable]
  simp_rw [Measure.prod_prod]
  let W := (∏ i : retained, (tile i.val).mass q mass (fill sites exterior x) (nom i.val)) * clockLaw ι C
  have hfun : (fun y : sites → Pairing => (Measure.dirac y) {x} *
      (nominationsLaw tile q mass (fill sites exterior y) (hcap y) P * clockLaw ι C)) =
      ({x} : Set (sites → Pairing)).indicator (fun _ => W) := by
    funext y
    by_cases hy : y = x
    · subst y
      simp [P, W, nominationsLaw_retained_cylinder tile q mass (fill sites exterior x) (hcap x) retained nom hsupp]
    · simp [hy, Measure.dirac_apply' _ (measurableSet_singleton _)]
  rw [hfun, lintegral_indicator_const (measurableSet_singleton x), Measure.pi_singleton]
  simp only [pairingLaw_singleton, insertionAtomWeight, W]
  ac_rfl

private theorem insertionPhysicalWeight_le {sites : Finset Vertex} (q : ℝ) (hq : 0 < q ∧ q < 1)
    (x₀ x₁ : sites → Pairing) (w : sites) (h : ∀ v, v ≠ w → x₀ v = x₁ v) :
    (∏ v : sites, pairingWeight q (x₀ v)) ≤ finiteEnergy q * (∏ v : sites, pairingWeight q (x₁ v)) := by
  classical
  have hprod : ∏ v ∈ (Finset.univ : Finset sites).erase w, pairingWeight q (x₀ v) =
      ∏ v ∈ (Finset.univ : Finset sites).erase w, pairingWeight q (x₁ v) := by
    exact Finset.prod_congr rfl fun v hv => congrArg (pairingWeight q) (h v (Finset.mem_erase.mp hv).1)
  rw [← Finset.mul_prod_erase _ (fun v => pairingWeight q (x₀ v)) (Finset.mem_univ w),
    ← Finset.mul_prod_erase _ (fun v => pairingWeight q (x₁ v)) (Finset.mem_univ w), hprod, ← mul_assoc]
  exact mul_le_mul' (pairingWeight_le_finiteEnergy_mul q hq _ _) le_rfl

private theorem insertionFill_agree_retained_tile {sites : Finset Vertex} (exterior : Config)
    (tile : ι → NominationTile) (retained : Finset ι) (x₀ x₁ : sites → Pairing) (w : sites)
    (h : ∀ v, v ≠ w → x₀ v = x₁ v) (htile : ∀ i ∈ retained, w.val ∉ (tile i).sites)
    (i : retained) (v : Vertex) (hv : v ∈ (tile i.val).sites) :
    fill sites exterior x₀ v = fill sites exterior x₁ v := by
  by_cases hs : v ∈ sites
  · have hn : (⟨v, hs⟩ : sites) ≠ w := by
      intro he
      exact htile i.val i.property (congrArg Subtype.val he ▸ hv)
    simp [fill, hs, h _ hn]
  · simp [fill, hs]

/-- The physical switch costs the finite-energy factor in the exact
sampled law, provided it misses the retained nomination tiles. -/
theorem insertionAtomWeight_switch_le {sites : Finset Vertex} (exterior : Config)
    (tile : ι → NominationTile) (q : ℝ) (hq : 0 < q ∧ q < 1) (mass : ℝ≥0∞) (retained : Finset ι)
    (x₀ x₁ : sites → Pairing) (w : sites) (h : ∀ v, v ≠ w → x₀ v = x₁ v)
    (htile : ∀ i ∈ retained, w.val ∉ (tile i).sites) (nom : ι → Option Vertex) :
    insertionAtomWeight exterior tile q mass retained x₀ nom ≤
      finiteEnergy q * insertionAtomWeight exterior tile q mass retained x₁ nom := by
  have hn : (∏ i : retained, (tile i.val).mass q mass (fill sites exterior x₀) (nom i.val)) =
      ∏ i : retained, (tile i.val).mass q mass (fill sites exterior x₁) (nom i.val) := by
    exact Finset.prod_congr rfl fun i _ => (tile i.val).mass_congr_on_sites q mass _ _
      (insertionFill_agree_retained_tile exterior tile retained x₀ x₁ w h htile i) _
  unfold insertionAtomWeight
  rw [hn, ← mul_assoc]
  exact mul_le_mul' (insertionPhysicalWeight_le q hq x₀ x₁ w h) le_rfl

@[simp] theorem insertionRetainedCenters_shift [Fintype ι] (S : ℝ) (i : ι) (t : ι ⊕ ι → ℝ) :
    insertionRetainedCenters S (insertionClockShift i t) = insertionRetainedCenters S t := by
  classical
  ext j
  simp [insertionRetainedCenters, insertionClockShift]

/-- The translated clock measure of the actual retained-nomination atom
is dominated by its completed atom with the specified clock density factor. -/
theorem insertionSampledAtom_shift_measure_le [Fintype ι] {sites : Finset Vertex}
    (exterior : Config) (tile : ι → NominationTile) (q : ℝ) (hq : 0 < q ∧ q < 1) (mass : ℝ≥0∞)
    (retained : Finset ι) (x₀ x₁ : sites → Pairing) (w : sites) (h : ∀ v, v ≠ w → x₀ v = x₁ v)
    (htile : ∀ i ∈ retained, w.val ∉ (tile i).sites) (nom : ι → Option Vertex) (i : ι) :
    Measure.map (insertionClockShift i) (insertionAtomWeight exterior tile q mass retained x₀ nom • clockLaw ι) ≤
      (finiteEnergy q * (32 : ℝ≥0∞) ^ (4000 : ℕ)) •
        (insertionAtomWeight exterior tile q mass retained x₁ nom • clockLaw ι) := by
  rw [Measure.map_smul _ (measurable_insertionClockShift i).aemeasurable]
  intro C
  simp only [Measure.smul_apply, smul_eq_mul]
  have hc := insertion_clockLaw_shift_le i C
  simp only [Measure.smul_apply, smul_eq_mul] at hc
  have hw := insertionAtomWeight_switch_le exterior tile q hq mass retained x₀ x₁ w h htile nom
  calc
    _ ≤ (finiteEnergy q * insertionAtomWeight exterior tile q mass retained x₁ nom) *
      ((32 : ℝ≥0∞) ^ (4000 : ℕ) * clockLaw ι C) := mul_le_mul' hw hc
    _ = _ := by ac_rfl

open Classical in
/-- Sum all input nominees for a single cleared center on an actual retained
atom. Other retained tile weights are identical, even when the surrounding
finite sample carries many unused nomination coordinates. -/
theorem insertionSampledAtom_clear_sum_le {sites : Finset Vertex}
    (exterior : Config) (tile : ι → NominationTile) (q : ℝ) (hq : 0 < q ∧ q < 1) (mass : ℝ≥0∞)
    (retained : Finset ι) (x₀ x₁ : sites → Pairing) (w : sites) (h : ∀ v, v ≠ w → x₀ v = x₁ v)
    (htile : ∀ i ∈ retained, w.val ∉ (tile i).sites) (nom : ι → Option Vertex) (i : retained)
    (restored : Finset (Option Vertex)) (hsub : restored ⊆ insert none ((tile i.val).sites.image some))
    (hold : (∑ y ∈ (tile i.val).sites, (tile i.val).siteMass q mass (fill sites exterior x₀) y) ≤ 1)
    (hnew : (∑ y ∈ (tile i.val).sites, (tile i.val).siteMass q mass (fill sites exterior x₁) y) ≤ 1/2) :
    (∑ k ∈ restored, insertionAtomWeight exterior tile q mass retained x₀ (Function.update nom i.val k)) ≤
      (2 * finiteEnergy q) * insertionAtomWeight exterior tile q mass retained x₁ (Function.update nom i.val none) := by
  classical
  let p₀ := ∏ v : sites, pairingWeight q (x₀ v)
  let p₁ := ∏ v : sites, pairingWeight q (x₁ v)
  let W := ∏ j ∈ (Finset.univ : Finset retained).erase i,
    (tile j.val).mass q mass (fill sites exterior x₁) (nom j.val)
  have hweights (x : sites → Pairing) (hv : ∀ j : retained, ∀ v ∈ (tile j.val).sites,
      fill sites exterior x v = fill sites exterior x₁ v) (k : Option Vertex) :
    (∏ j : retained, (tile j.val).mass q mass (fill sites exterior x) (Function.update nom i.val k j.val)) =
      (tile i.val).mass q mass (fill sites exterior x) k * W := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (fun he => (Finset.mem_erase.mp hj).1 (Subtype.ext he))]
    exact (tile j.val).mass_congr_on_sites q mass _ _ (hv j) _
  have hex₀ := hweights x₀ (insertionFill_agree_retained_tile exterior tile retained x₀ x₁ w h htile)
  have hex₁ := hweights x₁ (fun _ _ _ => rfl) none
  unfold insertionAtomWeight
  simp_rw [hex₀, hex₁]
  change (∑ k ∈ restored, p₀ * ((tile i.val).mass q mass (fill sites exterior x₀) k * W)) ≤
    (2 * finiteEnergy q) * (p₁ * ((tile i.val).mass q mass (fill sites exterior x₁) none * W))
  rw [← Finset.mul_sum, ← Finset.sum_mul]
  calc
    _ ≤ (finiteEnergy q * p₁) * ((2 * (tile i.val).mass q mass (fill sites exterior x₁) none) * W) :=
      mul_le_mul' (insertionPhysicalWeight_le q hq x₀ x₁ w h) (mul_le_mul'
        ((tile i.val).restoredMass_le q mass _ _ restored hsub hold hnew) le_rfl)
    _ = _ := by ac_rfl

open Classical in
/-- The cleared-center comparison on the actual joint finite-exposure law,
restricted to any measurable clock event in a fixed sampled-center fiber. -/
theorem insertionSampledLaw_clear_atom_clock [Fintype ι] {sites : Finset Vertex}
    (exterior : Config) (tile : ι → NominationTile) (q : ℝ) (hq : 0 < q ∧ q < 1) (mass : ℝ≥0∞)
    (hcap : ∀ (x : sites → Pairing) i,
      (∑ y ∈ (tile i).sites, (tile i).siteMass q mass (fill sites exterior x) y) ≤ 1)
    (S : ℝ) (retained : Finset ι) (x₀ x₁ : sites → Pairing) (w : sites) (h : ∀ v, v ≠ w → x₀ v = x₁ v)
    (htile : ∀ i ∈ retained, w.val ∉ (tile i).sites) (nom : ι → Option Vertex)
    (hsupp : ∀ i ∉ retained, nom i = none) (i : retained)
    (restored : Finset (Option Vertex)) (hsub : restored ⊆ insert none ((tile i.val).sites.image some))
    (hnew : (∑ y ∈ (tile i.val).sites, (tile i.val).siteMass q mass (fill sites exterior x₁) y) ≤ 1/2)
    (C : Set (ι ⊕ ι → ℝ)) (hC : MeasurableSet C)
    (hfiber : ∀ t ∈ C, insertionRetainedCenters S t = retained) :
    let law := (finiteExposureLaw sites exterior tile q hq mass hcap).map (insertionSampledOutcome S)
    (∑ k ∈ restored, law ({x₀} ×ˢ ({Function.update nom i.val k} ×ˢ C))) ≤
      (2 * finiteEnergy q) * law ({x₁} ×ˢ ({Function.update nom i.val none} ×ˢ C)) := by
  classical
  dsimp only
  have hsupp' (k : Option Vertex) (j : ι) (hj : j ∉ retained) : Function.update nom i.val k j = none := by
    have hne : j ≠ i.val := by
      intro he
      exact hj (he.symm ▸ i.property)
    rw [Function.update_of_ne hne]
    exact hsupp j hj
  rw [insertionSampledLaw_atom_clock sites exterior tile q hq mass hcap S retained x₁ _ (hsupp' none) C hC hfiber]
  simp_rw [insertionSampledLaw_atom_clock sites exterior tile q hq mass hcap S retained x₀ _ (hsupp' _) C hC hfiber]
  rw [← Finset.sum_mul, ← mul_assoc]
  exact mul_le_mul' (insertionSampledAtom_clear_sum_le exterior tile q hq mass retained x₀ x₁ w h htile nom i
    restored hsub (hcap x₀ i.val) hnew) le_rfl

/-- The shifted branches that have the same completed physical atom sum
without a factor for the number of centers. The completed inverse supplies
measurable, disjoint fibers for the translated coordinate. -/
theorem insertionSampledAtom_shift_partition_le [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {sites : Finset Vertex}
    (exterior : Config) (tile : ι → NominationTile) (q : ℝ) (hq : 0 < q ∧ q < 1) (mass : ℝ≥0∞)
    (retained : Finset ι) (old : ι → sites → Pairing) (new : sites → Pairing) (w : ι → sites)
    (h : ∀ i v, v ≠ w i → old i v = new v)
    (htile : ∀ i j, j ∈ retained → (w i).val ∉ (tile j).sites) (nom : ι → Option Vertex)
    (source : ι → Set (ι ⊕ ι → ℝ)) (recover : (ι ⊕ ι → ℝ) → ι) (hm : Measurable recover)
    (hrecovers : ∀ i, source i ⊆ insertionClockShift i ⁻¹' (recover ⁻¹' {i})) :
    Measure.sum (fun i =>
      ((insertionAtomWeight exterior tile q mass retained (old i) nom • clockLaw ι).restrict (source i)).map
        (insertionClockShift i)) ≤
      (finiteEnergy q * (32 : ℝ≥0∞) ^ (4000 : ℕ)) •
        (insertionAtomWeight exterior tile q mass retained new nom • clockLaw ι) := by
  let μ : Measure (ι ⊕ ι → ℝ) :=
    (finiteEnergy q * (32 : ℝ≥0∞) ^ (4000 : ℕ)) •
      (insertionAtomWeight exterior tile q mass retained new nom • clockLaw ι)
  let U (i : ι) := recover ⁻¹' {i}
  have hU (i : ι) : MeasurableSet (U i) := hm (measurableSet_singleton i)
  have hdisj : Pairwise (fun i j => Disjoint (U i) (U j)) := by
    intro i j hne
    refine Set.disjoint_left.mpr fun v hi hj => hne ?_
    exact (Set.mem_singleton_iff.mp hi).symm.trans (Set.mem_singleton_iff.mp hj)
  have hcover : (⋃ i, U i) = Set.univ := by
    ext v
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨recover v, rfl⟩
  have hpart : Measure.sum (fun i => μ.restrict (U i)) = μ := by
    rw [← Measure.restrict_iUnion hdisj hU, hcover, Measure.restrict_univ]
  have hbranch (i : ι) :
      ((insertionAtomWeight exterior tile q mass retained (old i) nom • clockLaw ι).restrict (source i)).map
        (insertionClockShift i) ≤ μ.restrict (U i) := by
    calc
      _ ≤ ((insertionAtomWeight exterior tile q mass retained (old i) nom • clockLaw ι).restrict
          (insertionClockShift i ⁻¹' U i)).map (insertionClockShift i) :=
        Measure.map_mono (Measure.restrict_mono_set _ (hrecovers i)) (measurable_insertionClockShift i)
      _ = ((insertionAtomWeight exterior tile q mass retained (old i) nom • clockLaw ι).map
          (insertionClockShift i)).restrict (U i) :=
        (Measure.restrict_map (measurable_insertionClockShift i) (hU i)).symm
      _ ≤ _ := Measure.restrict_mono_measure
        (insertionSampledAtom_shift_measure_le exterior tile q hq mass retained (old i) new (w i) (h i) (htile i) nom i) _
  change _ ≤ μ
  rw [← hpart]
  refine Measure.le_iff.mpr fun C hC => ?_
  simp only [Measure.sum_apply _ hC]
  exact ENNReal.tsum_le_tsum fun i => hbranch i C

/-- The actual projected law restricted to a physical and nomination atom
is the weighted clock law on its measurable sampled-center fiber. -/
theorem insertionSampledLaw_atom_measure [Fintype ι] (sites : Finset Vertex) (exterior : Config)
    (tile : ι → NominationTile) (q : ℝ) (hq : 0 < q ∧ q < 1) (mass : ℝ≥0∞)
    (hcap : ∀ (x : sites → Pairing) i,
      (∑ y ∈ (tile i).sites, (tile i).siteMass q mass (fill sites exterior x) y) ≤ 1)
    (S : ℝ) (retained : Finset ι) (x : sites → Pairing) (nom : ι → Option Vertex)
    (hsupp : ∀ i ∉ retained, nom i = none) (C : Set (ι ⊕ ι → ℝ)) (hC : MeasurableSet C)
    (hfiber : ∀ t ∈ C, insertionRetainedCenters S t = retained) :
    (((finiteExposureLaw sites exterior tile q hq mass hcap).map (insertionSampledOutcome S)).restrict
      ({x} ×ˢ ({nom} ×ˢ C))) =
      Measure.map (fun t => (x, nom, t))
        (insertionAtomWeight exterior tile q mass retained x nom • (clockLaw ι).restrict C) := by
  let law := (finiteExposureLaw sites exterior tile q hq mass hcap).map (insertionSampledOutcome S)
  let chart : (ι ⊕ ι → ℝ) → ExposureOutcome ι sites := fun t => (x, nom, t)
  have hchart : Measurable chart := measurable_const.prodMk (measurable_const.prodMk measurable_id)
  apply Measure.ext
  intro E hE
  rw [Measure.restrict_apply hE, Measure.map_apply hchart hE, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply (hchart hE)]
  have he : E ∩ ({x} ×ˢ ({nom} ×ˢ C)) = {x} ×ˢ ({nom} ×ˢ (chart ⁻¹' E ∩ C)) := by
    ext o
    rcases o with ⟨v, n, t⟩
    change ((v, n, t) ∈ E ∧ v = x ∧ n = nom ∧ t ∈ C) ↔
      (v = x ∧ n = nom ∧ (x, nom, t) ∈ E ∧ t ∈ C)
    constructor
    · rintro ⟨hh, rfl, rfl, ht⟩
      exact ⟨rfl, rfl, hh, ht⟩
    · rintro ⟨rfl, rfl, hh, ht⟩
      exact ⟨hh, rfl, rfl, ht⟩
  rw [he]
  exact insertionSampledLaw_atom_clock sites exterior tile q hq mass hcap S retained x nom hsupp
    (chart ⁻¹' E ∩ C) ((hchart hE).inter hC) (fun _ ht => hfiber _ ht.2)

open Classical in
/-- After clearing a retained nominee, the sum of all restricted input clock
measures transfers to the same completed clock atom. All test functions
on that atom therefore see the same factor-two nomination comparison. -/
theorem insertionSampledAtom_clear_measure_le [Fintype ι] {sites : Finset Vertex}
    (exterior : Config) (tile : ι → NominationTile) (q : ℝ) (hq : 0 < q ∧ q < 1) (mass : ℝ≥0∞)
    (retained : Finset ι) (x₀ x₁ : sites → Pairing) (w : sites) (h : ∀ v, v ≠ w → x₀ v = x₁ v)
    (htile : ∀ i ∈ retained, w.val ∉ (tile i).sites) (nom : ι → Option Vertex) (i : retained)
    (restored : Finset (Option Vertex)) (hsub : restored ⊆ insert none ((tile i.val).sites.image some))
    (hold : (∑ y ∈ (tile i.val).sites, (tile i.val).siteMass q mass (fill sites exterior x₀) y) ≤ 1)
    (hnew : (∑ y ∈ (tile i.val).sites, (tile i.val).siteMass q mass (fill sites exterior x₁) y) ≤ 1/2)
    (source : Option Vertex → Set (ι ⊕ ι → ℝ)) :
    (∑ k ∈ restored,
      (insertionAtomWeight exterior tile q mass retained x₀ (Function.update nom i.val k) • clockLaw ι).restrict
        (source k)) ≤
      (2 * finiteEnergy q) •
        (insertionAtomWeight exterior tile q mass retained x₁ (Function.update nom i.val none) • clockLaw ι) := by
  classical
  refine Measure.le_iff.mpr fun E hE => ?_
  rw [Measure.finsetSum_apply _ _ E]
  simp only [Measure.restrict_apply hE, Measure.smul_apply, smul_eq_mul]
  let w₀ := fun k => insertionAtomWeight exterior tile q mass retained x₀ (Function.update nom i.val k)
  let w₁ := insertionAtomWeight exterior tile q mass retained x₁ (Function.update nom i.val none)
  change ∑ k ∈ restored, w₀ k * clockLaw ι (E ∩ source k) ≤ (2 * finiteEnergy q) * (w₁ * clockLaw ι E)
  calc
    _ ≤ ∑ k ∈ restored, w₀ k * clockLaw ι E := Finset.sum_le_sum fun _ _ =>
      mul_le_mul' le_rfl (measure_mono Set.inter_subset_left)
    _ = (∑ k ∈ restored, w₀ k) * clockLaw ι E := Finset.sum_mul .. |>.symm
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul' (insertionSampledAtom_clear_sum_le exterior tile q hq mass retained x₀ x₁ w h htile nom i
        restored hsub hold hnew) le_rfl

end Lorentz.Transport
