module

public import Lorentz.Transport.InsertionLaw
public import Lorentz.ArmCollisionSums

@[expose] public section

namespace Lorentz.ArmCollisionSums

open MeasureTheory Lorentz.Exposure Lorentz.Transport Lorentz.Surgery
open scoped Classical ENNReal

variable {ι : Type*} [Fintype ι] {sites : Finset Vertex}

/-- The record actually needed for an arm or collision switch. All
unrecorded nomination coordinates and all clocks are marginalized. -/
abbrev NominatedRecord (sites : Finset Vertex) (marked : Finset ι) :=
  (sites → Pairing) × (marked → Option Vertex)

def nominatedRecord (marked : Finset ι) (z : ExposureOutcome ι sites) :
    NominatedRecord sites marked :=
  (z.1, marked.restrict z.2.1)

omit [Fintype ι] in
theorem measurable_nominatedRecord (marked : Finset ι) :
    Measurable (nominatedRecord (sites := sites) marked) :=
  measurable_fst.prodMk (Measurable.of_eval fun i ↦
    (measurable_pi_apply i.val).comp measurable_snd.fst)

noncomputable def nominatedWeight (exterior : Config) (tile : ι → NominationTile)
    (q : ℝ) (mass : ℝ≥0∞) (marked : Finset ι) (record : NominatedRecord sites marked) : ℝ≥0∞ :=
  (∏ i : sites, pairingWeight q (record.1 i)) *
    ∏ i : marked, (tile i.val).mass q mass (fill sites exterior record.1) (record.2 i)

/-- The singleton formula keeps exactly the recorded tiles' nomination
factors and the original iid weight on the whole physical filling. -/
theorem nominatedRecord_singleton (exterior : Config) (tile : ι → NominationTile)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (mass : ℝ≥0∞)
    (hcap : ∀ (x : sites → Pairing) i,
      (∑ y ∈ (tile i).sites, (tile i).siteMass q mass (fill sites exterior x) y) ≤ 1)
    (marked : Finset ι) (record : NominatedRecord sites marked) :
    (finiteExposureLaw sites exterior tile q hq mass hcap).map (nominatedRecord marked) {record} =
      nominatedWeight exterior tile q mass marked record := by
  classical
  let S : Set (ι → Option Vertex) := marked.restrict ⁻¹' {record.2}
  have hm : Measurable (marked.restrict : (ι → Option Vertex) → (marked → Option Vertex)) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply i.val
  have hS : MeasurableSet S := (measurableSet_singleton _).preimage hm
  have he : nominatedRecord marked ⁻¹' {record} = {record.1} ×ˢ (S ×ˢ Set.univ) := by
    ext ⟨f, nom, t⟩
    simp [nominatedRecord, S, Prod.ext_iff]
  rw [Measure.map_apply (measurable_nominatedRecord marked) (measurableSet_singleton _),
    he, finiteExposureLaw,
    Measure.bind_apply ((measurableSet_singleton _).prod (hS.prod MeasurableSet.univ))
      (measurable_of_finite _).aemeasurable]
  simp_rw [Measure.prod_prod, measure_univ, mul_one]
  let μ := Measure.pi fun _ : sites ↦ pairingLaw q hq
  let a := record.1
  let P (x : sites → Pairing) := nominationsLaw tile q mass (fill sites exterior x) (hcap x) S
  have hfun : (fun x : sites → Pairing ↦ Measure.dirac x {a} * P x) =
      ({a} : Set (sites → Pairing)).indicator (fun _ ↦ P a) := by
    funext x
    by_cases hx : x = a
    · subst x
      simp
    · simp [Measure.dirac_apply' _ (measurableSet_singleton _), hx]
  change (∫⁻ x, Measure.dirac x {a} * P x ∂μ) = _
  rw [hfun, lintegral_indicator_const (measurableSet_singleton _)]
  have hP : P a = ∏ i : marked, (tile i.val).mass q mass (fill sites exterior a) (record.2 i) := by
    change nominationsLaw tile q mass (fill sites exterior a) (hcap a) S = _
    rw [show S = (marked.restrict : (ι → Option Vertex) → (marked → Option Vertex)) ⁻¹'
      ({record.2} : Set (marked → Option Vertex)) from rfl,
      ← Measure.map_apply hm (measurableSet_singleton _), nominationsLaw_map_restrict,
      Measure.pi_singleton]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), NominationTile.law_apply]
  have hμ : μ {a} = ∏ i : sites, pairingWeight q (a i) := by
    simp [μ, Measure.pi_singleton, pairingLaw_singleton]
  rw [hP, hμ, mul_comm]
  rfl

omit [Fintype ι] in
/-- A switch at a site outside all recorded tiles compares the exact
marginal atom weights, including empty nomination outcomes. -/
theorem nominatedWeight_switch_le (exterior : Config) (tile : ι → NominationTile)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (mass : ℝ≥0∞) (marked : Finset ι)
    (record : NominatedRecord sites marked) (x : sites) (p : Pairing)
    (hout : ∀ i ∈ marked, x.val ∉ (tile i).sites) :
    nominatedWeight exterior tile q mass marked record ≤
      finiteEnergy q * nominatedWeight exterior tile q mass marked
        (Function.update record.1 x p, record.2) := by
  classical
  let full (i : ι) : Option Vertex := if h : i ∈ marked then record.2 ⟨i, h⟩ else none
  have h := insertionAtomWeight_switch_le exterior tile q hq mass marked record.1
    (Function.update record.1 x p) x (fun y hy ↦ (Function.update_of_ne hy p record.1).symm)
    hout full
  simpa [insertionAtomWeight, nominatedWeight, full] using h

/-- The finite support records either an empty nomination or a site in
the corresponding physical tile. -/
noncomputable def nominatedSupport (sites : Finset Vertex) (tile : ι → NominationTile)
    (marked : Finset ι) : Finset (NominatedRecord sites marked) := by
  classical
  exact Finset.univ ×ˢ Fintype.piFinset (fun i : marked ↦ insert none ((tile i.val).sites.image some))

omit [Fintype ι] in
theorem mem_nominatedSupport_iff (tile : ι → NominationTile) (marked : Finset ι)
    (record : NominatedRecord sites marked) :
    record ∈ nominatedSupport sites tile marked ↔
      ∀ i : marked, ∀ x, record.2 i = some x → x ∈ (tile i.val).sites := by
  classical
  simp only [nominatedSupport, Finset.mem_product, Finset.mem_univ, true_and,
    Fintype.mem_piFinset, Finset.mem_insert]
  constructor
  · intro h i x hx
    simpa [hx] using h i
  · intro h i
    cases hi : record.2 i with
    | none => exact Or.inl rfl
    | some x => exact Or.inr (by simp [h i x hi])

omit [Fintype ι] in
theorem nominatedWeight_eq_zero_of_not_mem (exterior : Config) (tile : ι → NominationTile)
    (q : ℝ) (mass : ℝ≥0∞) (marked : Finset ι) (record : NominatedRecord sites marked)
    (h : record ∉ nominatedSupport sites tile marked) :
    nominatedWeight exterior tile q mass marked record = 0 := by
  classical
  rw [mem_nominatedSupport_iff] at h
  push Not at h
  obtain ⟨i, x, hi, hx⟩ := h
  have hzero : (tile i.val).mass q mass (fill sites exterior record.1) (record.2 i) = 0 := by
    rw [hi, NominationTile.mass, NominationTile.siteMass,
      ite_eq_right (fun hchoice ↦ hx ((tile i.val).choices_subset _ hchoice))]
  unfold nominatedWeight
  rw [Finset.prod_eq_zero (i := i) (Finset.mem_univ _) hzero, mul_zero]

/-- Sum the marginal atom weights over the finite legal records of any
event. No conditioning on the locations of nominees is used. -/
theorem nominatedRecord_measure (exterior : Config) (tile : ι → NominationTile)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (mass : ℝ≥0∞)
    (hcap : ∀ (x : sites → Pairing) i,
      (∑ y ∈ (tile i).sites, (tile i).siteMass q mass (fill sites exterior x) y) ≤ 1)
    (marked : Finset ι) (event : Set (NominatedRecord sites marked)) :
    (finiteExposureLaw sites exterior tile q hq mass hcap) (nominatedRecord marked ⁻¹' event) =
      ∑ z ∈ (nominatedSupport sites tile marked).filter (· ∈ event),
        nominatedWeight exterior tile q mass marked z := by
  classical
  let μ := (finiteExposureLaw sites exterior tile q hq mass hcap).map (nominatedRecord marked)
  let support := nominatedSupport sites tile marked
  have hzero : μ (↑support : Set (NominatedRecord sites marked))ᶜ = 0 := by
    have he : (↑support : Set (NominatedRecord sites marked))ᶜ =
        ⋃ z : {z : NominatedRecord sites marked // z ∉ support}, {z.val} := by
      ext z
      simp
    rw [he]
    apply measure_iUnion_null
    intro z
    rw [show μ {z.val} = _ from nominatedRecord_singleton exterior tile q hq mass hcap marked z.val,
      nominatedWeight_eq_zero_of_not_mem _ _ _ _ _ _ z.property]
  have hsum : μ event = ∑ z ∈ support.filter (· ∈ event), μ {z} := by
    rw [sum_measure_singleton, Finset.coe_filter]
    exact (measure_inter_conull hzero).symm.trans (by rw [Set.inter_comm]; rfl)
  have hM : MeasurableSet event := event.to_countable.measurableSet
  rw [← Measure.map_apply (measurable_nominatedRecord marked) hM, hsum]
  exact Finset.sum_congr rfl fun z _ ↦ nominatedRecord_singleton exterior tile q hq mass hcap marked z

/-- A sampled nomination belongs to the tile, almost surely under the
actual exposure law, even after marginalizing every other mark. -/
theorem ae_nomination_mem_tile (exterior : Config) (tile : ι → NominationTile)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (mass : ℝ≥0∞)
    (hcap : ∀ (f : sites → Pairing) i,
      (∑ y ∈ (tile i).sites, (tile i).siteMass q mass (fill sites exterior f) y) ≤ 1)
    (i : ι) :
    ∀ᵐ z ∂(finiteExposureLaw sites exterior tile q hq mass hcap),
      ∀ x, z.2.1 i = some x → x ∈ (tile i).sites := by
  classical
  let j : ({i} : Finset ι) := ⟨i, Finset.mem_singleton_self _⟩
  let E : Set (NominatedRecord sites {i}) :=
    {z | ¬ ∀ x, z.2 j = some x → x ∈ (tile i).sites}
  rw [ae_iff]
  change (finiteExposureLaw sites exterior tile q hq mass hcap) (nominatedRecord {i} ⁻¹' E) = 0
  rw [nominatedRecord_measure]
  apply Finset.sum_eq_zero
  intro z hz
  simp only [Finset.mem_filter] at hz
  exact (hz.2 ((mem_nominatedSupport_iff _ _ _).mp hz.1 j)).elim

/-- An actual sampled site belongs to the physical choice set of the
filled field. This is stronger than membership in the geometric tile. -/
theorem ae_nomination_mem_choices (exterior : Config) (tile : ι → NominationTile)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (mass : ℝ≥0∞)
    (hcap : ∀ (f : sites → Pairing) i,
      (∑ y ∈ (tile i).sites, (tile i).siteMass q mass (fill sites exterior f) y) ≤ 1)
    (i : ι) :
    ∀ᵐ z ∂(finiteExposureLaw sites exterior tile q hq mass hcap),
      ∀ x, z.2.1 i = some x → x ∈ (tile i).choices (fill sites exterior z.1) := by
  classical
  let j : ({i} : Finset ι) := ⟨i, Finset.mem_singleton_self _⟩
  let E : Set (NominatedRecord sites {i}) :=
    {z | ¬ ∀ x, z.2 j = some x → x ∈ (tile i).choices (fill sites exterior z.1)}
  rw [ae_iff]
  change (finiteExposureLaw sites exterior tile q hq mass hcap) (nominatedRecord {i} ⁻¹' E) = 0
  rw [nominatedRecord_measure]
  apply Finset.sum_eq_zero
  intro z hz
  simp only [Finset.mem_filter] at hz
  have hh : ¬ ∀ x, z.2 j = some x → x ∈ (tile i).choices (fill sites exterior z.1) := hz.2
  push Not at hh
  obtain ⟨x,hx,hchoice⟩ := hh
  have hzero : (tile j.val).mass q mass (fill sites exterior z.1) (z.2 j) = 0 := by
    rw [hx, NominationTile.mass, NominationTile.siteMass, ite_eq_right]
    exact hchoice
  unfold nominatedWeight
  rw [Finset.prod_eq_zero (i := j) (Finset.mem_univ _) hzero, mul_zero]

theorem nominatedWeight_sum (exterior : Config) (tile : ι → NominationTile)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (mass : ℝ≥0∞)
    (hcap : ∀ (x : sites → Pairing) i,
      (∑ y ∈ (tile i).sites, (tile i).siteMass q mass (fill sites exterior x) y) ≤ 1)
    (marked : Finset ι) :
    ∑ z ∈ nominatedSupport sites tile marked, nominatedWeight exterior tile q mass marked z = 1 := by
  simpa only [Set.preimage_univ, measure_univ, Set.mem_univ, Finset.filter_true] using
    (nominatedRecord_measure exterior tile q hq mass hcap marked Set.univ).symm


theorem fill_update_eq_switch (exterior : Config) (f : sites → Pairing)
    (x : sites) (p : Pairing) :
    fill sites exterior (Function.update f x p) =
      switch (fill sites exterior f) x.val p := by
  classical
  funext y
  by_cases hy : y = x.val
  · subst y
    simp [fill, switch_at, x.property]
  · rw [switch_eq_of_ne _ _ _ _ hy]
    by_cases hs : y ∈ sites
    · have hn : (⟨y, hs⟩ : sites) ≠ x := fun he ↦ hy (congrArg Subtype.val he)
      simp [fill, hs, Function.update_of_ne hn]
    · simp [fill, hs]

/-- Weighted count for a nominated arm or pair on the part of the event
with supporting returns. The output retains the same sampled vertices.
The inverse bound is charged once per output record and line, with no
factor for the number of possible nominee locations or unused clocks. -/
theorem nominatedSwitch_measure_mul_le {Line : Type*} [Fintype Line]
    (exterior : Config) (tile : ι → NominationTile)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (mass : ℝ≥0∞)
    (hcap : ∀ (f : sites → Pairing) i,
      (∑ y ∈ (tile i).sites, (tile i).siteMass q mass (fill sites exterior f) y) ≤ 1)
    (marked : Finset ι) (event : Set (NominatedRecord sites marked)) (m cap : ℕ)
    (contacts : NominatedRecord sites marked → Finset sites)
    (line : NominatedRecord sites marked → sites → Line)
    (replace : NominatedRecord sites marked → sites → Pairing)
    (predecessors : Line → NominatedRecord sites marked → Finset Config)
    (hsize : ∀ z ∈ event, z ∈ nominatedSupport sites tile marked → m ≤ (contacts z).card)
    (hmiss : ∀ z ∈ event, ∀ x ∈ contacts z, ∀ i ∈ marked, x.val ∉ (tile i).sites)
    (hchange : ∀ z ∈ event, ∀ x ∈ contacts z, replace z x ≠ z.1 x)
    (hback : ∀ z ∈ event, ∀ x ∈ contacts z, fill sites exterior z.1 ∈
      predecessors (line z x) (Function.update z.1 x (replace z x), z.2))
    (hInv : ∀ l z, (predecessors l z).card ≤ cap) :
    (m : ℝ≥0∞) * (finiteExposureLaw sites exterior tile q hq mass hcap)
      (nominatedRecord marked ⁻¹' event) ≤
        (cap : ℝ≥0∞) * finiteEnergy q * (Fintype.card Line : ℝ≥0∞) := by
  classical
  let S := nominatedSupport sites tile marked
  let E := S.filter (· ∈ event)
  let W := E.sigma contacts
  let outs := S ×ˢ (Finset.univ : Finset Line)
  let out (w : Σ _ : NominatedRecord sites marked, sites) : NominatedRecord sites marked × Line :=
    ((Function.update w.1.1 w.2 (replace w.1 w.2), w.1.2), line w.1 w.2)
  let weight : NominatedRecord sites marked → ℝ≥0∞ := nominatedWeight exterior tile q mass marked
  have hOutput (w : Σ _ : NominatedRecord sites marked, sites) (hw : w ∈ W) : out w ∈ outs := by
    have hS := (Finset.mem_filter.mp (Finset.mem_sigma.mp hw).1).1
    apply Finset.mem_product.mpr
    refine ⟨(mem_nominatedSupport_iff _ _ _).mpr ?_, Finset.mem_univ _⟩
    intro i
    exact (mem_nominatedSupport_iff _ _ w.1).mp hS i
  have hweight (w : Σ _ : NominatedRecord sites marked, sites) (hw : w ∈ W) :
      weight w.1 ≤ finiteEnergy q * weight (out w).1 := by
    obtain ⟨hE, hcontact⟩ := Finset.mem_sigma.mp hw
    exact nominatedWeight_switch_le exterior tile q hq mass marked w.1 w.2 _
      (hmiss w.1 (Finset.mem_filter.mp hE).2 w.2 hcontact)
  have hFiber (z : NominatedRecord sites marked × Line) (_ : z ∈ outs) :
      (W.filter fun w ↦ out w = z).card ≤ cap := by
    refine (Finset.card_le_card_of_injOn (fun w ↦ fill sites exterior w.1.1)
      (t := predecessors z.2 z.1) ?_ ?_).trans (hInv z.2 z.1)
    · intro w hw
      obtain ⟨hW, hz⟩ := Finset.mem_filter.mp hw
      obtain ⟨hE, hc⟩ := Finset.mem_sigma.mp hW
      rw [← hz]
      exact hback w.1 (Finset.mem_filter.mp hE).2 w.2 hc
    · intro w hw u hu hFill
      obtain ⟨hW, hwz⟩ := Finset.mem_filter.mp hw
      obtain ⟨_, huz⟩ := Finset.mem_filter.mp hu
      obtain ⟨hE, hcontact⟩ := Finset.mem_sigma.mp hW
      have hPhys : w.1.1 = u.1.1 := by
        funext x
        have h := congrFun hFill x.val
        simpa [fill, x.property] using h
      have hOut := congrArg Prod.fst (hwz.trans huz.symm)
      have hNote : w.1.2 = u.1.2 := by
        have h := congrArg Prod.snd hOut
        exact h
      have hRec : w.1 = u.1 := Prod.ext hPhys hNote
      have hSite : w.2 = u.2 := by
        by_contra hn
        have ht := congrFun (congrArg Prod.fst hOut) w.2
        change Function.update w.1.1 w.2 (replace w.1 w.2) w.2 =
          Function.update u.1.1 u.2 (replace u.1 u.2) w.2 at ht
        rw [Function.update_self, Function.update_of_ne hn, ← hPhys] at ht
        exact hchange _ (Finset.mem_filter.mp hE).2 _ hcontact ht
      cases w
      cases u
      cases hRec
      cases hSite
      rfl
  have hUpper := sum_le_of_bounded_preimages W outs out (fun w ↦ weight w.1)
    (fun z ↦ weight z.1) (finiteEnergy q) cap hOutput hweight hFiber
  have hLower : (m : ℝ≥0∞) * ∑ z ∈ E, weight z ≤ ∑ w ∈ W, weight w.1 := by
    rw [Finset.mul_sum, Finset.sum_sigma]
    refine Finset.sum_le_sum fun z hz ↦ ?_
    obtain ⟨hS, hE⟩ := Finset.mem_filter.mp hz
    simp only [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul' (Nat.cast_le.mpr (hsize z hE hS)) le_rfl
  have hOutMass : ∑ z ∈ outs, weight z.1 = (Fintype.card Line : ℝ≥0∞) := by
    rw [Finset.sum_product]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    rw [show (∑ z ∈ S, weight z) = 1 from nominatedWeight_sum exterior tile q hq mass hcap marked,
      mul_one]
  rw [nominatedRecord_measure exterior tile q hq mass hcap marked event]
  exact hLower.trans (by simpa only [hOutMass] using hUpper)


/-- Construct the contact and output maps from finite physical switch
families. Each family may depend on the observed filling and marks. -/
theorem nominatedSwitch_measure_mul_le_of_families {Line : Type*} [Fintype Line] [Nonempty Line]
    (exterior : Config) (tile : ι → NominationTile)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (mass : ℝ≥0∞)
    (hcap : ∀ (f : sites → Pairing) i,
      (∑ y ∈ (tile i).sites, (tile i).siteMass q mass (fill sites exterior f) y) ≤ 1)
    (marked : Finset ι) (event : Set (NominatedRecord sites marked)) (m cap : ℕ)
    (predecessors : Line → NominatedRecord sites marked → Finset Config)
    (hInv : ∀ l z, (predecessors l z).card ≤ cap)
    (hswitch : ∀ z ∈ event, ∃ l : Line, ∃ C : Finset sites, m ≤ C.card ∧ ∀ x ∈ C,
      (∀ i ∈ marked, x.val ∉ (tile i).sites) ∧
      ∃ p : Pairing, p ≠ z.1 x ∧ fill sites exterior z.1 ∈
        predecessors l (Function.update z.1 x p, z.2)) :
    (m : ℝ≥0∞) * (finiteExposureLaw sites exterior tile q hq mass hcap)
      (nominatedRecord marked ⁻¹' event) ≤
        (cap : ℝ≥0∞) * finiteEnergy q * (Fintype.card Line : ℝ≥0∞) := by
  classical
  choose l C hmany hgood using hswitch
  have hopt (z : NominatedRecord sites marked) (hz : z ∈ event) (x : sites) :
      ∃ p, x ∈ C z hz → p ≠ z.1 x ∧ fill sites exterior z.1 ∈
        predecessors (l z hz) (Function.update z.1 x p, z.2) := by
    by_cases hx : x ∈ C z hz
    · obtain ⟨p, hp⟩ := (hgood z hz x hx).2
      exact ⟨p, fun _ ↦ hp⟩
    · exact ⟨Pairing.straight, fun h ↦ (hx h).elim⟩
  choose p hp using hopt
  let getC (z : NominatedRecord sites marked) := if hz : z ∈ event then C z hz else ∅
  let getL (z : NominatedRecord sites marked) (_ : sites) :=
    if hz : z ∈ event then l z hz else Classical.choice inferInstance
  let getP (z : NominatedRecord sites marked) (x : sites) :=
    if hz : z ∈ event then p z hz x else Pairing.straight
  refine nominatedSwitch_measure_mul_le exterior tile q hq mass hcap marked event m cap
    getC getL getP predecessors ?_ ?_ ?_ ?_ hInv
  · intro z hz _
    simpa [getC, hz] using hmany z hz
  · intro z hz x hx
    exact (hgood z hz x (by simpa [getC, hz] using hx)).1
  · intro z hz x hx
    simpa [getP, hz] using (hp z hz x (by simpa [getC, hz] using hx)).1
  · intro z hz x hx
    simpa [getL, getP, hz] using (hp z hz x (by simpa [getC, hz] using hx)).2


end Lorentz.ArmCollisionSums
