module

public import Lorentz.ExposureLocalLaw

@[expose] public section

namespace Lorentz.Exposure

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- The physical filling and nominations before the clock data is read. -/
noncomputable def fieldNominationLaw {ι : Type*} [Fintype ι] (sites : Finset Vertex)
    (exterior : Config) (tile : ι → NominationTile) (q : ℝ) (hq : 0 < q ∧ q < 1)
    (c : ℝ≥0∞)
    (hcap : ∀ (x : sites → Pairing) i,
      (∑ y ∈ (tile i).sites, (tile i).siteMass q c (fill sites exterior x) y) ≤ 1) :
    Measure ((sites → Pairing) × (ι → Option Vertex)) :=
  (Measure.pi fun _ : sites ↦ pairingLaw q hq).bind fun x ↦
    (Measure.dirac x).prod (nominationsLaw tile q c (fill sites exterior x) (hcap x))

theorem fieldNominationLaw_apply_sections {ι : Type*} [Fintype ι]
    (sites : Finset Vertex) (exterior : Config) (tile : ι → NominationTile)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (c : ℝ≥0∞)
    (hcap : ∀ (x : sites → Pairing) i,
      (∑ y ∈ (tile i).sites, (tile i).siteMass q c (fill sites exterior x) y) ≤ 1)
    {E : Set ((sites → Pairing) × (ι → Option Vertex))} (hE : MeasurableSet E) :
    fieldNominationLaw sites exterior tile q hq c hcap E =
      ∫⁻ x : sites → Pairing, (nominationsLaw tile q c (fill sites exterior x) (hcap x))
        (Prod.mk x ⁻¹' E) ∂(Measure.pi fun _ : sites ↦ pairingLaw q hq) := by
  rw [fieldNominationLaw, Measure.bind_apply hE (measurable_of_finite _).aemeasurable]
  apply lintegral_congr
  intro x
  rw [Measure.dirac_prod, Measure.map_apply measurable_prodMk_left hE]

instance {ι : Type*} [Fintype ι]
    (sites : Finset Vertex) (exterior : Config) (tile : ι → NominationTile)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (c : ℝ≥0∞)
    (hcap : ∀ (x : sites → Pairing) i,
      (∑ y ∈ (tile i).sites, (tile i).siteMass q c (fill sites exterior x) y) ≤ 1) :
    IsProbabilityMeasure (fieldNominationLaw sites exterior tile q hq c hcap) := by
  constructor
  rw [fieldNominationLaw_apply_sections _ _ _ _ _ _ _ MeasurableSet.univ]
  simp

/-- The evolving exposure law allows a clock-first integrand. The clock
data is independent of the joint field and nomination law before tests
and reveals are applied. -/
theorem finiteExposureLaw_clock_first {ι : Type*} [Fintype ι]
    (sites : Finset Vertex) (exterior : Config) (tile : ι → NominationTile)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (c : ℝ≥0∞)
    (hcap : ∀ (x : sites → Pairing) i,
      (∑ y ∈ (tile i).sites, (tile i).siteMass q c (fill sites exterior x) y) ≤ 1) :
    (finiteExposureLaw sites exterior tile q hq c hcap).map
        MeasurableEquiv.prodAssoc.symm =
      (fieldNominationLaw sites exterior tile q hq c hcap).prod (clockLaw ι) := by
  symm
  apply Measure.prod_eq
  intro S T hS hT
  have hST := MeasurableEquiv.prodAssoc.symm.measurable (hS.prod hT)
  rw [Measure.map_apply MeasurableEquiv.prodAssoc.symm.measurable (hS.prod hT),
    finiteExposureLaw_apply_sections _ _ _ _ _ _ _ hST,
    fieldNominationLaw_apply_sections _ _ _ _ _ _ _ hS]
  simp_rw [show ∀ x : sites → Pairing, Prod.mk x ⁻¹'
    (MeasurableEquiv.prodAssoc.symm ⁻¹' (S ×ˢ T)) = (Prod.mk x ⁻¹' S) ×ˢ T by
      intro x; ext a; rfl, Measure.prod_prod]
  exact lintegral_mul_const _ (measurable_of_finite _)

theorem lintegral_finiteExposureLaw_clock_first {ι : Type*} [Fintype ι]
    (sites : Finset Vertex) (exterior : Config) (tile : ι → NominationTile)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (c : ℝ≥0∞)
    (hcap : ∀ (x : sites → Pairing) i,
      (∑ y ∈ (tile i).sites, (tile i).siteMass q c (fill sites exterior x) y) ≤ 1)
    (f : ExposureOutcome ι sites → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ a, f a ∂finiteExposureLaw sites exterior tile q hq c hcap) =
      ∫⁻ t, ∫⁻ a, f (a.1, a.2, t) ∂fieldNominationLaw sites exterior tile q hq c hcap
        ∂clockLaw ι := by
  let e : ((sites → Pairing) × (ι → Option Vertex)) × (ι ⊕ ι → ℝ) ≃ᵐ ExposureOutcome ι sites :=
    MeasurableEquiv.prodAssoc
  have hm : Measurable (fun p ↦ f (e p)) := hf.comp e.measurable
  calc
    _ = ∫⁻ a, f (e a) ∂(finiteExposureLaw sites exterior tile q hq c hcap).map e.symm := by
      simpa only [MeasurableEquiv.apply_symm_apply] using
        (lintegral_map (μ := finiteExposureLaw sites exterior tile q hq c hcap)
          hm e.symm.measurable).symm
    _ = _ := by
      rw [show ⇑e.symm = ⇑MeasurableEquiv.prodAssoc.symm by rfl, finiteExposureLaw_clock_first,
        lintegral_prod_symm' _ hm]
      rfl

theorem finiteExposureLaw_clock_marginal {ι : Type*} [Fintype ι]
    (sites : Finset Vertex) (exterior : Config) (tile : ι → NominationTile)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (c : ℝ≥0∞)
    (hcap : ∀ (x : sites → Pairing) i,
      (∑ y ∈ (tile i).sites, (tile i).siteMass q c (fill sites exterior x) y) ≤ 1) :
    (finiteExposureLaw sites exterior tile q hq c hcap).map (fun a ↦ a.2.2) = clockLaw ι := by
  change (finiteExposureLaw sites exterior tile q hq c hcap).map
    (Prod.snd ∘ MeasurableEquiv.prodAssoc.symm) = _
  rw [← Measure.map_map measurable_snd MeasurableEquiv.prodAssoc.symm.measurable,
    finiteExposureLaw_clock_first, Measure.map_snd_prod, measure_univ, one_smul]

/-- Integrating out unused nominations leaves the product over exactly the
centers retained by a fixed clock test. -/
theorem nominationsLaw_map_restrict {ι : Type*} [Fintype ι] (tile : ι → NominationTile)
    (q : ℝ) (c : ℝ≥0∞) (ω : Config)
    (hcap : ∀ i, (∑ y ∈ (tile i).sites, (tile i).siteMass q c ω y) ≤ 1)
    (retained : Finset ι) :
    (nominationsLaw tile q c ω hcap).map retained.restrict =
      Measure.pi fun i : retained ↦ ((tile i).law q c ω (hcap i)).toMeasure := by
  rw [nominationsLaw, ← Measure.infinitePi_eq_pi, Measure.infinitePi_map_restrict]

/-- At a fixed time the complete activity test reads only the candidate's
own mark and nomination, lifetime histories of centers within the current
separation radius, and the physical return neighborhood of the nominee. -/
theorem ClockTest.active_congr_local {ι : Type*} (D : ClockTest ι) (i : ι)
    (hmono : Monotone D.threshold) (hthreshold : 0 ≤ D.threshold D.time) (hα : 0 ≤ D.alpha)
    {lifetime lifetime' mark mark' : ι → ℝ} (hz : 0 ≤ mark i)
    (hmark : mark i = mark' i) (hown : lifetime i = lifetime' i)
    (hclock : ∀ j, D.distance i j ≤ D.threshold D.time → lifetime j = lifetime' j)
    (nomination' : ι → Option Vertex) (field' : Config)
    (hnom : D.nomination i = nomination' i)
    (hfield : ∀ x, D.nomination i = some x →
      ∀ y ∈ D.inside, dist x.toPoint y.toPoint ≤ D.alpha * D.threshold D.time →
        y ≠ x → D.field y = field' y) :
    D.active lifetime mark i ↔
      ({D with nomination := nomination', field := field'}).active lifetime' mark' i := by
  have hexp : Real.exp (-mark i) ≤ 1 := by simpa using (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hz))
  have hscaled (t : ℝ) (ht : t ≤ D.time) :
      D.threshold t * Real.exp (-mark i) ≤ D.threshold D.time := by
    calc
      _ ≤ D.threshold D.time * Real.exp (-mark i) :=
        mul_le_mul_of_nonneg_right (hmono ht) (Real.exp_pos _).le
      _ ≤ D.threshold D.time * 1 := mul_le_mul_of_nonneg_left hexp hthreshold
      _ = _ := mul_one _
  have helig : Eligible lifetime D.distance D.threshold mark D.start D.time i ↔
      Eligible lifetime' D.distance D.threshold mark D.start D.time i := by
    unfold Eligible
    constructor
    · rintro ⟨hi, ho⟩
      refine ⟨by simpa [Potential, ← hown] using hi, ?_⟩
      intro t ht j hj hp
      by_cases hc : D.distance i j ≤ D.threshold D.time
      · exact ho t ht j hj (by simpa [Potential, hclock j hc] using hp)
      · exact (hscaled t ht.2).trans_lt (lt_of_not_ge hc)
    · rintro ⟨hi, ho⟩
      refine ⟨by simpa [Potential, hown] using hi, ?_⟩
      intro t ht j hj hp
      by_cases hc : D.distance i j ≤ D.threshold D.time
      · exact ho t ht j hj (by simpa [Potential, ← hclock j hc] using hp)
      · exact (hscaled t ht.2).trans_lt (lt_of_not_ge hc)
  have hret (x : Vertex) (hx : D.nomination i = some x) :
      ReturnWithin D.field x D.inside
          (diameterAtMost (D.alpha * (D.threshold D.time * Real.exp (-mark i)))) ↔
        ReturnWithin field' x D.inside
          (diameterAtMost (D.alpha * (D.threshold D.time * Real.exp (-mark i)))) := by
    rw [shortReturn_iff_in_ball D.field, shortReturn_iff_in_ball field']
    apply ReturnWithin.congr
    intro y hy hne
    exact hfield x hx y hy.1 (hy.2.trans
      (mul_le_mul_of_nonneg_left (hscaled D.time le_rfl) hα)) hne
  have hchange : Eligible lifetime' D.distance D.threshold mark' D.start D.time i ↔
      Eligible lifetime' D.distance D.threshold mark D.start D.time i := by
    simp only [Eligible, ← hmark]
  simp only [ClockTest.active, SampledActive, hchange, ← hmark, helig]
  constructor
  · rintro ⟨he, x, hx, hn, hr⟩
    exact ⟨he, x, hx, hnom.symm.trans hn, fun hh ↦ hr ((hret x hn).mpr hh)⟩
  · rintro ⟨he, x, hx, hn', hr⟩
    have hn := hnom.trans hn'
    exact ⟨he, x, hx, hn, fun hh ↦ hr ((hret x hn).mp hh)⟩

end Lorentz.Exposure
