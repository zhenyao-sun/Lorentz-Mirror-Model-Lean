import LorentzMirror.Affine.FlagWindowExteriorCharge
import LorentzMirror.Affine.GeometricFaceSampling

open MeasureTheory ProbabilityTheory Set
open scoped Classical BigOperators ENNReal

namespace LorentzMirror.Affine.Raw

open Moments

variable {Ω R : Type*} [MeasurableSpace Ω] [MeasurableSpace R] [MeasurableSingletonClass R]
    [Fintype R] [Nonempty R]

private theorem rootSections_eq_union (F : R → Set Ω) :
    {z : Ω × R | z.1 ∈ F z.2} = ⋃ r, F r ×ˢ {r} := by
  ext z
  constructor
  · intro hz
    exact Set.mem_iUnion.mpr ⟨z.2,hz,rfl⟩
  · intro hz
    obtain ⟨r,hr,he⟩ := Set.mem_iUnion.mp hz
    change z.2 = r at he
    change z.1 ∈ F z.2
    rwa [he]

/-- A failure event on a uniform finite sampler averages the physical
section probabilities. The upper bound also applies to a section
whose measurability has not yet been established. -/
theorem product_uniform_sections_le (μ : Measure Ω) [IsFiniteMeasure μ]
    (F : R → Set Ω) :
    (μ.prod (uniformOn (Set.univ : Set R))) {z | z.1 ∈ F z.2} ≤
      (∑ r : R, μ (F r)) / (Fintype.card R : ℝ≥0∞) := by
  have hu (r : R) : uniformOn (Set.univ : Set R) {r} = (Fintype.card R : ℝ≥0∞)⁻¹ := by
    rw [uniformOn_univ,Measure.count_singleton,one_div]
  have he := rootSections_eq_union F
  rw [he, div_eq_mul_inv,Finset.sum_mul]
  exact (measure_iUnion_fintype_le _ _).trans_eq (Finset.sum_congr rfl fun r _ => by rw [Measure.prod_prod,hu])

/-- Evaluate the same joint law by counting the actual sampled labels
on each environment. The diagonal remains in the denominator. -/
theorem product_uniform_sections_eq_count (μ : Measure Ω) [IsFiniteMeasure μ]
    (F : R → Set Ω) (hF : ∀ r, MeasurableSet (F r)) :
    (μ.prod (uniformOn (Set.univ : Set R))) {z | z.1 ∈ F z.2} =
      ∫⁻ ω, ((Finset.univ.filter fun r => ω ∈ F r).card : ℝ≥0∞) / (Fintype.card R : ℝ≥0∞) ∂μ := by
  have he := rootSections_eq_union F
  have hm : MeasurableSet {z : Ω × R | z.1 ∈ F z.2} := by
    rw [he]
    exact MeasurableSet.iUnion fun r => (hF r).prod (measurableSet_singleton r)
  rw [Measure.prod_apply hm]
  apply lintegral_congr
  intro ω
  change uniformOn (Set.univ : Set R) {r | ω ∈ F r} = _
  have hset : {r | ω ∈ F r} = ↑(Finset.univ.filter fun r => ω ∈ F r) := by ext r; simp
  rw [hset,uniformOn_univ,Measure.count_apply_finset]

theorem product_uniform_sections_eq_sum (μ : Measure Ω) [IsFiniteMeasure μ]
    (F : R → Set Ω) (hF : ∀ r, MeasurableSet (F r)) :
    (μ.prod (uniformOn (Set.univ : Set R))) {z | z.1 ∈ F z.2} =
      (∑ r : R, μ (F r)) / (Fintype.card R : ℝ≥0∞) := by
  have hm : MeasurableSet {z : Ω × R | z.1 ∈ F z.2} := by
    rw [rootSections_eq_union F]
    exact MeasurableSet.iUnion fun r => (hF r).prod (measurableSet_singleton r)
  have hu : uniformOn (Set.univ : Set R) = (Fintype.card R : ℝ≥0∞)⁻¹ • Measure.count := by
    ext t ht
    rw [uniformOn_univ,Measure.smul_apply,smul_eq_mul]
    exact ENNReal.div_eq_inv_mul
  rw [Measure.prod_apply_symm hm, hu, lintegral_smul_measure, lintegral_fintype,smul_eq_mul]
  simp only [Measure.count_singleton,mul_one]
  exact ENNReal.div_eq_inv_mul.symm

variable {d : ℕ} (V : CutVolume d)

noncomputable def markedInactiveSites (region : Finset (Site d))
    (η : Site d → Bool × Matching d) : Finset (VolumeSite V) :=
  Finset.univ.filter fun x => x.val ∈ region ∧ (η x.val).1 = true ∧
    ∃ v : Port d, ¬V.Active (fun y => (η y).2) (.inl (x,v))

/-- A set of physical defect labels can be reached from at most
`(2*d+1)^K` roots per label. Either member of the ordered pair can
hit the defect set, without conditioning away the diagonal. -/
theorem gapReachesBad_pairs_card (root : R → Site d)
    (normal : Fin d) (plane : ℤ) (hinj : Function.Injective root)
    (hplane : ∀ r, root r normal = plane) (K : ℕ)
    (field : Site d → Bool) (bad : Finset (VolumeSite V)) :
    ((Finset.univ : Finset (R × R)).filter (fun rt =>
      ∃ x ∈ bad, GapReaches V field normal K (root rt.1) x ∨
        GapReaches V field normal K (root rt.2) x)).card ≤
      2 * Fintype.card R * ((2*d+1)^K * bad.card) := by
  let fibre (x : VolumeSite V) := Finset.univ.filter fun r => GapReaches V field normal K (root r) x
  let roots := bad.biUnion fibre
  have hroots : roots.card ≤ (2*d+1)^K * bad.card := by
    apply Finset.card_biUnion_le.trans
    calc
      _ ≤ ∑ _x ∈ bad, (2*d+1)^K :=
        Finset.sum_le_sum fun x _ => gapReaches_fiber_card V field normal plane root hinj hplane x K
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,mul_comm]; rfl
  have hsub : ((Finset.univ : Finset (R × R)).filter (fun rt =>
      ∃ x ∈ bad, GapReaches V field normal K (root rt.1) x ∨
        GapReaches V field normal K (root rt.2) x)) ⊆
      (roots ×ˢ Finset.univ) ∪ (Finset.univ ×ˢ roots) := by
    intro rt h
    obtain ⟨x,hx,hgap⟩ := (Finset.mem_filter.mp h).2
    rcases hgap with hL | hR
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_product.mpr
        ⟨Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hL⟩⟩,Finset.mem_univ _⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_product.mpr
        ⟨Finset.mem_univ _,Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hR⟩⟩⟩))
  calc
    _ ≤ ((roots ×ˢ Finset.univ) ∪ (Finset.univ ×ˢ roots)).card := Finset.card_le_card hsub
    _ ≤ roots.card * Fintype.card R + Fintype.card R * roots.card := by
      simpa only [Finset.card_product,Finset.card_univ] using
        (Finset.card_union_le (roots ×ˢ (Finset.univ : Finset R)) (Finset.univ ×ˢ roots))
    _ = 2 * Fintype.card R * roots.card := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hroots

/-- A forced inactive endpoint belongs to the physical defective
label set inside the face gap window. -/
theorem gapWindowDefect_pairs_card (root : R → Site d)
    (normal : Fin d) (plane : ℤ) (hinj : Function.Injective root)
    (hplane : ∀ r, root r normal = plane)
    (region : Finset (Site d)) (K : ℕ) (η : Site d → Bool × Matching d) :
    ((Finset.univ : Finset (R × R)).filter (fun rt =>
      η ∈ flagWindowDefect V (faceGapWindow V region normal K (root rt.1) (root rt.2)))).card ≤
      2 * Fintype.card R * ((2*d+1)^K * (markedInactiveSites V region η).card) := by
  apply (Finset.card_le_card ?_).trans
    (gapReachesBad_pairs_card V root normal plane hinj hplane K
      (extendFlags V (fun x => (η x.val).1)) (markedInactiveSites V region η))
  intro rt h
  obtain ⟨x,hx,hmark,hinactive⟩ := (Finset.mem_filter.mp h).2
  obtain ⟨hregion,_,hgap⟩ := Finset.mem_filter.mp hx
  have hb : x.1 ∈ markedInactiveSites V region η :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,hregion,hmark, x.2, hinactive⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,x.1,hb,hgap⟩

/-- Original-law annealed charge for the selected same-root reports.
There is one inverse face count after averaging, so a defect density
rather than the probability of any defect in the whole window is
the input to the exterior-failure bound. -/
theorem annealed_sameRoot_gap_charge (root : R → Site d) (normal : Fin d) (plane : ℤ)
    (hinj : Function.Injective root) (hplane : ∀ r, root r normal = plane)
    (cutoff K : ℕ) (hc : 1 < cutoff) (region : Finset (Site d)) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    let μ := Retention.markedEnvironmentLaw d p
    let ν := uniformOn (Set.univ : Set (R × R))
    ENNReal.ofReal ((1 / (2 * (d : ℝ)-1))^(2*K+2)) *
      (μ.prod ν) {z | z.1 ∈ midpointSelectedSameRoot V cutoff (root z.2.1) (root z.2.2)
        normal K hc region} ≤
      ∫⁻ η, (2 : ℝ≥0∞) * ((2*d+1)^K : ℕ) * (markedInactiveSites V region η).card /
        (Fintype.card R : ℝ≥0∞) ∂μ := by
  intro μ ν
  let : IsProbabilityMeasure μ := by dsimp [μ,Retention.markedEnvironmentLaw]; infer_instance
  let c := ENNReal.ofReal ((1 / (2 * (d : ℝ)-1))^(2*K+2))
  let S (rt : R × R) := midpointSelectedSameRoot V cutoff (root rt.1) (root rt.2) normal K hc region
  let D (rt : R × R) := flagWindowDefect V (faceGapWindow V region normal K (root rt.1) (root rt.2))
  have hD (rt : R × R) : MeasurableSet (D rt) := flagWindowDefect_measurable _ _
  have hcharge (rt : R × R) : c * μ (S rt) ≤ μ (D rt) :=
    midpointSelectedSameRoot_gap_charge V cutoff (root rt.1) (root rt.2) normal K hc region hp hp1
  have hord := product_uniform_sections_le μ S
  have he := product_uniform_sections_eq_sum μ D hD
  have hcount := product_uniform_sections_eq_count μ D hD
  have hright : (μ.prod ν) {z | z.1 ∈ D z.2} ≤
      ∫⁻ η, (2 : ℝ≥0∞) * ((2*d+1)^K : ℕ) * (markedInactiveSites V region η).card /
        (Fintype.card R : ℝ≥0∞) ∂μ := by
    rw [hcount]
    apply lintegral_mono
    intro η
    rw [Fintype.card_prod]
    have hpairs := gapWindowDefect_pairs_card V root normal plane hinj hplane region K η
    let n : ℝ≥0∞ := Fintype.card R
    have hn : n ≠ 0 := by dsimp [n]; positivity
    have hnt : n ≠ ∞ := ENNReal.natCast_ne_top _
    push_cast
    calc
      _ ≤ (2*n * ((((2*d+1)^K : ℕ) : ℝ≥0∞) * (markedInactiveSites V region η).card)) / (n*n) := by
        apply ENNReal.div_le_div_right _ (n*n)
        have hcast : (↑((Finset.univ : Finset (R × R)).filter
            (fun rt => η ∈ flagWindowDefect V (faceGapWindow V region normal K (root rt.1) (root rt.2)))).card : ℝ≥0∞) ≤
            ((2 * Fintype.card R * ((2*d+1)^K * (markedInactiveSites V region η).card) : ℕ) : ℝ≥0∞) := by
          exact_mod_cast hpairs
        simpa only [D,n,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] using hcast
      _ = _ := by
        rw [ENNReal.div_eq_inv_mul,ENNReal.mul_inv (.inl hn) (.inl hnt)]
        rw [show (n⁻¹*n⁻¹)*(2*n * ((((2*d+1)^K : ℕ) : ℝ≥0∞) *
            (markedInactiveSites V region η).card)) =
          (n*n⁻¹)*(2 * ((((2*d+1)^K : ℕ) : ℝ≥0∞) *
            (markedInactiveSites V region η).card)*n⁻¹) by ac_rfl]
        rw [ENNReal.mul_inv_cancel hn hnt,one_mul, div_eq_mul_inv]
        push_cast
        ac_rfl
  change c * (μ.prod ν) {z | z.1 ∈ S z.2} ≤ _
  apply (mul_le_mul' le_rfl hord).trans
  rw [div_eq_mul_inv, ← mul_assoc, Finset.mul_sum]
  apply (mul_le_mul' (Finset.sum_le_sum fun rt _ => hcharge rt) le_rfl).trans
  rw [← div_eq_mul_inv, ← he]
  exact hright

end LorentzMirror.Affine.Raw
