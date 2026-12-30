import LorentzMirror.Foundation.Law
import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory
open scoped ENNReal BigOperators

namespace LorentzMirror.Escape.Coefficient

/-- The latent mark and actual matching at a site. Straight is possible even
at a marked site. -/
abbrev MarkedSite (d : ℕ) := Bool × Matching d
abbrev MarkedEnvironment (d : ℕ) := Site d → MarkedSite d

noncomputable def markedSiteLaw (d : ℕ) (p : ℝ) : Measure (MarkedSite d) :=
  ENNReal.ofReal (1 - density p) • Measure.dirac (false, Matching.straight d) +
    ENNReal.ofReal (density p) • (uniformMatching d).map (fun m => (true, m))

theorem markedSiteLaw_matching (d : ℕ) (p : ℝ) :
    (markedSiteLaw d p).map Prod.snd = siteLaw d p := by
  have hm : Measurable (fun m : Matching d => (true, m)) :=
    measurable_const.prodMk measurable_id
  ext s hs
  rw [Measure.map_apply measurable_snd hs, markedSiteLaw, siteLaw,
    Measure.add_apply, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.smul_apply, Measure.smul_apply, Measure.map_apply hm (measurable_snd hs),
    Measure.dirac_apply' _ (measurable_snd hs), Measure.dirac_apply' _ hs]
  rfl

instance (d : ℕ) (p : ℝ) : IsProbabilityMeasure (markedSiteLaw d p) where
  measure_univ := by
    have he := Measure.map_apply (μ := markedSiteLaw d p) measurable_snd MeasurableSet.univ
    rw [markedSiteLaw_matching, Set.preimage_univ] at he
    rw [← he, measure_univ]

noncomputable def markedEnvironmentLaw (d : ℕ) (p : ℝ) : Measure (MarkedEnvironment d) :=
  Measure.infinitePi (fun _ : Site d => markedSiteLaw d p)

instance (d : ℕ) (p : ℝ) : IsProbabilityMeasure (markedEnvironmentLaw d p) := by
  unfold markedEnvironmentLaw
  infer_instance

def matchingField (η : MarkedEnvironment d) : Environment d := fun x => (η x).2

theorem markedEnvironmentLaw_matching (d : ℕ) (p : ℝ) :
    (markedEnvironmentLaw d p).map matchingField = environmentLaw d p := by
  unfold markedEnvironmentLaw matchingField
  rw [Measure.infinitePi_map_pi _ (fun _ => measurable_snd)]
  simp [markedSiteLaw_matching, environmentLaw]

theorem markedSiteLaw_mark (d : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    markedSiteLaw d p {y | y.1 = true} = ENNReal.ofReal p := by
  have hm : Measurable (fun m : Matching d => (true, m)) :=
    measurable_const.prodMk measurable_id
  have hs : MeasurableSet {y : MarkedSite d | y.1 = true} :=
    measurable_fst (measurableSet_singleton true)
  simp only [markedSiteLaw, density_of_mem hp, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  rw [Measure.dirac_apply' _ hs, Measure.map_apply hm hs]
  simp

/-- Fixed finite records at distinct sites can be combined with a mark query
at any site outside the record. This cylinder factorization uses the exact
latent law extending the frozen field. -/
theorem fresh_mark_for_record (d : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (S : Finset (Site d)) (x : Site d) (hx : x ∉ S)
    (A : Site d → Set (MarkedSite d)) (hA : ∀ z, MeasurableSet (A z)) :
    markedEnvironmentLaw d p ((Set.pi (S : Set (Site d)) A) ∩ {η | (η x).1 = true}) =
      markedEnvironmentLaw d p (Set.pi (S : Set (Site d)) A) * ENNReal.ofReal p := by
  classical
  let B := Function.update A x {y | y.1 = true}
  have hB (z : Site d) : MeasurableSet (B z) := by
    by_cases h : z = x
    · subst z
      rw [show B x = {y | y.1 = true} by simp [B]]
      exact measurable_fst (measurableSet_singleton true)
    · simpa [B, Function.update_of_ne h] using hA z
  have he :
      (Set.pi (S : Set (Site d)) A) ∩ {η : MarkedEnvironment d | (η x).1 = true} =
        Set.pi (↑(insert x S) : Set (Site d)) B := by
    ext η
    constructor
    · rintro ⟨h₁, h₂⟩ z hz
      rcases Finset.mem_insert.mp hz with heq | hz'
      · subst z
        simpa [B] using h₂
      · have hzx : z ≠ x := fun h => hx (h ▸ hz')
        simpa [B, Function.update_of_ne hzx] using h₁ z hz'
    · intro h
      refine ⟨fun z hz => ?_, ?_⟩
      · have hzx : z ≠ x := fun h => hx (h ▸ hz)
        simpa [B, Function.update_of_ne hzx] using h z (Finset.mem_insert_of_mem hz)
      · simpa [B] using h x (Finset.mem_insert_self x S)
  rw [he, markedEnvironmentLaw, Measure.infinitePi_pi _ (fun z _ => hB z),
    Measure.infinitePi_pi _ (fun z _ => hA z), Finset.prod_insert hx]
  rw [show B x = {y | y.1 = true} by simp [B], markedSiteLaw_mark d hp, mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun z hz => by
    have hzx : z ≠ x := fun h => hx (h ▸ hz)
    rw [show B z = A z by simp [B, Function.update_of_ne hzx]]

/-- Freshness also holds for a query chosen from the record. The sets of
sites and the query location can vary arbitrarily between the disjoint
history cylinders. Restrict the history type to the histories of interest
to apply the identity on any subpopulation of records. -/
theorem fresh_mark_for_histories {ι : Type*} [Countable ι] (d : ℕ) {p : ℝ}
    (hp : p ∈ Set.Icc 0 1) (S : ι → Finset (Site d))
    (x : ι → Site d) (hx : ∀ i, x i ∉ S i)
    (A : ι → Site d → Set (MarkedSite d))
    (hA : ∀ i z, MeasurableSet (A i z))
    (hdisj : Pairwise (fun i j => Disjoint (Set.pi (S i : Set (Site d)) (A i))
      (Set.pi (S j : Set (Site d)) (A j)))) :
    markedEnvironmentLaw d p (⋃ i, (Set.pi (S i : Set (Site d)) (A i)) ∩
        {η | (η (x i)).1 = true}) =
      markedEnvironmentLaw d p (⋃ i, Set.pi (S i : Set (Site d)) (A i)) * ENNReal.ofReal p := by
  have hm (i : ι) : MeasurableSet (Set.pi (S i : Set (Site d)) (A i)) :=
    MeasurableSet.pi (S i).countable_toSet (fun z _ => hA i z)
  have hq (i : ι) : MeasurableSet {η : MarkedEnvironment d | (η (x i)).1 = true} :=
    (measurable_fst.comp (measurable_pi_apply (x i))) (measurableSet_singleton true)
  rw [measure_iUnion (fun i j hij => (hdisj hij).mono Set.inter_subset_left Set.inter_subset_left)
    (fun i => (hm i).inter (hq i)), measure_iUnion hdisj hm, ← ENNReal.tsum_mul_right]
  exact tsum_congr fun i => fresh_mark_for_record d hp (S i) (x i) (hx i) (A i) (hA i)

end LorentzMirror.Escape.Coefficient
