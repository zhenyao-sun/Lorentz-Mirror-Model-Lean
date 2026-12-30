import LorentzMirror.Foundation.Law
import Mathlib.Probability.Independence.InfinitePi

namespace LorentzMirror.Retention

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

/-- The mark and realized matching at a site. A mark may still yield the
straight matching. An unmarked site has the straight matching. -/
noncomputable def markedSiteLaw (d : ℕ) (p : ℝ) : Measure (Bool × Matching d) :=
  ENNReal.ofReal (1 - density p) • Measure.dirac (false, Matching.straight d) +
    ENNReal.ofReal (density p) • (uniformMatching d).map (fun m => (true, m))

@[simp] theorem markedSiteLaw_map_matching (d : ℕ) (p : ℝ) :
    (markedSiteLaw d p).map Prod.snd = siteLaw d p := by
  have hm : Measurable (fun m : Matching d => (true, m)) := measurable_const.prodMk measurable_id
  rw [markedSiteLaw, Measure.map_add _ _ measurable_snd, Measure.map_smul _ measurable_snd.aemeasurable,
    Measure.map_smul _ measurable_snd.aemeasurable,
    Measure.map_dirac' measurable_snd, Measure.map_map measurable_snd hm]
  simp [siteLaw, Function.comp_def]

instance (d : ℕ) (p : ℝ) : IsProbabilityMeasure (markedSiteLaw d p) where
  measure_univ := by
    have h := Measure.map_apply (μ := markedSiteLaw d p) (f := Prod.snd)
      measurable_snd (MeasurableSet.univ : MeasurableSet (Set.univ : Set (Matching d)))
    simpa using h.symm

/-- The auxiliary field with independent flags and conditional matchings. -/
noncomputable def markedEnvironmentLaw (d : ℕ) (p : ℝ) :
    Measure (Site d → Bool × Matching d) :=
  Measure.infinitePi (fun _ : Site d => markedSiteLaw d p)

@[simp] theorem markedEnvironmentLaw_map_matching (d : ℕ) (p : ℝ) :
    (markedEnvironmentLaw d p).map (fun field x => (field x).2) = environmentLaw d p := by
  unfold markedEnvironmentLaw environmentLaw
  rw [Measure.infinitePi_map_pi _ (fun _ => measurable_snd)]
  simp

/-- Conditional matching mass given the mark is the uniform matching mass.
The unnormalized form also covers `p = 0`. -/
theorem markedSiteLaw_apply_mark_matching (p : ℝ) (m : Matching d) :
    markedSiteLaw d p {(true, m)} =
      ENNReal.ofReal (density p) * (Fintype.card (Matching d) : ℝ≥0∞)⁻¹ := by
  have hm : Measurable (fun m : Matching d => (true, m)) := measurable_const.prodMk measurable_id
  have hpre : (fun m : Matching d => (true, m)) ⁻¹' {(true, m)} = {m} := by
    ext a
    simp
  rw [markedSiteLaw, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.map_apply hm (measurableSet_singleton _), hpre, uniformMatching_apply_singleton]
  simp

/-- Bayes' formula for the mark at a site whose frozen matching is already
known. For a straight matching the denominator also includes unmarked mass. -/
theorem markedSiteLaw_cond_mark_given_matching (p : ℝ) (m : Matching d) :
    (markedSiteLaw d p)[Prod.fst ⁻¹' {true} | Prod.snd ⁻¹' {m}] =
      (siteLaw d p {m})⁻¹ *
        (ENNReal.ofReal (density p) * (Fintype.card (Matching d) : ℝ≥0∞)⁻¹) := by
  have hs : MeasurableSet ((Prod.snd : Bool × Matching d → Matching d) ⁻¹' ({m} : Set (Matching d))) :=
    measurable_snd (measurableSet_singleton _)
  have hinter : Prod.snd ⁻¹' {m} ∩ Prod.fst ⁻¹' {true} = ({(true, m)} : Set (Bool × Matching d)) := by
    ext a
    rcases a with ⟨flag, matching⟩
    simp [and_comm]
  have hmatch := Measure.map_apply (μ := markedSiteLaw d p) (f := Prod.snd)
    measurable_snd (measurableSet_singleton m)
  rw [markedSiteLaw_map_matching] at hmatch
  rw [cond_apply hs, hinter, markedSiteLaw_apply_mark_matching, ← hmatch]

private theorem infinitePi_cond_exterior {ι : Type*} {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (law : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (law i)]
    (inside outside : Finset ι) (hdisj : Disjoint inside outside) (report : Set (∀ i : outside, X i))
    (hreport : MeasurableSet report)
    (hpos : Measure.infinitePi law (outside.restrict (π := X) ⁻¹' report) ≠ 0) :
    (ProbabilityTheory.cond (Measure.infinitePi law) (outside.restrict (π := X) ⁻¹' report)).map
      inside.restrict = Measure.pi (fun i : inside => law i) := by
  let μ := Measure.infinitePi law
  have hs : MeasurableSet (outside.restrict (π := X) ⁻¹' report) :=
    outside.measurable_restrict hreport
  have hi : iIndepFun (fun (x : ι) (ω : ∀ i, X i) => ω x) μ :=
    iIndepFun_infinitePi (X := fun _ m => m) (fun _ => measurable_id)
  have hpair : IndepFun (outside.restrict (π := X)) (inside.restrict (π := X)) μ :=
    hi.indepFun_finset outside inside hdisj.symm (fun i => measurable_pi_apply i)
  rw [← Measure.infinitePi_map_restrict]
  ext event he
  rw [Measure.map_apply inside.measurable_restrict he,
    Measure.map_apply inside.measurable_restrict he, cond_apply hs,
    hpair.measure_inter_preimage_eq_mul _ _ hreport he, ← mul_assoc,
    ENNReal.inv_mul_cancel hpos (measure_ne_top μ _), one_mul]

/-- Conditioning on a positive-probability report of the original exterior
leaves the interior a product of the original site laws. This uses disjoint,
deterministic site sets. -/
theorem environmentLaw_cond_exterior (d : ℕ) (p : ℝ) (inside outside : Finset (Site d))
    (hdisj : Disjoint inside outside) (report : Set (outside → Matching d))
    (hreport : MeasurableSet report)
    (hpos : environmentLaw d p (outside.restrict ⁻¹' report) ≠ 0) :
    (ProbabilityTheory.cond (environmentLaw d p) (outside.restrict ⁻¹' report)).map
      inside.restrict = Measure.pi (fun _ : inside => siteLaw d p) :=
  infinitePi_cond_exterior (fun _ => siteLaw d p) inside outside hdisj report hreport hpos

/-- The same conditioning principle when the exterior report also includes
mark flags. Interior sites retain the original marked product law. -/
theorem markedEnvironmentLaw_cond_exterior (d : ℕ) (p : ℝ) (inside outside : Finset (Site d))
    (hdisj : Disjoint inside outside) (report : Set (outside → Bool × Matching d))
    (hreport : MeasurableSet report)
    (hpos : markedEnvironmentLaw d p (outside.restrict ⁻¹' report) ≠ 0) :
    (ProbabilityTheory.cond (markedEnvironmentLaw d p) (outside.restrict ⁻¹' report)).map
      inside.restrict = Measure.pi (fun _ : inside => markedSiteLaw d p) :=
  infinitePi_cond_exterior (fun _ => markedSiteLaw d p) inside outside hdisj report hreport hpos

/-- A fresh queried site still has its original one-site marked law after any
positive-probability report determined by a disjoint set of previously read
sites. -/
theorem markedEnvironmentLaw_cond_fresh_site (d : ℕ) (p : ℝ) (past : Finset (Site d))
    {x : Site d} (hx : x ∉ past) (report : Set (past → Bool × Matching d))
    (hreport : MeasurableSet report)
    (hpos : markedEnvironmentLaw d p (past.restrict ⁻¹' report) ≠ 0) :
    (ProbabilityTheory.cond (markedEnvironmentLaw d p) (past.restrict ⁻¹' report)).map
      (fun field => field x) = markedSiteLaw d p := by
  classical
  let i : ({x} : Finset (Site d)) := ⟨x, Finset.mem_singleton_self x⟩
  have h := markedEnvironmentLaw_cond_exterior d p {x} past
    (Finset.disjoint_singleton_left.mpr hx) report hreport hpos
  have heval : Measurable (fun field : ({x} : Finset (Site d)) → Bool × Matching d => field i) :=
    measurable_pi_apply i
  rw [show (fun field : Site d → Bool × Matching d => field x) =
      (fun f => f i) ∘ ({x} : Finset (Site d)).restrict by rfl,
    ← Measure.map_map heval (Finset.measurable_restrict _), h]
  exact (measurePreserving_eval (fun _ => markedSiteLaw d p) i).map_eq

end LorentzMirror.Retention
