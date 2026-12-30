import LorentzMirror.Escape.Coefficient.MatchingWeights
import LorentzMirror.Escape.Retention.MarkedLaw

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace LorentzMirror.Affine

variable {d : ℕ}

private theorem mark_event (S : Set (Matching d)) (hS : MeasurableSet S) (p : ℝ) :
    Retention.markedSiteLaw d p {z | z.1 = true ∧ z.2 ∈ S} =
      ENNReal.ofReal (density p) * uniformMatching d S := by
  let event : Set (Bool × Matching d) := {z | z.1 = true ∧ z.2 ∈ S}
  have he : MeasurableSet event :=
    (measurable_fst (measurableSet_singleton true)).inter (measurable_snd hS)
  have hm : Measurable (fun m : Matching d => (true, m)) :=
    measurable_const.prodMk measurable_id
  change Retention.markedSiteLaw d p event = _
  rw [Retention.markedSiteLaw, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.map_apply hm he, Measure.dirac_apply' _ he]
  simp [event]

/-- A preselected sequence of forced pairings at distinct interior marks costs
exactly one inverse partner count per site, even after conditioning on a
positive-mass exterior report. The event can force a path between two dangling
ports from the same erased region. The statement uses finite site sets and
keeps the choice of path fixed within the exterior report. -/
theorem forcing_pairs_given_exterior_and_marks
    (inside outside : Finset (Site d)) (hdisj : Disjoint inside outside)
    (report : Set (outside → Bool × Matching d)) (hreport : MeasurableSet report)
    {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (hpos : Retention.markedEnvironmentLaw d p (outside.restrict ⁻¹' report) ≠ 0)
    (entry exit : inside → Port d) (hne : ∀ x, exit x ≠ entry x) :
    let μ := cond (Retention.markedEnvironmentLaw d p) (outside.restrict ⁻¹' report)
    let marks : Set (Site d → Bool × Matching d) := {z | ∀ x : inside, (z x).1 = true}
    let forced : Set (Site d → Bool × Matching d) :=
      {z | ∀ x : inside, (z x).2 (entry x) = exit x}
    ((cond μ marks) forced).toReal = (1 / (2 * (d : ℝ) - 1)) ^ inside.card := by
  classical
  dsimp only
  let μ := cond (Retention.markedEnvironmentLaw d p) (outside.restrict ⁻¹' report)
  let marks : Set (Site d → Bool × Matching d) := {z | ∀ x : inside, (z x).1 = true}
  let forced : Set (Site d → Bool × Matching d) :=
    {z | ∀ x : inside, (z x).2 (entry x) = exit x}
  change (cond μ marks forced).toReal = _
  let S (x : inside) : Set (Matching d) := {m | m (entry x) = exit x}
  let localMark (_ : inside) : Set (Bool × Matching d) := {z | z.1 = true}
  let localForced (x : inside) : Set (Bool × Matching d) := {z | z.1 = true ∧ z.2 ∈ S x}
  have hmarks : marks = inside.restrict ⁻¹' Set.univ.pi localMark := by
    ext z
    simp [marks, localMark]
  have hforced : marks ∩ forced = inside.restrict ⁻¹' Set.univ.pi localForced := by
    ext z
    simp [marks, forced, localForced, S, forall_and]
  have hmeasMark : MeasurableSet (Set.univ.pi localMark) :=
    .univ_pi fun _ => measurable_fst (measurableSet_singleton _)
  have hmeasForce : MeasurableSet (Set.univ.pi localForced) :=
    .univ_pi fun x => (measurable_fst (measurableSet_singleton _)).inter
      (measurable_snd ((S x).to_countable.measurableSet))
  have hmap : μ.map inside.restrict = Measure.pi (fun _ : inside => Retention.markedSiteLaw d p) :=
    Retention.markedEnvironmentLaw_cond_exterior d p inside outside hdisj report hreport hpos
  have hp' : density p = p := density_of_mem ⟨hp.le, hp1⟩
  have hmarkMass : (μ marks).toReal = p ^ inside.card := by
    rw [hmarks, ← Measure.map_apply inside.measurable_restrict hmeasMark, hmap, Measure.pi_pi,
      ENNReal.toReal_prod]
    have hm (x : inside) : Retention.markedSiteLaw d p (localMark x) = ENNReal.ofReal p := by
      simpa [localMark, hp'] using mark_event (Set.univ : Set (Matching d)) .univ p
    simp [hm, ENNReal.toReal_ofReal hp.le]
  have hforceMass : (μ (marks ∩ forced)).toReal =
      (p * (1 / (2 * (d : ℝ) - 1))) ^ inside.card := by
    rw [hforced, ← Measure.map_apply inside.measurable_restrict hmeasForce, hmap, Measure.pi_pi,
      ENNReal.toReal_prod]
    have hm (x : inside) : (Retention.markedSiteLaw d p (localForced x)).toReal =
        p * (1 / (2 * (d : ℝ) - 1)) := by
      change (Retention.markedSiteLaw d p {z | z.1 = true ∧ z.2 ∈ S x}).toReal = _
      rw [mark_event (S x) (S x).to_countable.measurableSet p,
        ENNReal.toReal_mul, hp', ENNReal.toReal_ofReal hp.le]
      exact congrArg (p * ·) (Escape.Coefficient.uniformMatching_real_single (hne x))
    simp [hm]
  rw [cond_apply (hmarks.symm ▸ inside.measurable_restrict hmeasMark),
    ENNReal.toReal_mul, ENNReal.toReal_inv, hmarkMass, hforceMass, mul_pow]
  field_simp [hp.ne']

/-- A fresh search that inspects distinct sites has the exact geometric atom
after a disjoint exterior report. The designated hit may be at any position
in the list of search sites; all other sites in the inspected prefix must be
blank. -/
theorem fresh_search_atom (inside outside : Finset (Site d)) (hdisj : Disjoint inside outside)
    (report : Set (outside → Bool × Matching d)) (hreport : MeasurableSet report)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    (hpos : Retention.markedEnvironmentLaw d p (outside.restrict ⁻¹' report) ≠ 0)
    (hit : inside) :
    let μ := cond (Retention.markedEnvironmentLaw d p) (outside.restrict ⁻¹' report)
    (μ {z | ∀ x : inside, (z x).1 = if x = hit then true else false}).toReal =
      p * (1 - p) ^ (inside.card - 1) := by
  classical
  let μ := cond (Retention.markedEnvironmentLaw d p) (outside.restrict ⁻¹' report)
  let s (x : inside) : Set (Bool × Matching d) :=
    Prod.fst ⁻¹' {if x = hit then true else false}
  have hm : MeasurableSet (Set.univ.pi s) :=
    .univ_pi fun _ => measurable_fst (measurableSet_singleton _)
  have he : {z : Site d → Bool × Matching d |
      ∀ x : inside, (z x).1 = if x = hit then true else false} =
      inside.restrict ⁻¹' Set.univ.pi s := by
    ext z
    simp [s]
  have hmap : μ.map inside.restrict = Measure.pi (fun _ : inside => Retention.markedSiteLaw d p) :=
    Retention.markedEnvironmentLaw_cond_exterior d p inside outside hdisj report hreport hpos
  have hdensity := density_of_mem hp
  have hmass (x : inside) :
      (Retention.markedSiteLaw d p (s x)).toReal = if x = hit then p else 1 - p := by
    by_cases hx : x = hit
    · have htrue : s x = {z | z.1 = true ∧ z.2 ∈ (Set.univ : Set (Matching d))} := by
        ext z
        simp [s, hx]
      rw [htrue, mark_event _ .univ, ENNReal.toReal_mul, measure_univ, ENNReal.toReal_one,
        mul_one, hdensity, ENNReal.toReal_ofReal hp.1, ite_eq_left hx]
    · have hs : s x = Prod.fst ⁻¹' ({false} : Set Bool) := by simp [s, hx]
      have hh : MeasurableSet (s x) := hs ▸ measurable_fst (measurableSet_singleton false)
      have hpre : (fun m : Matching d => (true, m)) ⁻¹' s x = ∅ := by
        ext m
        simp [hs]
      have hfun : Measurable (fun m : Matching d => (true, m)) :=
        measurable_const.prodMk measurable_id
      rw [Retention.markedSiteLaw, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
        Measure.map_apply hfun hh, hpre,
        Measure.dirac_apply' _ hh]
      simp [s, hx, hdensity, ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2)]
  change (μ {z | ∀ x : inside, (z x).1 = if x = hit then true else false}).toReal = _
  rw [he, ← Measure.map_apply inside.measurable_restrict hm, hmap, Measure.pi_pi,
    ENNReal.toReal_prod]
  simp_rw [hmass]
  rw [← Finset.prod_erase_mul _ _ (a := hit) (Finset.mem_univ hit), ite_eq_left rfl]
  have hconst : (∏ x ∈ Finset.univ.erase hit, if x = hit then p else 1 - p) =
      (1 - p) ^ (inside.card - 1) := by
    calc
      _ = ∏ _x ∈ Finset.univ.erase hit, (1 - p) :=
        Finset.prod_congr rfl (fun x hx => ite_eq_right (Finset.mem_erase.mp hx).1)
      _ = _ := by simp
  rw [hconst, mul_comm]

/-- The conditional probability of discovery in a finite list of forbidden
locations is at most the list length times the mark probability. Each
candidate uses its own distinct-site prefix and the same exterior report. -/
theorem fresh_search_forbidden_bound {A : Type*} (bad : Finset A)
    (outside : Finset (Site d)) (queried : A → Finset (Site d))
    (hit : ∀ a, queried a) (hdisj : ∀ a, Disjoint (queried a) outside)
    (report : Set (outside → Bool × Matching d)) (hreport : MeasurableSet report)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    (hpos : Retention.markedEnvironmentLaw d p (outside.restrict ⁻¹' report) ≠ 0) :
    let μ := cond (Retention.markedEnvironmentLaw d p) (outside.restrict ⁻¹' report)
    μ (⋃ a ∈ bad, {z | ∀ x : queried a, (z x).1 = if x = hit a then true else false}) ≤
      (bad.card : ℝ≥0∞) * ENNReal.ofReal p := by
  classical
  let μ := cond (Retention.markedEnvironmentLaw d p) (outside.restrict ⁻¹' report)
  let event (a : A) : Set (Site d → Bool × Matching d) :=
    {z | ∀ x : queried a, (z x).1 = if x = hit a then true else false}
  change μ (⋃ a ∈ bad, event a) ≤ _
  calc
    _ ≤ ∑ a ∈ bad, μ (event a) := measure_biUnion_finset_le bad event
    _ ≤ ∑ _a ∈ bad, ENNReal.ofReal p := by
      apply Finset.sum_le_sum
      intro a _
      apply (ENNReal.toReal_le_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).1
      rw [show (μ (event a)).toReal = _ from
        fresh_search_atom (queried a) outside (hdisj a) report hreport hp hpos (hit a),
        ENNReal.toReal_ofReal hp.1]
      exact mul_le_of_le_one_right hp.1 (pow_le_one₀ (sub_nonneg.mpr hp.2) (by linarith [hp.1]))
    _ = _ := by simp

/-- Charge an exterior event to an unconditional defect. Each exterior
report may choose its own forcing event, and the charge uses the common
conditional lower bound without multiplying by the number of reports. -/
theorem exterior_charge {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSingletonClass A] {μ : Measure Ω} [IsFiniteMeasure μ]
    (report : Ω → A) (hm : Measurable report) (links : Finset A)
    (defect : Set Ω) (hdefect : MeasurableSet defect) (cost : ℝ≥0∞)
    (hcharge : ∀ a ∈ links, μ (report ⁻¹' {a}) ≠ 0 →
      cost ≤ cond μ (report ⁻¹' {a}) defect) :
    cost * μ (⋃ a ∈ links, report ⁻¹' {a}) ≤ μ defect := by
  have hf (a : A) : MeasurableSet (report ⁻¹' {a}) := hm (measurableSet_singleton a)
  have hdisj : PairwiseDisjoint (↑links : Set A) (fun a => report ⁻¹' {a}) := by
    intro a _ b _ hab
    change Disjoint (report ⁻¹' {a}) (report ⁻¹' {b})
    rw [Set.disjoint_left]
    intro w ha hb
    exact hab ((Set.mem_singleton_iff.1 ha).symm.trans (Set.mem_singleton_iff.1 hb))
  have hinter : PairwiseDisjoint (↑links : Set A) (fun a => report ⁻¹' {a} ∩ defect) := by
    intro a ha b hb hab
    exact (hdisj ha hb hab).mono Set.inter_subset_left Set.inter_subset_left
  rw [measure_biUnion_finset hdisj (fun a _ => hf a), Finset.mul_sum]
  calc
    _ ≤ ∑ a ∈ links, μ (report ⁻¹' {a} ∩ defect) := by
      apply Finset.sum_le_sum
      intro a ha
      by_cases h0 : μ (report ⁻¹' {a}) = 0
      · simp [h0]
      · rw [← cond_mul_eq_inter (hf a) defect μ]
        gcongr
        exact hcharge a ha h0
    _ = μ (⋃ a ∈ links, report ⁻¹' {a} ∩ defect) :=
      (measure_biUnion_finset hinter (fun a _ => (hf a).inter hdefect)).symm
    _ ≤ μ defect := measure_mono (Set.iUnion₂_subset fun _ _ => Set.inter_subset_right)

end LorentzMirror.Affine
