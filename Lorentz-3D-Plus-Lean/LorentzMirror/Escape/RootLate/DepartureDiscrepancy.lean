import LorentzMirror.Escape.RootLate.DepartureCylinder
import LorentzMirror.Escape.Retention.StraightPosterior

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Classical

namespace LorentzMirror.Escape.RootLate

open Coefficient Retention

variable {d : ℕ}

private theorem report_mass {p : ℝ} (hp : p ∈ Set.Icc 0 1) (B : Set (MarkedSite d)) :
    (Coefficient.markedSiteLaw d p B).toReal =
      (if (false, Matching.straight d) ∈ B then 1 - p else 0) +
        p * (uniformMatching d ((fun m => (true,m)) ⁻¹' B)).toReal := by
  have hm : Measurable (fun m : Matching d => (true,m)) := measurable_const.prodMk measurable_id
  have ht : ENNReal.ofReal p * uniformMatching d ((fun m => (true,m)) ⁻¹' B) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  rw [Coefficient.markedSiteLaw, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.map_apply hm MeasurableSet.of_discrete, density_of_mem hp]
  by_cases h : (false, Matching.straight d) ∈ B
  · rw [Measure.dirac_apply_of_mem h, ite_eq_left h]
    simp only [smul_eq_mul, mul_one]
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ht, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hp.1, ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2)]
  · rw [Measure.dirac_apply', Set.indicator_of_notMem h, ite_eq_right h]
    · simp [ENNReal.toReal_mul, ENNReal.toReal_ofReal hp.1]
    · exact MeasurableSet.of_discrete

theorem departureInRecord_offStraight_le {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (C : DepartureCylinder d) (z : Site d) (a : Port d)
    (hstraight : (false, Matching.straight d) ∈ C.localReport z) :
    (∑ b ∈ Finset.univ.erase a.opposite, departureInRecord C p z a b) ≤ p := by
  classical
  let B := C.localReport z
  let T : Set (MarkedSite d) := {m | m.2 a ≠ a.opposite}
  let U := uniformMatching d
  let f := fun m : Matching d => (true,m)
  have hUnion : (⋃ b ∈ Finset.univ.erase a.opposite, B ∩ departureReport a b) = B ∩ T := by
    ext m
    simp [departureReport, T]
  have hdisj : ((Finset.univ.erase a.opposite : Finset (Port d)) : Set (Port d)).PairwiseDisjoint
      (fun b => B ∩ departureReport a b) := by
    intro b _ c _ hne
    change Disjoint (B ∩ departureReport a b) (B ∩ departureReport a c)
    rw [Set.disjoint_left]
    intro m hb hc
    exact hne (hb.2.symm.trans hc.2)
  have hm := measure_biUnion_finset (μ := Coefficient.markedSiteLaw d p)
    hdisj (fun b _ => show MeasurableSet (B ∩ departureReport a b) from MeasurableSet.of_discrete)
  rw [hUnion] at hm
  unfold departureInRecord
  rw [← Finset.sum_div, ← ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
  change (∑ b ∈ Finset.univ.erase a.opposite, Coefficient.markedSiteLaw d p
    (B ∩ departureReport a b)).toReal / (Coefficient.markedSiteLaw d p B).toReal ≤ p
  have hnot : (false, Matching.straight d) ∉ B ∩ T := fun h => h.2 rfl
  rw [← hm, report_mass hp (B ∩ T), report_mass hp B, ite_eq_left hstraight, ite_eq_right hnot, zero_add]
  let r := (U (f ⁻¹' B)).toReal
  let t := (U (f ⁻¹' (B ∩ T))).toReal
  change (p*t)/(1-p+p*r) ≤ p
  have hr0 : 0 ≤ r := ENNReal.toReal_nonneg
  have hr1 : r ≤ 1 := by
    simpa [r,U] using ENNReal.toReal_mono ENNReal.one_ne_top
      (prob_le_one (μ := U) (s := f ⁻¹' B))
  have htr : t ≤ r := ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono (Set.preimage_mono Set.inter_subset_left))
  have hden : 0 ≤ 1-p+p*r := add_nonneg (sub_nonneg.mpr hp.2) (mul_nonneg hp.1 hr0)
  by_cases hz : 1-p+p*r = 0
  · simp [hz,hp.1]
  · apply (div_le_iff₀ (lt_of_le_of_ne hden (Ne.symm hz))).mpr
    exact mul_le_mul_of_nonneg_left (htr.trans (by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hp.2) (sub_nonneg.mpr hr1)])) hp.1

theorem departureInRecord_eq_freshScatter {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (C : DepartureCylinder d) (z : Site d) (a b : Port d) (hz : z ∉ C.sites) :
    departureInRecord C p z a b = freshScatter p a b := by
  rw [departureInRecord, DepartureCylinder.localMass,
    DepartureCylinder.localReport, ite_eq_right hz, Set.univ_inter, measure_univ, ENNReal.toReal_one,
    div_one, freshScatter_eq_siteLaw hp]
  congr 1
  rw [← Coefficient.markedSiteLaw_matching, Measure.map_apply measurable_snd MeasurableSet.of_discrete]
  rfl

theorem departureInRecord_oneSided_le {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (C : DepartureCylinder d) (z : Site d) (a : Port d)
    (hstraight : (false, Matching.straight d) ∈ C.localReport z) :
    (∑ b, max (departureInRecord C p z a b - freshScatter p a b) 0) ≤ 2*p := by
  classical
  have hP : departureInRecord C p z a a.opposite ≤ 1 := by
    apply le_trans _ (departureInRecord_row_le C p z a)
    exact Finset.single_le_sum (fun b _ => departureInRecord_nonneg C p z a b)
      (Finset.mem_univ a.opposite)
  have hQ : 1-p ≤ freshScatter p a a.opposite := by
    unfold freshScatter
    simp only [ite_eq_left (Port.opposite_ne a)]
    apply le_add_of_nonneg_right
    have hc : (1 : ℝ) ≤ Fintype.card (Port d) := by
      exact_mod_cast Fintype.card_pos_iff.mpr ⟨a⟩
    have hp0 := hp.1
    positivity
  have hs : max (departureInRecord C p z a a.opposite - freshScatter p a a.opposite) 0 ≤ p :=
    max_le (by linarith) hp.1
  have hrest : (∑ b ∈ Finset.univ.erase a.opposite,
      max (departureInRecord C p z a b - freshScatter p a b) 0) ≤ p :=
    (Finset.sum_le_sum fun b _ => max_le
      (sub_le_self _ (freshScatter_nonneg hp a b)) (departureInRecord_nonneg C p z a b)).trans
      (departureInRecord_offStraight_le hp C z a hstraight)
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a.opposite)]
  linarith

end LorentzMirror.Escape.RootLate
