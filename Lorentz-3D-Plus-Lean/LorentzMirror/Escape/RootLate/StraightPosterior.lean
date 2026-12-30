import LorentzMirror.Escape.Retention.ExteriorKernel

open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace LorentzMirror.Escape.RootLate

private theorem siteLaw_real_of_straight {d : ℕ} {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (A : Set (Matching d)) :
    (siteLaw d p A).toReal =
      (1-p) * (if Matching.straight d ∈ A then 1 else 0) + p*(uniformMatching d A).toReal := by
  classical
  rw [siteLaw_of_mem d hp,Measure.add_apply,Measure.smul_apply,Measure.smul_apply]
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal hp.1,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2),Measure.dirac_apply' _ (show MeasurableSet A from trivial)]
  by_cases h : Matching.straight d ∈ A <;> simp [h]

/-- After any collection of straight observations at a site, its
conditional probability of a nonstraight new departure is at most p.
The history is only used through local compatibility with the straight
matching, so the bound does not require a cap on prior passages. -/
theorem conditional_nonstraight_departure_le {d : ℕ} {p : ℝ} (hp : p ∈ Set.Ico (0 : ℝ) 1)
    (report : Set (Matching d)) (hreport : Matching.straight d ∈ report) (u : Port d) :
    (((siteLaw d p)[{m : Matching d | m u ≠ u.opposite} | report]).toReal) ≤ p := by
  classical
  let bad := {m : Matching d | m u ≠ u.opposite}
  have hbad : Matching.straight d ∉ report ∩ bad := fun h => h.2 rfl
  have hp' : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.1,hp.2.le⟩
  let r := (uniformMatching d report).toReal
  let s := (uniformMatching d (report ∩ bad)).toReal
  have hsr : s ≤ r := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Set.inter_subset_left)
  have hr : r ≤ 1 := by
    have hh := ENNReal.toReal_mono (show (1 : ℝ≥0∞) ≠ ⊤ by simp)
      (show uniformMatching d report ≤ 1 from (measure_mono (Set.subset_univ _)).trans (le_of_eq measure_univ))
    simpa [r] using hh
  have hr₀ : 0 ≤ r := ENNReal.toReal_nonneg
  have hden : 0 < 1-p+p*r := by
    have hpr : 0 ≤ p*r := mul_nonneg hp.1 hr₀
    linarith [hp.2]
  change (((siteLaw d p)[bad | report]).toReal) ≤ p
  rw [cond_apply (show MeasurableSet report from trivial),ENNReal.toReal_mul,ENNReal.toReal_inv,
    siteLaw_real_of_straight hp' report,siteLaw_real_of_straight hp' (report ∩ bad),
    ite_eq_left hreport,ite_eq_right hbad,mul_one,mul_zero,zero_add]
  change (1-p+p*r)⁻¹ * (p*s) ≤ p
  rw [mul_comm,← div_eq_mul_inv]
  apply (div_le_iff₀ hden).mpr
  apply mul_le_mul_of_nonneg_left _ hp.1
  have haux := mul_nonneg (sub_nonneg.mpr hp.2.le) (sub_nonneg.mpr hr)
  nlinarith

/-- The same bound applies to a departure compared to an independent fresh
one. A disagreement requires at least one nonstraight departure. This
event bound holds for every joint law with the given marginals. -/
theorem departure_mismatch_le {Ω E : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f g : Ω → E) (s : E) (p : ℝ≥0∞)
    (hf : μ {ω | f ω ≠ s} ≤ p) (hg : μ {ω | g ω ≠ s} ≤ p) :
    μ {ω | f ω ≠ g ω} ≤ 2*p := by
  have hsub : {ω | f ω ≠ g ω} ⊆ {ω | f ω ≠ s} ∪ {ω | g ω ≠ s} := by
    intro ω h
    by_cases hh : f ω = s
    · exact Or.inr fun he => h (hh.trans he.symm)
    · exact Or.inl hh
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by
    simpa only [two_mul] using add_le_add hf hg))

end LorentzMirror.Escape.RootLate
