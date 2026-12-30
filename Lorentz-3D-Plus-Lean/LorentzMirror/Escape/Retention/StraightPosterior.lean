import LorentzMirror.Escape.Retention.MarkedLaw

namespace LorentzMirror.Retention

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory Classical

/-- The matching event recorded by finitely many observed straight
departures at a single physical site. -/
def straightReport {d : ℕ} (arrivals : Finset (Port d)) : Set (Matching d) :=
  {m | ∀ a ∈ arrivals, m a = a.opposite}

@[simp] theorem straight_mem_straightReport {d : ℕ} (arrivals : Finset (Port d)) :
    Matching.straight d ∈ straightReport arrivals := by
  intro a _
  rfl

variable {d : ℕ}

private theorem marked_report_mass (p : ℝ) (S : Set (Matching d)) :
    markedSiteLaw d p (Prod.snd ⁻¹' S ∩ Prod.fst ⁻¹' {true}) =
      ENNReal.ofReal (density p) * uniformMatching d S := by
  have hm := (measurable_const.prodMk measurable_id :
    Measurable (fun m : Matching d => (true,m)))
  have he : (fun m : Matching d => (true,m)) ⁻¹' (Prod.snd ⁻¹' S ∩ Prod.fst ⁻¹' {true}) = S := by
    ext m
    simp
  have hh : (false,Matching.straight d) ∉ Prod.snd ⁻¹' S ∩ Prod.fst ⁻¹' {true} := by simp
  rw [markedSiteLaw,Measure.add_apply,Measure.smul_apply,Measure.smul_apply,
    Measure.map_apply hm MeasurableSet.of_discrete,he]
  simp [Measure.dirac_apply,Set.indicator_of_notMem hh]

/-- Given any report consistent with straight transmission, the
frozen mark posterior is exactly `p*h/(1-p+p*h)`, where `h` is the
uniform-matching probability of the report. -/
theorem markedSiteLaw_straight_posterior {p : ℝ} (hp : p ∈ Set.Icc 0 1) (S : Set (Matching d))
    (hS : Matching.straight d ∈ S) :
    let h := (uniformMatching d S).toReal
    ((markedSiteLaw d p)[Prod.fst ⁻¹' {true} | Prod.snd ⁻¹' S]).toReal =
      (p*h)/(1-p+p*h) := by
  intro h
  have hSm : MeasurableSet S := MeasurableSet.of_discrete
  have hreport := Measure.map_apply (μ := markedSiteLaw d p) (f := Prod.snd) measurable_snd hSm
  rw [markedSiteLaw_map_matching] at hreport
  rw [cond_apply (measurable_snd hSm),marked_report_mass,← hreport,siteLaw,
    Measure.add_apply,Measure.smul_apply,Measure.smul_apply]
  rw [Measure.dirac_apply_of_mem hS,density_of_mem hp]
  simp only [smul_eq_mul,mul_one,ENNReal.toReal_mul,ENNReal.toReal_inv]
  have ht : ENNReal.ofReal p * uniformMatching d S ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ht,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hp.1,ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2),div_eq_inv_mul]

/-- A straight-only report does not increase the probability of a mark.
In particular, the bound applies to any number of repeated straight
observations at a site. -/
theorem markedSiteLaw_straightReport_mark_le {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (arrivals : Finset (Port d)) :
    ((markedSiteLaw d p)[Prod.fst ⁻¹' {true} | Prod.snd ⁻¹' straightReport arrivals]).toReal ≤ p := by
  rw [markedSiteLaw_straight_posterior hp _ (straight_mem_straightReport arrivals)]
  let h := (uniformMatching d (straightReport arrivals)).toReal
  have h0 : 0 ≤ h := ENNReal.toReal_nonneg
  have h1 : h ≤ 1 := by
    change (uniformMatching d (straightReport arrivals)).toReal ≤ _
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top
      (prob_le_one (μ := uniformMatching d) (s := straightReport arrivals))
  have hp1 := hp.2
  have hp0 := hp.1
  change (p*h)/(1-p+p*h) ≤ p
  by_cases hden : 1-p+p*h = 0
  · simp [hden,hp0]
  · refine (div_le_iff₀ (lt_of_le_of_ne (by positivity) (Ne.symm hden))).mpr ?_
    nlinarith only [mul_nonneg (mul_nonneg hp0 (sub_nonneg.mpr hp1)) (sub_nonneg.mpr h1)]

end LorentzMirror.Retention

namespace LorentzMirror.Retention

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory Classical

/-- The conditional chance of a new nonstraight departure after a
straight-only history at that site is at most `p`. -/
theorem siteLaw_straightReport_nonstraight_le {d : ℕ} {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (arrivals : Finset (Port d)) (a : Port d) :
    ((siteLaw d p)[{m | m a ≠ a.opposite} | straightReport arrivals]).toReal ≤ p := by
  let S := straightReport arrivals
  let T : Set (Matching d) := {m | m a ≠ a.opposite}
  let μ := siteLaw d p
  let ν := markedSiteLaw d p
  have hs : MeasurableSet S := MeasurableSet.of_discrete
  have ht : MeasurableSet T := MeasurableSet.of_discrete
  have htotal : μ S = ν (Prod.snd ⁻¹' S) := by
    have he := Measure.map_apply (μ := ν) measurable_snd hs
    simpa [μ,ν] using he
  have hsmall : μ (S ∩ T) ≤ ν (Prod.snd ⁻¹' S ∩ Prod.fst ⁻¹' {true}) := by
    have he := Measure.map_apply (μ := ν) measurable_snd (hs.inter ht)
    have he' : (ν.map Prod.snd) (S ∩ T) = μ (S ∩ T) := by simp [μ,ν]
    rw [← he',he,marked_report_mass]
    have hn : (false,Matching.straight d) ∉ Prod.snd ⁻¹' (S ∩ T) := by
      intro hh
      exact hh.2 rfl
    have hm : Measurable (fun m : Matching d => (true,m)) := measurable_const.prodMk measurable_id
    have hh : (fun m : Matching d => (true,m)) ⁻¹' (Prod.snd ⁻¹' (S ∩ T)) = S ∩ T := rfl
    rw [show ν = markedSiteLaw d p from rfl,markedSiteLaw,Measure.add_apply,Measure.smul_apply,Measure.smul_apply,
      Measure.dirac_apply,Set.indicator_of_notMem hn,Measure.map_apply hm (measurable_snd (hs.inter ht)),hh]
    simp only [smul_eq_mul,mul_zero,zero_add]
    exact mul_le_mul' le_rfl (measure_mono Set.inter_subset_left)
  have hle : μ[T | S] ≤ ν[Prod.fst ⁻¹' {true} | Prod.snd ⁻¹' S] := by
    rw [cond_apply hs,cond_apply (measurable_snd hs),htotal]
    exact mul_le_mul' le_rfl hsmall
  exact (ENNReal.toReal_mono (measure_ne_top _ _) hle).trans
    (markedSiteLaw_straightReport_mark_le hp arrivals)

end LorentzMirror.Retention

namespace LorentzMirror.Retention

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory Classical

/-- Conditioning on a report about other sites and then on the
straight departures already observed at this site gives the same
single-site matching law as conditioning on the local report alone. -/
theorem environmentLaw_cond_other_and_straight {d : ℕ} (p : ℝ)
    (past : Finset (Site d)) (x : Site d) (hx : x ∉ past)
    (report : Set (past → Matching d)) (hreport : MeasurableSet report)
    (hpos : environmentLaw d p (past.restrict ⁻¹' report) ≠ 0)
    (arrivals : Finset (Port d)) :
    ((environmentLaw d p)[|(past.restrict ⁻¹' report) ∩
      ((fun ω : Environment d => ω x) ⁻¹' straightReport arrivals)]).map
      (fun ω : Environment d => ω x) =
    (siteLaw d p)[|straightReport arrivals] := by
  let μ := environmentLaw d p
  let A : Set (Environment d) := past.restrict ⁻¹' report
  let eval := fun ω : Environment d => ω x
  let S := straightReport arrivals
  have hA : MeasurableSet A := past.measurable_restrict hreport
  have hev : Measurable eval := measurable_pi_apply x
  have hS : MeasurableSet S := MeasurableSet.of_discrete
  let q : ({x} : Finset (Site d)) := ⟨x,Finset.mem_singleton_self x⟩
  have hsingle := environmentLaw_cond_exterior d p {x} past
    (Finset.disjoint_singleton_left.mpr hx) report hreport hpos
  have hmap : (μ[|A]).map eval = siteLaw d p := by
    calc
      _ = (((μ[|A]).map ({x} : Finset (Site d)).restrict).map (fun f => f q)) :=
        (Measure.map_map (μ := μ[|A]) (measurable_pi_apply q)
          (Finset.measurable_restrict _)).symm
      _ = (Measure.pi (fun _ : ({x} : Finset (Site d)) => siteLaw d p)).map (fun f => f q) :=
        congrArg (fun m => m.map (fun f => f q)) hsingle
      _ = _ := (measurePreserving_eval (fun _ => siteLaw d p) q).map_eq
  change (μ[|A ∩ eval ⁻¹' S]).map eval = (siteLaw d p)[|S]
  rw [← cond_cond_eq_cond_inter hA (hev hS)]
  ext T hT
  rw [Measure.map_apply hev hT,cond_apply (hev hS),cond_apply hS]
  have hmul (U : Set (Matching d)) (hU : MeasurableSet U) :
      (μ[|A]) (eval ⁻¹' U) = siteLaw d p U := by
    rw [← Measure.map_apply hev hU,hmap]
  rw [hmul S hS,← Set.preimage_inter,hmul _ (hS.inter hT)]

end LorentzMirror.Retention
