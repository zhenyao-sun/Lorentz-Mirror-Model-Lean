import LorentzMirror.Moments.MarkedSampling

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace LorentzMirror.Moments

variable {d : ℕ}

noncomputable section

/-- The smallest conditional mark mass after observing a realized
matching. The bound is uniform in that matching. -/
def flagLowerMass (d : ℕ) (p : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (density p) * (Fintype.card (Matching d) : ℝ≥0∞)⁻¹

theorem flagLowerMass_ne_top (p : ℝ) : flagLowerMass d p ≠ ∞ := by
  unfold flagLowerMass
  apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
  apply ENNReal.inv_ne_top.mpr
  exact_mod_cast Fintype.card_ne_zero

private theorem siteLaw_singleton_ne_zero {p : ℝ} (hp : 0 < density p) (m : Matching d) :
    siteLaw d p {m} ≠ 0 := by
  have hp' : 0 < ENNReal.ofReal (density p) := ENNReal.ofReal_pos.mpr hp
  have hcard : ((Fintype.card (Matching d) : ℕ) : ℝ≥0∞) ≠ ∞ := by simp
  have hmass : 0 < flagLowerMass d p := ENNReal.mul_pos hp'.ne'
    (ENNReal.inv_ne_zero.mpr hcard)
  have hs := measure_mono (μ := Retention.markedSiteLaw d p)
    (show ({(true, m)} : Set (Bool × Matching d)) ⊆ Prod.snd ⁻¹' {m} by simp)
  rw [Retention.markedSiteLaw_apply_mark_matching,
    ← Measure.map_apply measurable_snd (measurableSet_singleton m),
    Retention.markedSiteLaw_map_matching] at hs
  exact (hmass.trans_le hs).ne'

theorem conditional_blank_le (p : ℝ) (hp : 0 < density p) (m : Matching d) :
    (Retention.markedSiteLaw d p)[Prod.fst ⁻¹' {false} | Prod.snd ⁻¹' {m}] ≤
      1 - flagLowerMass d p := by
  let μ := Retention.markedSiteLaw d p
  let M : Set (Bool × Matching d) := Prod.snd ⁻¹' ({m} : Set (Matching d))
  have hM : μ M = siteLaw d p {m} := by
    rw [← Retention.markedSiteLaw_map_matching, Measure.map_apply measurable_snd
      (measurableSet_singleton m)]
  let ν := cond μ M
  letI : IsProbabilityMeasure ν :=
    cond_isProbabilityMeasure (by rw [hM]; exact siteLaw_singleton_ne_zero hp m)
  let a : Set (Bool × Matching d) := Prod.fst ⁻¹' {true}
  have ha : MeasurableSet a := measurable_fst (measurableSet_singleton true)
  have hb : aᶜ = Prod.fst ⁻¹' {false} := by
    ext z
    cases z.1 <;> simp [a, *]
  have hmark : flagLowerMass d p ≤ ν a := by
    change flagLowerMass d p ≤
      (Retention.markedSiteLaw d p)[Prod.fst ⁻¹' {true} | Prod.snd ⁻¹' {m}]
    rw [Retention.markedSiteLaw_cond_mark_given_matching]
    exact le_mul_of_one_le_left'
      (ENNReal.one_le_inv.mpr (prob_le_one))
  have hsum : flagLowerMass d p + ν aᶜ ≤ 1 := by
    calc
      _ ≤ ν a + ν aᶜ := by gcongr
      _ = 1 := (measure_add_measure_compl ha).trans (measure_univ : ν Set.univ = 1)
  have h := ENNReal.le_sub_of_add_le_left (flagLowerMass_ne_top (d := d) p) hsum
  rwa [hb] at h

/-- Any fixed list of distinct candidate sites specified from the frozen
matchings and cuts alone costs one conditional blank factor per site.
No selection by retention flags is made in this estimate. -/
theorem markedBoxLaw_blank_candidates (sites : Finset (Site d)) (p : ℝ)
    (hp : 0 < density p) (ω : FrozenSample sites) (S : Finset sites) :
    cond (markedBoxLaw sites p) {z | ∀ x, (z x).2 = ω x}
      {z | ∀ x ∈ S, (z x).1 = false} ≤
      (1 - flagLowerMass d p) ^ S.card := by
  classical
  let s (x : sites) : Set (Bool × Matching d) :=
    if x ∈ S then Prod.fst ⁻¹' {false} else Set.univ
  have hmeas (x : sites) : MeasurableSet (s x) := by
    by_cases h : x ∈ S <;> simp [s, h, measurable_fst (measurableSet_singleton false)]
  have he : {z : MarkedSample sites | ∀ x ∈ S, (z x).1 = false} = Set.univ.pi s := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
    constructor
    · intro hz x
      by_cases hx : x ∈ S
      · simpa [s, hx] using hz x hx
      · simp [s, hx]
    · intro hz x hx
      simpa [s, hx] using hz x
  rw [markedBoxLaw_cond_matchings, he, Measure.pi_pi]
  have hb (x : sites) : (cond (Retention.markedSiteLaw d p) (Prod.snd ⁻¹' {ω x})) (s x) ≤
      if x ∈ S then 1 - flagLowerMass d p else 1 := by
    by_cases hx : x ∈ S
    · simpa [s, hx] using conditional_blank_le p hp (ω x)
    · have hn :
          Retention.markedSiteLaw d p (Prod.snd ⁻¹' {ω x}) ≠ 0 := by
        rw [← Measure.map_apply measurable_snd (measurableSet_singleton (ω x)),
          Retention.markedSiteLaw_map_matching]
        exact siteLaw_singleton_ne_zero hp _
      letI := cond_isProbabilityMeasure hn
      simp [s, hx]
  calc
    _ ≤ ∏ x : sites, if x ∈ S then 1 - flagLowerMass d p else 1 :=
      Finset.prod_le_prod (fun x _ => hb x)
    _ = _ := by
      rw [Finset.prod_ite_mem_eq]
      exact Finset.prod_const _

/-- Enumerate the possible reports instead of conditioning on their
correctness. Each report fixes its candidate sites from the matchings and
cuts, and only then the product estimate is applied to the flags. -/
theorem markedBoxLaw_blank_reports (sites : Finset (Site d)) (p : ℝ)
    (hp : 0 < density p) (ω : FrozenSample sites) {Report : Type*} [Fintype Report]
    (candidate : Report → Finset sites) (N : ℕ) (hN : ∀ r, N ≤ (candidate r).card) :
    cond (markedBoxLaw sites p) {z | ∀ x, (z x).2 = ω x}
      (⋃ r : Report, {z | ∀ x ∈ candidate r, (z x).1 = false}) ≤
      (Fintype.card Report : ℝ≥0∞) * (1 - flagLowerMass d p) ^ N := by
  apply (measure_iUnion_le _).trans
  rw [tsum_fintype]
  have hq : (1 - flagLowerMass d p : ℝ≥0∞) ≤ 1 := tsub_le_self
  calc
    _ ≤ ∑ _r : Report, (1 - flagLowerMass d p : ℝ≥0∞) ^ N := by
      apply Finset.sum_le_sum
      intro r _
      exact (markedBoxLaw_blank_candidates sites p hp ω (candidate r)).trans
        (pow_le_pow_of_le_one bot_le hq (hN r))
    _ = _ := by simp [nsmul_eq_mul]

/-- Integrating out the frozen matchings preserves the report bound. A
candidate record may depend on all frozen matchings and fixed cut flags,
but its candidate sites cannot be selected using hidden mark flags. -/
theorem markedBoxLaw_frozen_reports (sites : Finset (Site d)) (p : ℝ)
    (hp : 0 < density p) {Report : Type*} [Fintype Report]
    (candidate : FrozenSample sites → Report → Finset sites) (N : ℕ)
    (hN : ∀ ω r, N ≤ (candidate ω r).card) (E : Set (MarkedSample sites))
    (hE : ∀ z ∈ E, ∃ r : Report, ∀ x ∈ candidate (fun i => (z i).2) r, (z x).1 = false) :
    markedBoxLaw sites p E ≤ (Fintype.card Report : ℝ≥0∞) * (1 - flagLowerMass d p) ^ N := by
  classical
  let μ := markedBoxLaw sites p
  let X (z : MarkedSample sites) : FrozenSample sites := fun x => (z x).2
  have hX : Measurable X :=
    Measurable.of_eval fun x => measurable_snd.comp (measurable_pi_apply x)
  let C := (Fintype.card Report : ℝ≥0∞) * (1 - flagLowerMass d p) ^ N
  have hcond (ω : FrozenSample sites) : (cond μ (X ⁻¹' {ω})) E ≤ C := by
    let R := ⋃ r : Report, {z : MarkedSample sites | ∀ x ∈ candidate ω r, (z x).1 = false}
    have hsub : X ⁻¹' {ω} ∩ E ⊆ X ⁻¹' {ω} ∩ R := by
      intro z hz
      refine ⟨hz.1, ?_⟩
      have hx : X z = ω := hz.1
      obtain ⟨r, hr⟩ := hE z hz.2
      refine mem_iUnion.mpr ⟨r, ?_⟩
      change ∀ x ∈ candidate ω r, (z x).1 = false
      rw [← hx]
      exact hr
    have hfiber : X ⁻¹' ({ω} : Set (FrozenSample sites)) = {z | ∀ x, (z x).2 = ω x} := by
      ext z
      change X z = ω ↔ _
      exact funext_iff
    have hbound : (cond μ (X ⁻¹' {ω})) R ≤ C := by
      rw [hfiber]
      exact markedBoxLaw_blank_reports sites p hp ω (candidate ω) N (hN ω)
    refine le_trans ?_ hbound
    have hme : MeasurableSet (X ⁻¹' ({ω} : Set (FrozenSample sites))) :=
      hX (measurableSet_singleton _)
    rw [cond_apply hme, cond_apply hme]
    exact mul_le_mul_of_nonneg_left (measure_mono hsub) bot_le
  change μ E ≤ C
  rw [← sum_meas_smul_cond_fiber hX μ]
  simp only [Measure.coe_finsetSum, Measure.coe_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  calc
    _ ≤ ∑ ω, μ (X ⁻¹' {ω}) * C :=
      Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (hcond ω) bot_le)
    _ = C := by
      rw [← Finset.sum_mul]
      have hsum := sum_measure_preimage_singleton (μ := μ) (f := X)
        (Finset.univ : Finset (FrozenSample sites)) (fun ω _ => hX (measurableSet_singleton ω))
      rw [hsum, Finset.coe_univ, preimage_univ, measure_univ, one_mul]

/-- Ignore inadmissibly short records rather than conditioning on
their being good. This is the form needed for frozen jump witnesses:
the record only succeeds if its selected sites are sufficiently
numerous and all blank. -/
theorem markedBoxLaw_frozen_reports_of_success (sites : Finset (Site d)) (p : ℝ)
    (hp : 0 < density p) {Report : Type*} [Fintype Report]
    (candidate : FrozenSample sites → Report → Finset sites) (N : ℕ)
    (E : Set (MarkedSample sites))
    (success : ∀ z ∈ E, ∃ r : Report,
      N ≤ (candidate (fun i => (z i).2) r).card ∧
      ∀ x ∈ candidate (fun i => (z i).2) r, (z x).1 = false) :
    markedBoxLaw sites p E ≤ (Fintype.card Report : ℝ≥0∞) * (1 - flagLowerMass d p) ^ N := by
  classical
  by_cases hN : N ≤ sites.card
  · let padded (ω : FrozenSample sites) (r : Report) :=
      if N ≤ (candidate ω r).card then candidate ω r else Finset.univ
    have hpadded (ω : FrozenSample sites) (r : Report) : N ≤ (padded ω r).card := by
      by_cases h : N ≤ (candidate ω r).card
      · simpa [padded, h] using h
      · simpa [padded, h] using hN
    exact markedBoxLaw_frozen_reports sites p hp padded N hpadded E (fun z hz => by
      obtain ⟨r, hr, hb⟩ := success z hz
      exact ⟨r, by simpa [padded, hr] using hb⟩)
  · have hE : E = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro z hz
      obtain ⟨r, hr, _⟩ := success z hz
      exact hN (hr.trans (by simpa using Finset.card_le_univ (candidate (fun i => (z i).2) r)))
    simp [hE]

end

end LorentzMirror.Moments
