module

public import Lorentz.NetworkEnergyEstimates
public import Lorentz.ExposureDisintegration

@[expose] public section

namespace Lorentz.Network.PhysicalEnergy

open Lorentz.Exposure MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- Count the actual sampled active vertices from the nominees of the
centers passing the exposure test. Empty nominations contribute no
vertex, while their surviving centers still enter the occupancy bound. -/
noncomputable def sampledActiveVertices (window : Finset ι) (clocks : ι ⊕ ι → ℝ)
    (distance : ι → ι → ℝ) (g : ℝ → ℝ) (S s α : ℝ)
    (nomination : ι → Option Vertex) (ω : Config) (inside : Finset Vertex) : Finset Vertex := by
  classical
  exact (window.filter fun i => SampledActive (fun j => clocks (.inl j)) distance g
    (fun j => clocks (.inr j)) S s α nomination ω inside i).biUnion
      (fun i => (nomination i).elim ∅ fun v => {v})

theorem sampledActiveVertices_card_le (window : Finset ι) (clocks : ι ⊕ ι → ℝ)
    (distance : ι → ι → ℝ) (g : ℝ → ℝ) (S s α : ℝ)
    (nomination : ι → Option Vertex) (ω : Config) (inside : Finset Vertex) :
    (sampledActiveVertices window clocks distance g S s α nomination ω inside).card ≤
      potentialCenterCount window s clocks := by
  classical
  unfold sampledActiveVertices potentialCenterCount
  apply Finset.card_biUnion_le.trans
  let eligible := window.filter fun i => SampledActive (fun j => clocks (.inl j)) distance g
    (fun j => clocks (.inr j)) S s α nomination ω inside i
  have hc : (∑ i ∈ eligible, ((nomination i).elim (∅ : Finset Vertex) fun v => {v}).card) ≤ eligible.card := by
    have hcard : (∑ _ ∈ eligible, (1 : ℕ)) = eligible.card := by simp
    rw [← hcard]
    apply Finset.sum_le_sum
    intro i _
    cases nomination i <;> simp
  exact hc.trans (Finset.card_le_card (fun i hi => Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2.1.1⟩))

/-- Exact first moment for the potential-center count on the actual
product lifetime-and-mark law. No conditioning on nominations is used. -/
theorem integral_potentialCenterCount [Fintype ι] (window : Finset ι) {s : ℝ} (hs : 0 ≤ s) :
    (∫ clocks, (potentialCenterCount window s clocks : ℝ) ∂clockLaw ι) =
      (window.card : ℝ) * Real.exp (-s) := by
  classical
  let f : ℝ → ℝ := (Set.Ioi s).indicator (fun _ => 1)
  let eval (i : ι) (clocks : ι ⊕ ι → ℝ) := clocks (.inl i)
  let _ : ∀ j : ι ⊕ ι, IsProbabilityMeasure (expMeasure (exposureClockRate j)) :=
    fun j => isProbabilityMeasure_expMeasure (by cases j <;> norm_num [exposureClockRate])
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hm (i : ι) : MeasurePreserving (eval i) (clockLaw ι) (expMeasure 1) :=
    measurePreserving_eval (fun j : ι ⊕ ι => expMeasure (exposureClockRate j)) (.inl i)
  have hf : Integrable f (expMeasure 1) := (integrable_const _).indicator measurableSet_Ioi
  have he (clocks : ι ⊕ ι → ℝ) : (potentialCenterCount window s clocks : ℝ) =
      ∑ i ∈ window, f (eval i clocks) := by
    unfold potentialCenterCount f eval
    rw [Finset.card_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : s < clocks (.inl i) <;> simp [Potential, h]
  simp_rw [he]
  have hI (i : ι) : Integrable (fun t => f (eval i t)) (clockLaw ι) :=
    (hm i).integrable_comp_of_integrable hf
  rw [integral_finsetSum window (f := fun i t => f (eval i t)) (fun i _ => hI i)]
  have htail (i : ι) : (∫ clocks, f (eval i clocks) ∂clockLaw ι) = Real.exp (-s) := by
    rw [← integral_map (hm i).measurable.aemeasurable]
    · rw [(hm i).map_eq]
      change (∫ y, (Set.Ioi s).indicator (1 : ℝ → ℝ) y ∂expMeasure 1) = _
      rw [integral_indicator_one measurableSet_Ioi, expMeasure_tail one_pos hs, one_mul]
    · rw [(hm i).map_eq]
      exact hf.aestronglyMeasurable
  simp [htail, nsmul_eq_mul]

/-- Push the occupancy count through the actual clock marginal. The
sample map may depend on pairings and nominations; its occupancy is
bounded pointwise by the surviving potential centers in its window. -/
theorem occupancy_mean_of_clock_marginal {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {inside : Finset Vertex} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (sample : Ω → SquareSample inside) (hsample : Measurable sample)
    (clocks : Ω → ι ⊕ ι → ℝ) (hclocks : Measurable clocks) (hmap : μ.map clocks = clockLaw ι)
    (window : Finset ι) {s : ℝ} (hs : 0 ≤ s)
    (hdom : ∀ σ, (sample σ).occupancy ≤ (potentialCenterCount window s (clocks σ) : ℝ)) :
    (∫ a, a.occupancy ∂μ.map sample) ≤ (window.card : ℝ) * Real.exp (-s) := by
  classical
  have hcount : Integrable (fun a : ι ⊕ ι → ℝ => (potentialCenterCount window s a : ℝ))
      (clockLaw ι) := by
    apply Integrable.of_bound ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
      (measurable_potentialCenterCount window s)).aestronglyMeasurable
      (window.card : ℝ)
    apply ae_of_all _
    intro a
    change ‖(potentialCenterCount window s a : ℝ)‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    unfold potentialCenterCount
    exact_mod_cast Finset.card_filter_le window _
  have hpres : MeasurePreserving clocks μ (clockLaw ι) := ⟨hclocks, hmap⟩
  have hsampleI := SquareSample.integrable (μ := μ.map sample) SquareSample.occupancy
  rw [integral_map hsample.aemeasurable hsampleI.aestronglyMeasurable]
  apply (integral_mono (hsampleI.comp_measurable hsample)
    (hpres.integrable_comp_of_integrable hcount) hdom).trans
  have hi : Integrable (fun a : ι ⊕ ι → ℝ => (potentialCenterCount window s a : ℝ))
      (μ.map clocks) := by rw [hmap]; exact hcount
  have he := integral_map (φ := clocks) hclocks.aemeasurable hi.aestronglyMeasurable
  rw [hmap, integral_potentialCenterCount window hs] at he
  exact le_of_eq he.symm

theorem sampledActiveVertices_subset (window : Finset ι) (clocks : ι ⊕ ι → ℝ)
    (distance : ι → ι → ℝ) (g : ℝ → ℝ) (S s α : ℝ)
    (nomination : ι → Option Vertex) (ω : Config) (inside : Finset Vertex) :
    sampledActiveVertices window clocks distance g S s α nomination ω inside ⊆ inside := by
  classical
  intro x hx
  obtain ⟨i, hi, hix⟩ := Finset.mem_biUnion.mp hx
  have hs : SampledActive (fun j => clocks (.inl j)) distance g
      (fun j => clocks (.inr j)) S s α nomination ω inside i := (Finset.mem_filter.mp hi).2
  obtain ⟨v, hv, hnom, _⟩ := hs.2
  rw [hnom] at hix
  exact (Finset.mem_singleton.mp hix).symm ▸ hv

/-- The energy record induced by the actual finite exposure outcome.
Nominations, pairings, and lifetime and auxiliary clocks are read
from the same outcome. -/
noncomputable def SquareSample.fromExposure {ι : Type*}
    (sites inside : Finset Vertex) (exterior : Config) (window : Finset ι)
    (distance : ι → ι → ℝ) (g : ℝ → ℝ) (S s α : ℝ)
    (outcome : ExposureOutcome ι sites) : SquareSample inside := by
  classical
  let ω := Lorentz.Exposure.fill sites exterior outcome.1
  let active := sampledActiveVertices window outcome.2.2 distance g S s α outcome.2.1 ω inside
  exact ⟨fun v => ω v, Finset.univ.filter (fun v : inside => v.val ∈ active)⟩

/-- The induced record keeps the original pairing at every vertex
of the energy cut. -/
theorem SquareSample.fromExposure_field_eq_of_mem (sites inside : Finset Vertex)
    (exterior : Config) (window : Finset ι) (distance : ι → ι → ℝ) (g : ℝ → ℝ) (S s α : ℝ)
    (outcome : ExposureOutcome ι sites) {v : Vertex} (hv : v ∈ inside) :
    (fromExposure sites inside exterior window distance g S s α outcome).field exterior v =
      Lorentz.Exposure.fill sites exterior outcome.1 v := by
  simp [field, Lorentz.Exposure.fill, hv, fromExposure]

theorem SquareSample.fromExposure_active_eq (sites inside : Finset Vertex)
    (exterior : Config) (window : Finset ι) (distance : ι → ι → ℝ) (g : ℝ → ℝ) (S s α : ℝ)
    (outcome : ExposureOutcome ι sites) :
    (fromExposure sites inside exterior window distance g S s α outcome).active =
      sampledActiveVertices window outcome.2.2 distance g S s α outcome.2.1
        (Lorentz.Exposure.fill sites exterior outcome.1) inside := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp hv).2
  · intro hx
    have h := sampledActiveVertices_subset window outcome.2.2 distance g S s α
      outcome.2.1 (Lorentz.Exposure.fill sites exterior outcome.1) inside hx
    exact Finset.mem_image.mpr ⟨⟨x, h⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩

/-- The finite energy record is measurable for the canonical exposure
test. Freeze the countable physical and nomination coordinates, then
apply the clock-test measurability theorem on each fiber. -/
theorem SquareSample.measurable_fromExposure {ι : Type*} [Fintype ι]
    (sites inside : Finset Vertex) (exterior : Config) (window : Finset ι)
    (distance : ι → ι → ℝ) (g : ℝ → ℝ) (S s α : ℝ)
    (hstart : S ≤ s) (hmono : Monotone g) (hg : 0 ≤ g s) (hα : 0 ≤ α) :
    Measurable (fromExposure sites inside exterior window distance g S s α) := by
  classical
  let Ω := ExposureOutcome ι sites
  let raw : Ω → Config := fun a => fill sites exterior a.1
  let coords : Ω → (ι → ℝ) × (ι → ℝ) := fun a =>
    (fun i => a.2.2 (.inl i), fun i => a.2.2 (.inr i))
  have hclocks : Measurable (fun a : Ω => a.2.2) := measurable_snd.comp measurable_snd
  have hleft : Measurable (fun a : Ω => fun i : ι => a.2.2 (.inl i)) :=
    Measurable.of_eval fun i => (measurable_pi_apply (Sum.inl i : ι ⊕ ι)).comp hclocks
  have hright : Measurable (fun a : Ω => fun i : ι => a.2.2 (.inr i)) :=
    Measurable.of_eval fun i => (measurable_pi_apply (Sum.inr i : ι ⊕ ι)).comp hclocks
  have hcoords : Measurable coords := hleft.prodMk hright
  let pred (a : Ω) (i : ι) := SampledActive (coords a).1 distance g (coords a).2 S s α
    a.2.1 (raw a) inside i
  have hpred (i : ι) : MeasurableSet {a : Ω | pred a i} := by
    let test (z : sites → Pairing) (n : ι → Option Vertex) : ClockTest ι :=
      {distance := distance, threshold := g, start := S, time := s, alpha := α,
        nomination := n, field := fill sites exterior z, inside := inside}
    have hset : {a : Ω | pred a i} =
        ⋃ z : sites → Pairing, ⋃ n : ι → Option Vertex,
          {a : Ω | a.1 = z} ∩ ({a : Ω | a.2.1 = n} ∩
            (coords ⁻¹' {v | (test z n).active v.1 v.2 i})) := by
      ext a
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage]
      constructor
      · exact fun h => ⟨a.1, a.2.1, rfl, rfl, h⟩
      · rintro ⟨z, n, hz, hn, ha⟩
        simpa only [ClockTest.active, test, pred, raw, hz, hn] using ha
    rw [hset]
    exact MeasurableSet.iUnion fun z => MeasurableSet.iUnion fun n =>
      (measurable_fst (measurableSet_singleton z)).inter
        (((measurable_fst.comp measurable_snd) (measurableSet_singleton n)).inter
          (hcoords ((test z n).measurableSet_active hstart hmono hg hα i)))
  let active := fun a : Ω => sampledActiveVertices window a.2.2 distance g S s α a.2.1 (raw a) inside
  have hactive (x : Vertex) : MeasurableSet {a : Ω | x ∈ active a} := by
    have he : {a : Ω | x ∈ active a} = ⋃ i : window,
        {a : Ω | pred a i} ∩ {a : Ω | a.2.1 i = some x} := by
      ext a
      simp only [active, sampledActiveVertices, Set.mem_ofPred_eq, Finset.mem_biUnion,
        Finset.mem_filter, Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · rintro ⟨i, ⟨hi, hp⟩, hx⟩
        refine ⟨⟨i, hi⟩, hp, ?_⟩
        cases h : a.2.1 i <;> simp [h, eq_comm] at hx ⊢
        exact hx
      · rintro ⟨i, hp, hx⟩
        exact ⟨i.val, ⟨i.property, hp⟩, by simp [hx]⟩
    rw [he]
    apply MeasurableSet.iUnion
    intro i
    have hn : Measurable (fun a : Ω => a.2.1 i.val) :=
      (measurable_pi_apply i.val).comp (measurable_fst.comp measurable_snd)
    have hm : MeasurableSet {a : Ω | a.2.1 i.val = some x} := by
      change MeasurableSet ((fun a : Ω => a.2.1 i.val) ⁻¹' {some x})
      exact hn (measurableSet_singleton _)
    exact (hpred i).inter hm
  let sample := fromExposure sites inside exterior window distance g S s α
  have hf (z : SquareSample inside) : MeasurableSet {a : Ω | sample a = z} := by
    have he : {a : Ω | sample a = z} =
        {a : Ω | (∀ v : inside, raw a v.val = z.filling v)} ∩
        {a : Ω | ∀ v : inside, (v.val ∈ active a ↔ v ∈ z.mask)} := by
      ext a
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · intro h
        exact ⟨congrFun (congrArg SquareSample.filling h),
          fun v => by
            have hm := congrArg SquareSample.mask h
            change Finset.univ.filter (fun x : inside => x.val ∈ active a) = z.mask at hm
            rw [← hm]
            simp⟩
      · rintro ⟨h₁, h₂⟩
        rcases z with ⟨z, u⟩
        have hF : (fun v : inside => raw a v.val) = z := funext h₁
        have hM : Finset.univ.filter (fun v : inside => v.val ∈ active a) = u := by
          ext v
          simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using h₂ v
        change SquareSample.mk (fun v : inside => raw a v.val)
          (Finset.univ.filter (fun v : inside => v.val ∈ active a)) = SquareSample.mk z u
        rw [hF, hM]
    rw [he]
    apply MeasurableSet.inter
    · rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun v => (((measurable_of_finite (fun p : sites → Pairing =>
        fill sites exterior p v.val)).comp measurable_fst) (measurableSet_singleton (z.filling v)))
    · rw [Set.ofPred_forall]
      apply MeasurableSet.iInter
      intro v
      by_cases h : v ∈ z.mask
      · simpa [h] using hactive v.val
      · simp only [h, iff_false]
        change MeasurableSet {a : Ω | v.val ∈ active a}ᶜ
        exact (hactive v.val).compl
  intro t _
  have he : sample ⁻¹' t = ⋃ z : t, {a : Ω | sample a = z.val} := by
    ext a
    simp only [Set.mem_preimage, Set.mem_iUnion]
    exact ⟨fun ha => ⟨⟨sample a, ha⟩, rfl⟩, fun ⟨z, hz⟩ => hz.symm ▸ z.property⟩
  rw [he]
  exact MeasurableSet.iUnion fun z => hf z.val

/-- Actual expected occupancy bound for the energy graph, using the
product clock marginal of the canonical finite exposure law. -/
theorem occupancy_mean_finiteExposureLaw {ι : Type*} [Fintype ι]
    (sites inside : Finset Vertex) (exterior : Config) (tile : ι → NominationTile)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (mass : ℝ≥0∞)
    (hcap : ∀ (x : sites → Pairing) i,
      (∑ y ∈ (tile i).sites, (tile i).siteMass q mass (fill sites exterior x) y) ≤ 1)
    (window : Finset ι) (distance : ι → ι → ℝ) (g : ℝ → ℝ) (S s α : ℝ) (hs : 0 ≤ s)
    (hstart : S ≤ s) (hmono : Monotone g) (hg : 0 ≤ g s) (hα : 0 ≤ α) :
    (∫ a, a.occupancy ∂(finiteExposureLaw sites exterior tile q hq mass hcap).map
      (SquareSample.fromExposure sites inside exterior window distance g S s α)) ≤
      (window.card : ℝ) * Real.exp (-s) := by
  let μ := finiteExposureLaw sites exterior tile q hq mass hcap
  let clocks := fun a : ExposureOutcome ι sites => a.2.2
  have hclocks : Measurable clocks := measurable_snd.comp measurable_snd
  have hm : μ.map clocks = clockLaw ι :=
    finiteExposureLaw_clock_marginal sites exterior tile q hq mass hcap
  let _ : IsProbabilityMeasure μ := ⟨by
    calc
      μ Set.univ = μ.map clocks Set.univ := by
        rw [Measure.map_apply hclocks MeasurableSet.univ, Set.preimage_univ]
      _ = (clockLaw ι) Set.univ := congrArg (fun ν => ν Set.univ) hm
      _ = 1 := measure_univ⟩
  have hsample := SquareSample.measurable_fromExposure sites inside exterior window distance g S s α
    hstart hmono hg hα
  apply occupancy_mean_of_clock_marginal μ _ hsample clocks hclocks hm window hs
  intro a
  unfold SquareSample.occupancy
  rw [SquareSample.fromExposure_active_eq]
  have hb := sampledActiveVertices_card_le window a.2.2 distance g S s α a.2.1
    (Lorentz.Exposure.fill sites exterior a.1) inside
  have hc := sampledActiveVertices_subset window a.2.2 distance g S s α a.2.1
    (Lorentz.Exposure.fill sites exterior a.1) inside
  rw [Finset.inter_eq_right.mpr hc]
  exact_mod_cast hb

/-- Put the elementary tile count into physical units for either
endpoint. With lambda = d exp(s/2), the occupation bound is a
constant times the squared ratio of square side to lambda. -/
theorem occupancy_clock_scale {count d R s C : ℝ} (hd : 0 < d)
    (hc : count ≤ C * (R / d) ^ 2) :
    count * Real.exp (-s) ≤ C * (R / scale d s) ^ 2 := by
  apply (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le).trans_eq
  unfold scale
  rw [Real.exp_neg, show Real.exp s = Real.exp (s / 2) * Real.exp (s / 2) by
    rw [← Real.exp_add, show s / 2 + s / 2 = s by ring]]
  field_simp [hd.ne', (Real.exp_pos (s / 2)).ne']

/-- The pushforward of the canonical outside-fixed exposure law to
the finite energy record at one time and one cut. -/
noncomputable def physicalEnergyLaw {ι : Type*} [Fintype ι]
    (sites inside : Finset Vertex) (exterior : Config) (tile : ι → NominationTile)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (mass : ℝ≥0∞)
    (hcap : ∀ (x : sites → Pairing) i,
      (∑ y ∈ (tile i).sites, (tile i).siteMass q mass (fill sites exterior x) y) ≤ 1)
    (window : Finset ι) (distance : ι → ι → ℝ) (g : ℝ → ℝ) (S s α : ℝ) :
    Measure (SquareSample inside) :=
  (finiteExposureLaw sites exterior tile q hq mass hcap).map
    (SquareSample.fromExposure sites inside exterior window distance g S s α)

theorem physicalEnergyLaw_probability {ι : Type*} [Fintype ι]
    (sites inside : Finset Vertex) (exterior : Config) (tile : ι → NominationTile)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (mass : ℝ≥0∞)
    (hcap : ∀ (x : sites → Pairing) i,
      (∑ y ∈ (tile i).sites, (tile i).siteMass q mass (fill sites exterior x) y) ≤ 1)
    (window : Finset ι) (distance : ι → ι → ℝ) (g : ℝ → ℝ) (S s α : ℝ)
    (hstart : S ≤ s) (hmono : Monotone g) (hg : 0 ≤ g s) (hα : 0 ≤ α) :
    IsProbabilityMeasure (physicalEnergyLaw sites inside exterior tile q hq mass hcap window
      distance g S s α) := by
  let μ := finiteExposureLaw sites exterior tile q hq mass hcap
  let clocks := fun a : ExposureOutcome ι sites => a.2.2
  have hclocks : Measurable clocks := measurable_snd.comp measurable_snd
  have hm : μ.map clocks = clockLaw ι :=
    finiteExposureLaw_clock_marginal sites exterior tile q hq mass hcap
  have hs := SquareSample.measurable_fromExposure sites inside exterior window distance g S s α
    hstart hmono hg hα
  constructor
  unfold physicalEnergyLaw
  rw [Measure.map_apply hs MeasurableSet.univ, Set.preimage_univ]
  change μ Set.univ = 1
  rw [← Set.preimage_univ (f := clocks), ← Measure.map_apply hclocks MeasurableSet.univ,
    hm, measure_univ]

/-- The original crossing count under the energy law has its iid mean
whenever the finite physical sample includes the entire energy cut. -/
theorem oppositeCount_mean_physicalEnergyLaw {ι : Type*} [Fintype ι]
    (sites inside : Finset Vertex) (hinside : inside ⊆ sites)
    (exterior : Config) (tile : ι → NominationTile) (q : ℝ) (hq : 0 < q ∧ q < 1)
    (mass : ℝ≥0∞) (hcap : ∀ (x : sites → Pairing) i,
      (∑ y ∈ (tile i).sites, (tile i).siteMass q mass (fill sites exterior x) y) ≤ 1)
    (window : Finset ι) (distance : ι → ι → ℝ) (g : ℝ → ℝ) (S s α : ℝ)
    (hstart : S ≤ s) (hmono : Monotone g) (hg : 0 ≤ g s) (hα : 0 ≤ α) :
    (∫ a, a.oppositeCount exterior ∂(physicalEnergyLaw sites inside exterior tile q hq mass
      hcap window distance g S s α)) =
      ∫ ω, ((oppositeStarts inside ω).card : ℝ) ∂iidLaw q hq := by
  let μ := finiteExposureLaw sites exterior tile q hq mass hcap
  let f := SquareSample.fromExposure sites inside exterior window distance g S s α
  let count := fun x : sites → Pairing => ((oppositeStarts inside (fill sites exterior x)).card : ℝ)
  have hf : Measurable f := SquareSample.measurable_fromExposure sites inside exterior window
    distance g S s α hstart hmono hg hα
  have hcount : Measurable count := measurable_of_finite _
  have hsample : Measurable (fun a : SquareSample inside => a.oppositeCount exterior) :=
    measurable_of_finite _
  have heq (a : ExposureOutcome ι sites) : (f a).oppositeCount exterior = count a.1 := by
    unfold SquareSample.oppositeCount count
    rw [oppositeStarts_congr (fun v hv => SquareSample.fromExposure_field_eq_of_mem
      sites inside exterior window distance g S s α a hv)]
  change (∫ a, a.oppositeCount exterior ∂μ.map f) = _
  rw [integral_map hf.aemeasurable hsample.aestronglyMeasurable]
  simp_rw [heq]
  rw [← integral_map measurable_fst.aemeasurable hcount.aestronglyMeasurable,
    finiteExposureLaw_physical_marginal,
    integral_map (Finset.measurable_restrict sites).aemeasurable hcount.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [] with ω
  unfold count
  rw [oppositeStarts_congr (ω' := ω) (fun v hv => by
    simp [fill, hinside hv])]

section CanonicalEndpoints

variable {ι : Type*} [Fintype ι]
    (sites : Finset Vertex) (exterior : Config) (tile : ι → NominationTile)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (mass : ℝ≥0∞)
    (hcap : ∀ (x : sites → Pairing) i,
      (∑ y ∈ (tile i).sites, (tile i).siteMass q mass (fill sites exterior x) y) ≤ 1)
    (window : Finset ι) (distance : ι → ι → ℝ) (g : ℝ → ℝ) (S s α : ℝ)
    (hs : 0 ≤ s) (hstart : S ≤ s) (hmono : Monotone g) (hg : 0 ≤ g s) (hα : 0 ≤ α)
    (c : Vertex) (r : ℕ) (geo : Geometry) (hside : geo.side = 2 * (r : ℝ) + 1)

include hs hstart hmono hg hα hside in
/-- The final endpoint for the actual exposure law. The only remaining
expectation input is the oriented opposite-crossing count of the
original physical filling. -/
theorem energy_end_finiteExposureLaw (crossings : ℝ) :
    let μ := physicalEnergyLaw sites (square c r) exterior tile q hq mass hcap window distance g S s α
    (crossings ≤ ∫ a, a.oppositeCount exterior ∂μ) →
      1 + crossings / 4 - (window.card : ℝ) * Real.exp (-s) ≤ ∫ a, a.fullEnergy geo exterior ∂μ := by
  let μ := physicalEnergyLaw sites (square c r) exterior tile q hq mass hcap window distance g S s α
  let _ : IsProbabilityMeasure μ := physicalEnergyLaw_probability sites (square c r) exterior
    tile q hq mass hcap window distance g S s α hstart hmono hg hα
  dsimp only
  intro hcross
  exact energy_end_mean c r geo hside exterior μ hcross
    (occupancy_mean_finiteExposureLaw sites (square c r) exterior tile q hq mass hcap window
      distance g S s α hs hstart hmono hg hα)

include hs hstart hmono hg hα hside in
/-- Apply the final endpoint directly to a crossing lower bound in the
original iid field. -/
theorem energy_end_of_iid_crossings (hinside : square c r ⊆ sites) (crossings : ℝ)
    (hcross : crossings ≤ ∫ ω, ((oppositeStarts (square c r) ω).card : ℝ) ∂iidLaw q hq) :
    1 + crossings / 4 - (window.card : ℝ) * Real.exp (-s) ≤
      ∫ a, a.fullEnergy geo exterior ∂(physicalEnergyLaw sites (square c r) exterior tile q hq
        mass hcap window distance g S s α) := by
  have hm := oppositeCount_mean_physicalEnergyLaw sites (square c r) hinside exterior tile q hq
    mass hcap window distance g S s α hstart hmono hg hα
  apply energy_end_finiteExposureLaw sites exterior tile q hq mass hcap window distance g S s α
    hs hstart hmono hg hα c r geo hside crossings
  exact hm.symm ▸ hcross

include hs hstart hmono hg hα hside in
/-- The initial endpoint for the same finite exposure law. The
remaining wire input is the mean count of actual named physical wires
at each dyadic diameter threshold. -/
theorem energy_start_finiteExposureLaw {short multiplier exponent decay : ℝ}
    (hshort : 0 < short) (hsmall : short ≤ geo.side / 2)
    (hmul : 0 ≤ multiplier) (hdecay : 0 < decay)
    (N : ℕ) (hcapN : 3 * geo.side ≤ diameterScale short N) :
    let μ := physicalEnergyLaw sites (square c r) exterior tile q hq mass hcap window distance g S s α
    (∀ j ∈ Finset.range N, (∫ a, a.longCount exterior (diameterScale short j) ∂μ) ≤
      multiplier * (1 + geo.side / diameterScale short j) ^ 2 *
        (((2 : ℝ)^j)^exponent * Real.exp (-decay * Real.sqrt ((2 : ℝ)^j)))) →
    (∫ a, a.fullEnergy geo exterior ∂μ) ≤
      1 + 2 * ((keys geo (square c r)).card * spacing geo ^ 2 +
        ((window.card : ℝ) * Real.exp (-s)) *
          (geo.weak * (spacing geo / 2) ^ 2 + 4 * (short / geo.side) ^ 2) +
        36 * multiplier *
          ∑' j : ℕ, (((2 : ℝ)^j)^exponent * Real.exp (-decay * Real.sqrt ((2 : ℝ)^j)))) := by
  let μ := physicalEnergyLaw sites (square c r) exterior tile q hq mass hcap window distance g S s α
  let _ : IsProbabilityMeasure μ := physicalEnergyLaw_probability sites (square c r) exterior
    tile q hq mass hcap window distance g S s α hstart hmono hg hα
  dsimp only
  intro hwire
  exact energy_start_mean c r geo hside exterior μ hshort hsmall hmul hdecay N hcapN
    (occupancy_mean_finiteExposureLaw sites (square c r) exterior tile q hq mass hcap window
      distance g S s α hs hstart hmono hg hα) hwire

end CanonicalEndpoints

end Lorentz.Network.PhysicalEnergy
