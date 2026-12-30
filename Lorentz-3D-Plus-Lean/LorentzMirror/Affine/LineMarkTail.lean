import LorentzMirror.Affine.RetainedDefectCount
import LorentzMirror.Affine.AdaptiveWitness
import LorentzMirror.Affine.PhysicalFlags
import Mathlib.Probability.Independence.Integration
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal unitInterval

namespace LorentzMirror.Affine.Raw

open Moments

variable {d B : ℕ}

private def lineFlags (L : CutVolume.CellLine d B) (a : Site d)
    (η : Site d → Bool × Matching d) (i : Fin B) : Bool := (η (L.site a i)).1

private theorem lineFlags_law (L : CutVolume.CellLine d B) (a : Site d) (p : I) :
    (Retention.markedEnvironmentLaw d (p : ℝ)).map (lineFlags L a) =
      Measure.pi (fun _ : Fin B => Ber(true, false, p)) := by
  let μ := Retention.markedEnvironmentLaw d (p : ℝ)
  let bern := fun _ : Site d => Ber(true, false, p)
  let read (f : Site d → Bool) (i : Fin B) := f (L.site a i)
  have hr : Measurable read := measurable_pi_iff.mpr fun i => measurable_pi_apply (L.site a i)
  have hf : Measurable (fun (η : Site d → Bool × Matching d) x => (η x).1) :=
    measurable_pi_iff.mpr fun x => measurable_fst.comp (measurable_pi_apply x)
  change μ.map (read ∘ (fun η x => (η x).1)) = _
  rw [← Measure.map_map hr hf, markedEnvironmentLaw_map_flags]
  have hi : iIndepFun (fun x : Site d => fun f : Site d → Bool => f x)
      (Measure.infinitePi bern) := iIndepFun_infinitePi (X := fun _ b => b) fun _ => measurable_id
  have hl := hi.precomp (g := L.site a) (L.site_injective a)
  rw [hl.map_fun_eq_pi_map (fun _ => (measurable_pi_apply _).aemeasurable)]
  simp [Measure.infinitePi_map_eval, bern]

private def flagCount {B : ℕ} (f : Fin B → Bool) : ℕ :=
  (Finset.univ.filter fun j => f j).card

private theorem markedLineSites_card_eq (L : CutVolume.CellLine d B) (a : Site d)
    (η : Site d → Bool × Matching d) :
    (markedLineSites (fun x => (η x).1) L a).card = flagCount (lineFlags L a η) := by
  classical
  have he : markedLineSites (fun x => (η x).1) L a =
      (Finset.univ.filter fun j => lineFlags L a η j).image (L.site a) := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hx).1
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩, rfl⟩
    · intro hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, (Finset.mem_filter.mp hi).2⟩
  rw [he, Finset.card_image_of_injective _ (L.site_injective a)]
  rfl

private def tilt (b : Bool) : ℝ := if b then 2 else 1

private theorem flagCount_tilt {B : ℕ} (f : Fin B → Bool) :
    (2 : ℝ) ^ flagCount f = ∏ i, tilt (f i) := by
  classical
  rw [flagCount, ← Finset.prod_const]
  rw [Finset.prod_filter]
  rfl

/-- A Chernoff bound for the actual marked sites on one coordinate line
under the pinned product law. It applies before any activity or
retention conditioning. -/
theorem marked_line_tail (L : CutVolume.CellLine d B) (a : Site d) (p : I) (k : ℕ) :
    ((Retention.markedEnvironmentLaw d (p : ℝ))
      {η | k ≤ (markedLineSites (fun x => (η x).1) L a).card}).toReal ≤
      (1 + (p : ℝ))^B / (2 : ℝ)^k := by
  classical
  let ν := Measure.pi (fun _ : Fin B => Ber(true, false, p))
  let μ := Retention.markedEnvironmentLaw d (p : ℝ)
  let A : Set (Fin B → Bool) := {f | k ≤ flagCount f}
  have hm : Measurable (lineFlags L a) :=
    measurable_pi_iff.mpr fun i => measurable_fst.comp (measurable_pi_apply (L.site a i))
  have he :
      {η | k ≤ (markedLineSites (fun x => (η x).1) L a).card} = (lineFlags L a) ⁻¹' A := by
    ext η
    simp only [Set.mem_setOf_eq, Set.mem_preimage, A, markedLineSites_card_eq]
  have hatom := Measure.map_apply (μ := μ) hm A.to_countable.measurableSet
  rw [lineFlags_law] at hatom
  rw [he, ← hatom]
  let g (f : Fin B → Bool) : ℝ := (2 : ℝ)^flagCount f
  have hg : Integrable g ν := (SimpleFunc.ofFinite g).integrable_of_isFiniteMeasure
  have harea : A ⊆ {f | (2 : ℝ)^k ≤ g f} := by
    intro f hf
    exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hf
  have hmgf : ∫ f, g f ∂ν = (1 + (p : ℝ))^B := by
    simp only [g, flagCount_tilt]
    rw [integral_fintype_prod_eq_prod]
    have hi : ∫ b, tilt b ∂Ber(true, false, p) = 1 + (p : ℝ) := by
      rw [integral_bernoulliMeasure]
      simp [tilt]
      ring
    simp [hi]
  apply (le_div_iff₀ (by positivity)).mpr
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono harea))
    (by positivity)).trans ?_
  exact (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => by positivity) hg _).trans_eq hmgf

theorem marked_line_tail_exp (L : CutVolume.CellLine d B) (a : Site d) (p : I) (k : ℕ) :
    ((Retention.markedEnvironmentLaw d (p : ℝ))
      {η | k ≤ (markedLineSites (fun x => (η x).1) L a).card}).toReal ≤
      Real.exp ((B : ℝ) * p - k * Real.log 2) := by
  refine (marked_line_tail L a p k).trans ?_
  have hb : (1 + (p : ℝ))^B ≤ Real.exp ((B : ℝ) * p) := by
    have hh := Real.add_one_le_exp (p : ℝ)
    rw [add_comm] at hh
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith [p.property.1]) hh B
  calc
    _ ≤ Real.exp ((B : ℝ) * p) / (2 : ℝ)^k := div_le_div_of_nonneg_right hb (by positivity)
    _ = _ := by rw [Real.exp_sub, Real.exp_nat_mul (Real.log 2), Real.exp_log (by norm_num)]

theorem cellLine_card_le (d B : ℕ) :
    Fintype.card (CutVolume.CellLine d B) ≤ d * B ^ d := by
  have h := Fintype.card_le_of_injective
    (fun l : CutVolume.CellLine d B => (l.axis, l.base))
    (by intro a b he; cases a; cases b; simp_all)
  simpa [Fintype.card_prod] using h

/-- The good mark-cap event needed in the retained-cell defect charge
has an explicit annealed error in the original pinned flag law. No
independence between the different coordinate lines is required. -/
theorem cell_mark_cap_failure (a : Site d) (p : I) (cap : ℕ) :
    ((Retention.markedEnvironmentLaw d (p : ℝ))
      {η | ∃ L : CutVolume.CellLine d B, cap < (markedLineSites (fun x => (η x).1) L a).card}).toReal ≤
      (d * B^d : ℕ) * Real.exp ((B : ℝ) * p - (cap + 1 : ℕ) * Real.log 2) := by
  let μ := Retention.markedEnvironmentLaw d (p : ℝ)
  letI : IsFiniteMeasure μ := by unfold μ Retention.markedEnvironmentLaw; infer_instance
  let ev (L : CutVolume.CellLine d B) :=
    {η : Site d → Bool × Matching d | cap + 1 ≤ (markedLineSites (fun x => (η x).1) L a).card}
  let bound := Real.exp ((B : ℝ) * p - (cap + 1 : ℕ) * Real.log 2)
  have hsub : {η | ∃ L : CutVolume.CellLine d B, cap < (markedLineSites (fun x => (η x).1) L a).card}
      ⊆ ⋃ L, ev L := by
    rintro η ⟨L, hL⟩
    exact Set.mem_iUnion.mpr ⟨L, hL⟩
  have hu : μ {η | ∃ L : CutVolume.CellLine d B, cap < (markedLineSites (fun x => (η x).1) L a).card}
      ≤ ∑ L, μ (ev L) := (measure_mono hsub).trans (measure_iUnion_fintype_le _ _)
  have hfinite : (∑ L, μ (ev L)) ≠ ⊤ := ENNReal.sum_ne_top.mpr fun L _ => measure_ne_top μ _
  calc
    _ ≤ (∑ L, μ (ev L)).toReal := ENNReal.toReal_mono hfinite hu
    _ = ∑ L, (μ (ev L)).toReal := ENNReal.toReal_sum (fun L _ => measure_ne_top μ _)
    _ ≤ ∑ _ : CutVolume.CellLine d B, bound := Finset.sum_le_sum fun L _ => marked_line_tail_exp L a p (cap + 1)
    _ = (Fintype.card (CutVolume.CellLine d B) : ℝ) * bound := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast cellLine_card_le d B) (Real.exp_nonneg _)

/-- Adaptive self-connections in a retained cell are charged to the
unconditional expected number of incomplete physical lines. The mark-cap
error is now evaluated under the pinned independent flag law. -/
theorem adaptive_forceable_mass_with_mark_tail
    (V : CutVolume d) {corner : Site d}
    (cutoff : ℕ) (lo₁ lo₂ : Site d) (normal : Fin d) (K : ℕ) (hc : 1 < cutoff)
    (corners : Finset (Site d)) (hcell : ∀ c ∈ corners, CutVolume.cellSites c B ⊆ V.sites)
    (hcorner : corner ∈ corners) (cap L : ℕ) (p : I) (hp : 0 < (p : ℝ)) :
    let μ := Retention.markedEnvironmentLaw d (p : ℝ)
    ENNReal.ofReal ((1 / (2 * (d : ℝ) - 1)) ^ L) *
      μ (adaptiveForceable V cutoff lo₁ lo₂ normal K hc (CutVolume.cellSites corner B) L) ≤
      (∫⁻ η, ((incompleteLines (fun x => (η x).2) (hcell corner hcorner)).card : ℝ≥0∞) *
        (cap : ℝ≥0∞) ∂μ) +
      ENNReal.ofReal ((d * B^d : ℕ) * Real.exp ((B : ℝ) * p - (cap + 1 : ℕ) * Real.log 2)) := by
  classical
  dsimp only
  let μ := Retention.markedEnvironmentLaw d (p : ℝ)
  letI : IsFiniteMeasure μ := by unfold μ Retention.markedEnvironmentLaw; infer_instance
  let G : Set (Site d → Bool × Matching d) := {η |
    ∀ L : CutVolume.CellLine d B, (markedLineSites (fun x => (η x).1) L corner).card ≤ cap}
  have hm (L : CutVolume.CellLine d B) : MeasurableSet
      {η : Site d → Bool × Matching d | (markedLineSites (fun x => (η x).1) L corner).card ≤ cap} := by
    have h : {η : Site d → Bool × Matching d | (markedLineSites (fun x => (η x).1) L corner).card ≤ cap} =
        (lineFlags L corner) ⁻¹' {f | flagCount f ≤ cap} := by ext; simp [markedLineSites_card_eq]
    rw [h]
    exact (measurable_pi_iff.mpr fun i => measurable_fst.comp
      (measurable_pi_apply (L.site corner i))) (Set.to_countable _).measurableSet
  have hG : MeasurableSet G := by
    have h : G = ⋂ L : CutVolume.CellLine d B,
        {η | (markedLineSites (fun x => (η x).1) L corner).card ≤ cap} := by ext; simp [G]
    rw [h]
    exact MeasurableSet.iInter hm
  have htail : μ Gᶜ ≤
      ENNReal.ofReal ((d * B^d : ℕ) * Real.exp ((B : ℝ) * p - (cap + 1 : ℕ) * Real.log 2)) := by
    have he : Gᶜ = {η | ∃ L : CutVolume.CellLine d B,
        cap < (markedLineSites (fun x => (η x).1) L corner).card} := by ext; simp [G]
    have hh := ENNReal.ofReal_le_ofReal (cell_mark_cap_failure (B := B) corner p cap)
    rw [← he, ENNReal.ofReal_toReal (measure_ne_top μ _)] at hh
    exact hh
  have h := adaptive_forceable_retained_mass V cutoff lo₁ lo₂ normal K hc corners hcell hcorner
    cap L hp p.property.2 G hG (fun η hη l _ => hη l)
  exact h.trans (add_le_add (lintegral_mono' Measure.restrict_le_self le_rfl) htail)

/-- At twice the mean occupancy the one-cell cap error is exponentially
small in the mean, with only the count of candidate lines in front. -/
theorem cell_mark_cap_double_mean (a : Site d) (p : I) (cap : ℕ)
    (hcap : 2 * (B : ℝ) * p ≤ (cap + 1 : ℕ)) :
    ((Retention.markedEnvironmentLaw d (p : ℝ))
      {η | ∃ L : CutVolume.CellLine d B, cap < (markedLineSites (fun x => (η x).1) L a).card}).toReal ≤
      (d * B^d : ℕ) * Real.exp (-(2 * Real.log 2 - 1) * B * p) := by
  refine (cell_mark_cap_failure a p cap).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_right hcap (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  linarith only [h]

end LorentzMirror.Affine.Raw
