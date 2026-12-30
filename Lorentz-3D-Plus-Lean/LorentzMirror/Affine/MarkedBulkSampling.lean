import LorentzMirror.Affine.PhysicalFaceScoreAverage
import LorentzMirror.Affine.ShortJumpMoment
import LorentzMirror.Affine.BulkTrial

open MeasureTheory ProbabilityTheory
open scoped Classical BigOperators ENNReal unitInterval

namespace LorentzMirror.Affine
open Moments Retention

noncomputable section

variable {d : ℕ} (sites : Finset (Site d))

abbrev MarkedRootSample := (MarkedSample sites × CutSample sites) × sites

def finiteRootMarked : Set (MarkedRootSample sites) :=
  {z | (z.1.1 z.2).1 = true}

def finiteRootLaw (p : ℝ) (rate : I) : Measure (MarkedRootSample sites) :=
  (markedFiniteLaw sites p rate).prod (uniformOn (Set.univ : Set sites))

theorem integral_finiteRootLaw (p : ℝ) (rate : I) [Nonempty sites]
    (f : MarkedRootSample sites → ℝ) :
    (∫ z, f z ∂finiteRootLaw sites p rate) =
      (∫ z, ∑ x : sites, f (z,x) ∂markedFiniteLaw sites p rate) / sites.card := by
  let : IsProbabilityMeasure (markedFiniteLaw sites p rate) := by unfold markedFiniteLaw; infer_instance
  unfold finiteRootLaw
  rw [integral_prod _ Integrable.of_finite, ← integral_div]
  apply integral_congr_ae
  filter_upwards with z
  simpa only [Fintype.card_coe] using integral_uniform_finite (fun x : sites => f (z,x))

/-- The root flag has precisely the original site mass under the
independently sampled uniform vertex and cut field. -/
theorem finiteRootMarked_mass (p : ℝ) (rate : I) [Nonempty sites] :
    (finiteRootLaw sites p rate).real (finiteRootMarked sites) = density p := by
  let S := finiteRootMarked sites
  let f := S.indicator (1 : MarkedRootSample sites → ℝ)
  rw [← integral_indicator_one (S.toFinite.measurableSet) (μ := finiteRootLaw sites p rate),
    integral_finiteRootLaw]
  have h (z : MarkedSample sites × CutSample sites) :
      (∑ x : sites, f (z,x)) =
        ((Finset.univ.filter (fun x : sites => (z.1 x).1 = true)).card : ℝ) := by
    rw [Finset.card_filter,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : (z.1 x).1 = true <;> simp [f,S,finiteRootMarked,hx]
  change (∫ z, ∑ x : sites, f (z,x) ∂markedFiniteLaw sites p rate) / sites.card = _
  simp_rw [h]
  have hm : (markedFiniteLaw sites p rate).map Prod.fst = markedBoxLaw sites p := by simp [markedFiniteLaw]
  let count (u : MarkedSample sites) : ℝ :=
    ((Finset.univ.filter (fun x : sites => (u x).1 = true)).card : ℝ)
  change (∫ z, count z.1 ∂markedFiniteLaw sites p rate) / sites.card = _
  rw [← integral_map measurable_fst.aemeasurable (measurable_of_countable count).aestronglyMeasurable,
    hm, mean_marked_sites]
  have hn : (sites.card : ℝ) ≠ 0 := by
    exact_mod_cast (show sites.card ≠ 0 by simpa only [Fintype.card_coe] using
      (Fintype.card_pos.ne' : Fintype.card sites ≠ 0))
  exact mul_div_cancel_right₀ _ hn

/-- Conditioning the physical uniform vertex on being marked recovers
the (pV) denominator, with the remaining marked vertices outside the
core contributing zero through the actual score's support. -/
theorem integral_conditioned_finiteRoot (p : ℝ) (rate : I) [Nonempty sites]
    (hp : 0 < p) (hp1 : p ≤ 1)
    (f : MarkedRootSample sites → ℝ)
    (hsupport : ∀ z, z ∉ finiteRootMarked sites → f z = 0) :
    (∫ z, f z ∂cond (finiteRootLaw sites p rate) (finiteRootMarked sites)) =
      (∫ z, ∑ x : sites, f (z,x) ∂markedFiniteLaw sites p rate) / (p*sites.card) := by
  let S := finiteRootMarked sites
  let μ := finiteRootLaw sites p rate
  have he : S.indicator f = f := by
    funext z
    by_cases hz : z ∈ S
    · exact Set.indicator_of_mem hz _
    · rw [Set.indicator_of_notMem hz, hsupport z hz]
  have hmass : μ.real S = p := by
    rw [finiteRootMarked_mass, density, max_eq_right hp.le, min_eq_right hp1]
  change (∫ z, f z ∂cond μ S) = _
  rw [ProbabilityTheory.cond,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul]
  change (μ.real S)⁻¹ * (∫ z in S, f z ∂μ) = _
  rw [hmass, ← integral_indicator S.toFinite.measurableSet,he,integral_finiteRootLaw]
  rw [inv_mul_eq_div, div_div, mul_comm (sites.card : ℝ)]

/-- The physical bulk score is supported on marked roots for the
folded report core, including on failed coupling samples. -/
theorem finiteRoot_bulkTrial_support
    (core : MarkedSample sites × CutSample sites → Finset (Site d))
    (hcore : ∀ z (x : sites), x.val ∈ core z → (z.1 x).1 = true)
    (O : ∀ z, (sampleVolume sites z.2).PathSigns (profileEnvironment sites z.1))
    (axis : Fin d) (p : ℝ) (K : ℕ)
    (z : MarkedRootSample sites) (hz : z ∉ finiteRootMarked sites) :
    Affine.CutVolume.bulkTrialAt (sampleVolume sites z.1.2)
      (profileEnvironment sites z.1.1) (core z.1) (O z.1) axis p K z.2 = 0 := by
  apply Affine.CutVolume.bulkTrialAt_eq_zero_of_not_core
  exact fun hx => hz (hcore z.1 z.2 hx)

end
end LorentzMirror.Affine
