import LorentzMirror.Moments.TwoCutBoxComparison

namespace LorentzMirror.Moments

open MeasureTheory Homogenization
open scoped ENNReal

variable {d : ℕ}

noncomputable section

theorem isProbabilityMeasure_stationaryEscape (p : ℝ) (hd : 0 < d)
    (hθ : 0 < (stationaryLaw d p).real (centeredEscape d)) :
    IsProbabilityMeasure (stationaryEscapeLaw d p) := by
  letI := uniformPort_isProbability hd
  haveI : IsFiniteMeasure (stationaryLaw d p) := by unfold stationaryLaw; infer_instance
  unfold stationaryEscapeLaw
  apply ProbabilityTheory.cond_isProbabilityMeasure
  intro h
  simp [measureReal_def, h] at hθ

theorem midpointMoment_boundedSpeed (p : ℝ) (hd : 0 < d)
    (hθ : 0 < (stationaryLaw d p).real (centeredEscape d))
    (r : ℝ) (hr : 0 ≤ r) (n : ℕ) :
    midpointMoment (d := d) p r n ≤ ((n : ℝ)+1)^r := by
  letI := isProbabilityMeasure_stationaryEscape p hd hθ
  unfold midpointMoment
  have h := integral_mono_of_nonneg (μ := stationaryEscapeLaw d p)
    (f := fun z => ‖midpointDisplacement n z‖^r)
    (g := fun _ => ((n : ℝ)+1)^r)
    (Filter.Eventually.of_forall fun z => Real.rpow_nonneg (norm_nonneg _) _)
    (integrable_const _) (Filter.Eventually.of_forall fun z =>
      Real.rpow_le_rpow (norm_nonneg _)
        (norm_bondMidpoint_displacement_le z.1 (0,z.2) n) hr)
  simpa using h

/-- A bounded-speed finite prefix fills the integer times below the
admissible reciprocal cut rate. -/
theorem midpointMoment_allTimes_of_uniformCutMoment {B b : ℕ}
    (hB : 0 < B) (hb : 1 < b) (p : ℝ) (hp : 0 < p) (hp₁ : p ≤ 1) (hd : 0 < d)
    (hθ : 0 < (stationaryLaw d p).real (centeredEscape d))
    (hM : UniformCutMomentEstimate d B b p) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
      midpointMoment (d := d) p (41/20) N ≤ C * (N : ℝ)^(41/40 : ℝ) := by
  obtain ⟨C,hC,h⟩ := midpointMoment_41_20_of_uniformCutMoment hB hb p hp₁ hd hθ hM
  obtain ⟨K,hK⟩ := exists_nat_gt (max (1/p) 2)
  have hKp : 1/p < (K : ℝ) := (le_max_left _ _).trans_lt hK
  have hK₂ : 2 < K := by exact_mod_cast (le_max_right _ _).trans_lt hK
  let D := ((K : ℝ)+1)^(41/20 : ℝ)
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨C+D, by linarith, ?_⟩
  intro N
  by_cases hN : K ≤ N
  · have hN₂ : 2 ≤ N := hK₂.le.trans hN
    have hNp : 1/(2 * (N : ℝ)) ≤ p := by
      have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
      have hmul : 1 ≤ (N : ℝ)*p :=
        (div_le_iff₀ hp).1 (hKp.le.trans (Nat.cast_le.mpr hN))
      exact (div_le_iff₀ (by positivity)).2 (by nlinarith)
    have hh := h (N-2) (by simpa [Nat.sub_add_cancel hN₂] using hNp)
    exact (by simpa [Nat.sub_add_cancel hN₂] using hh : _ ≤ C * (N : ℝ)^(41/40 : ℝ)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  · by_cases hz : N = 0
    · subst N
      simp [midpointMoment, midpointDisplacement, Real.zero_rpow (by norm_num : (41/20 : ℝ) ≠ 0),
        Real.zero_rpow (by norm_num : (41/40 : ℝ) ≠ 0)]
    · have hpow : 1 ≤ (N : ℝ)^(41/40 : ℝ) := by
        simpa only [Real.one_rpow] using Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1)
          (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hz)) (by norm_num : (0 : ℝ) ≤ 41/40)
      calc
        _ ≤ ((N : ℝ)+1)^(41/20 : ℝ) := midpointMoment_boundedSpeed p hd hθ _ (by norm_num) N
        _ ≤ D := Real.rpow_le_rpow (by positivity)
          (add_le_add_left (Nat.cast_le.mpr (le_of_lt (not_le.mp hN))) _) (by norm_num)
        _ ≤ (C+D) * (N : ℝ)^(41/40 : ℝ) := by
          have hmul := mul_le_mul_of_nonneg_left hpow (add_nonneg hC.le hD)
          rw [mul_one] at hmul
          exact (le_add_of_nonneg_left hC.le).trans hmul

/-- Exact stationary (41/20) increment identity at integer times. -/
theorem midpointIncrementMoment_eq (p : ℝ) (hd : 0 < d) (j k : ℕ) :
    (∫ z : CenteredState d,
      ‖midpointDisplacement (j+k) z - midpointDisplacement j z‖^(41/20 : ℝ)
        ∂stationaryEscapeLaw d p) = midpointMoment (d := d) p (41/20) k := by
  let g := fun z : CenteredState d => ‖midpointDisplacement k z‖^(41/20 : ℝ)
  have hs := (centeredStep_preserves_escape p hd).iterate j
  have hm : Measurable g := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 41/20)).measurable.comp
    (measurable_midpointDisplacement (d := d) k).norm
  have hmap := integral_map hs.measurable.aemeasurable
    (f := g) (μ := stationaryEscapeLaw d p) hm.aestronglyMeasurable
  rw [hs.map_eq] at hmap
  unfold midpointMoment
  rw [hmap]
  apply integral_congr_ae
  filter_upwards with z
  rw [midpointDisplacement_add, add_sub_cancel_left]

theorem midpointIncrementMoment_le_of_uniformCutMoment {B b : ℕ}
    (hB : 0 < B) (hb : 1 < b) (p : ℝ) (hp : 0 < p) (hp₁ : p ≤ 1) (hd : 0 < d)
    (hθ : 0 < (stationaryLaw d p).real (centeredEscape d))
    (hM : UniformCutMomentEstimate d B b p) :
    ∃ C : ℝ, 0 < C ∧ ∀ j k : ℕ,
      (∫ z : CenteredState d,
        ‖midpointDisplacement (j+k) z - midpointDisplacement j z‖^(41/20 : ℝ)
          ∂stationaryEscapeLaw d p) ≤ C * (k : ℝ)^(41/40 : ℝ) := by
  obtain ⟨C,hC,h⟩ := midpointMoment_allTimes_of_uniformCutMoment hB hb p hp hp₁ hd hθ hM
  exact ⟨C,hC,fun j k => (midpointIncrementMoment_eq p hd j k).le.trans (h k)⟩

/-- The difference between the vertex and midpoint increments is at
most one lattice unit, independently of the travel time. -/
theorem norm_vertex_sub_midpoint_increment_le (z : CenteredState d) (j k : ℕ) :
    ‖(realSite (stateAt z.1 (0,z.2) (j+k)).1 - realSite (stateAt z.1 (0,z.2) j).1) -
      (midpointDisplacement (j+k) z - midpointDisplacement j z)‖ ≤ 1 := by
  let a := stateAt z.1 (0,z.2) (j+k)
  let b := stateAt z.1 (0,z.2) j
  have he : (realSite a.1 - realSite b.1) -
      (midpointDisplacement (j+k) z - midpointDisplacement j z) =
      (bondMidpoint b - realSite b.1) - (bondMidpoint a - realSite a.1) := by
    dsimp [midpointDisplacement, a, b]
    abel
  change ‖(realSite a.1 - realSite b.1) -
    (midpointDisplacement (j+k) z - midpointDisplacement j z)‖ ≤ 1
  rw [he]
  exact (norm_sub_le _ _).trans (by rw [norm_bondMidpoint_sub_site, norm_bondMidpoint_sub_site]; norm_num)

/-- The actual lattice positions inherit the integer increment power
from the midpoint estimate. -/
theorem vertexIncrementMoment_le_of_uniformCutMoment {B b : ℕ}
    (hB : 0 < B) (hb : 1 < b) (p : ℝ) (hp : 0 < p) (hp₁ : p ≤ 1) (hd : 0 < d)
    (hθ : 0 < (stationaryLaw d p).real (centeredEscape d))
    (hM : UniformCutMomentEstimate d B b p) :
    ∃ C : ℝ, 0 < C ∧ ∀ j k : ℕ,
      (∫ z : CenteredState d,
        ‖realSite (stateAt z.1 (0,z.2) (j+k)).1 - realSite (stateAt z.1 (0,z.2) j).1‖^(41/20 : ℝ)
          ∂stationaryEscapeLaw d p) ≤ C * (k : ℝ)^(41/40 : ℝ) := by
  obtain ⟨C,hC,h⟩ := midpointIncrementMoment_le_of_uniformCutMoment hB hb p hp hp₁ hd hθ hM
  refine ⟨(2 : ℝ)^(41/20 : ℝ)*(C+1), by positivity, ?_⟩
  letI := isProbabilityMeasure_stationaryEscape p hd hθ
  intro j k
  by_cases hk : k = 0
  · subst k
    simp [Real.zero_rpow (by norm_num : (41/20 : ℝ) ≠ 0),
      Real.zero_rpow (by norm_num : (41/40 : ℝ) ≠ 0)]
  have hpow : 1 ≤ (k : ℝ)^(41/40 : ℝ) := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1)
      (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hk)) (by norm_num : (0 : ℝ) ≤ 41/40)
  let f (z : CenteredState d) :=
    ‖realSite (stateAt z.1 (0,z.2) (j+k)).1 - realSite (stateAt z.1 (0,z.2) j).1‖^(41/20 : ℝ)
  let g (z : CenteredState d) := ‖midpointDisplacement (j+k) z - midpointDisplacement j z‖^(41/20 : ℝ)
  have hi : Integrable g (stationaryEscapeLaw d p) := by
    have he : Measurable g := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 41/20)).measurable.comp
      ((measurable_midpointDisplacement (d := d) (j+k)).sub (measurable_midpointDisplacement j)).norm
    refine (integrable_const ((((j+k : ℕ) + 1 : ℝ) + ((j : ℕ) + 1 : ℝ))^(41/20 : ℝ))).mono'
      he.aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact Real.rpow_le_rpow (norm_nonneg _) ((norm_sub_le _ _).trans
      (add_le_add (norm_bondMidpoint_displacement_le z.1 (0,z.2) (j+k))
        (norm_bondMidpoint_displacement_le z.1 (0,z.2) j))) (by norm_num)
  have hfg (z : CenteredState d) : f z ≤ (2 : ℝ)^(41/20 : ℝ) * (g z + 1) := by
    let a := realSite (stateAt z.1 (0,z.2) (j+k)).1 - realSite (stateAt z.1 (0,z.2) j).1
    let b := midpointDisplacement (j+k) z - midpointDisplacement j z
    have hnorm : ‖a‖ ≤ 2 * max ‖b‖ 1 := by
      have h₁ := norm_vertex_sub_midpoint_increment_le z j k
      have h₂ := norm_add_le (a-b) b
      rw [sub_add_cancel] at h₂
      exact h₂.trans (by
        change ‖a-b‖ ≤ 1 at h₁
        linarith [le_max_left ‖b‖ (1 : ℝ), le_max_right ‖b‖ (1 : ℝ)])
    refine (Real.rpow_le_rpow (norm_nonneg a) hnorm (by norm_num : (0 : ℝ) ≤ 41/20)).trans ?_
    rw [Real.mul_rpow (by norm_num) ((norm_nonneg b).trans (le_max_left _ _))]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    change _ ≤ ‖b‖^(41/20 : ℝ) + 1
    rcases le_total ‖b‖ (1 : ℝ) with h | h
    · rw [max_eq_right h, Real.one_rpow]
      linarith [Real.rpow_nonneg (norm_nonneg b) (41/20 : ℝ)]
    · rw [max_eq_left h]
      linarith
  have hI := integral_mono_of_nonneg (μ := stationaryEscapeLaw d p) (f := f)
    (Filter.Eventually.of_forall fun z => Real.rpow_nonneg (norm_nonneg _) _)
    ((hi.add (integrable_const 1)).const_mul ((2 : ℝ)^(41/20 : ℝ)))
    (Filter.Eventually.of_forall hfg)
  rw [integral_const_mul] at hI
  simp only [Pi.add_apply] at hI
  rw [integral_add hi (integrable_const _), integral_const, probReal_univ,
    one_smul] at hI
  refine hI.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [add_mul, one_mul]
  exact add_le_add (h j k) hpow

end
end LorentzMirror.Moments
