import LorentzMirror.Moments.StationaryMidpoint

namespace LorentzMirror.Moments

open MeasureTheory Homogenization
open scoped BigOperators ENNReal Classical

variable {d : ℕ}
local instance : MeasurableSpace (Option (ℕ × State d)) := ⊤
local instance : MeasurableSingletonClass (Option (ℕ × State d)) := ⟨fun _ => trivial⟩

noncomputable section

/-- The power observed on one exact positive terminal clock atom. -/
def twoCutMomentAtom (r : ℝ) (j : ℕ) (z : CenteredState d)
    (c : PhysicalBond d → Bool) : ℝ :=
  {c | terminalReadout z.1 (infiniteKept c) (0,z.2) =
      some (j+1, stateAt z.1 (0,z.2) (j+1))}.indicator
        (fun _ => ‖midpointDisplacement (j+1) z‖^r) c

theorem measurableSet_twoCutMomentAtom (j : ℕ) (z : CenteredState d) :
    MeasurableSet {c : PhysicalBond d → Bool |
      terminalReadout z.1 (infiniteKept c) (0,z.2) =
        some (j+1, stateAt z.1 (0,z.2) (j+1))} :=
  (measurable_infiniteTerminalReadout (0,z.2)).comp
    (measurable_const.prodMk measurable_id) (measurableSet_singleton _)

theorem twoCutMomentAtom_integral (r : ℝ) (j : ℕ) (z : CenteredState d)
    (hz : z ∈ centeredEscape d) (rate : unitInterval) :
    (∫ c, twoCutMomentAtom r j z c ∂latticeCutLaw d rate) =
      ((rate : ℝ)^2 * (1 - (rate : ℝ))^j) * ‖midpointDisplacement (j+1) z‖^r := by
  unfold twoCutMomentAtom
  rw [integral_indicator (measurableSet_twoCutMomentAtom j z), setIntegral_const, smul_eq_mul,
    terminalReadout_twoCut_probability z.1 (0,z.2) hz rate j]

/-- The exact normalized geometric weights after restricting to
nonreturning roots. The outer integral uses the original uniform
direction and iid environment, multiplied by the escape probability. -/
theorem twoCutMomentAtom_escape_integral (p r : ℝ) (hd : 0 < d) (j : ℕ) (rate : unitInterval) :
    (∫ z in centeredEscape d, ∫ c, twoCutMomentAtom r j z c ∂latticeCutLaw d rate
      ∂stationaryLaw d p) =
      (stationaryLaw d p).real (centeredEscape d) *
        (((rate : ℝ)^2 * (1-(rate : ℝ))^j) * midpointMoment (d := d) p r (j+1)) := by
  let μ := stationaryLaw d p
  let A := centeredEscape d
  let w := (rate : ℝ)^2 * (1-(rate : ℝ))^j
  have he : ∀ᵐ z ∂ μ.restrict A,
      (∫ c, twoCutMomentAtom r j z c ∂ latticeCutLaw d rate) =
        w * ‖midpointDisplacement (j+1) z‖^r := by
    filter_upwards [ae_restrict_mem (measurableSet_centeredEscape d)] with z hz
    exact twoCutMomentAtom_integral r j z hz rate
  rw [integral_congr_ae he, integral_const_mul]
  symm
  by_cases hzero : μ A = 0
  · have hrestrict : μ.restrict A = 0 := Measure.restrict_eq_zero.mpr hzero
    simp [μ, A, measureReal_def, hzero, hrestrict]
  · have hfinite : μ A ≠ ∞ := by
      letI := uniformPort_isProbability hd
      letI : IsFiniteMeasure μ := by unfold μ stationaryLaw; infer_instance
      exact measure_ne_top μ A
    unfold midpointMoment stationaryEscapeLaw ProbabilityTheory.cond
    rw [integral_smul_measure, measureReal_def, ENNReal.toReal_inv, smul_eq_mul]
    change (μ A).toReal * (w * ((μ A).toReal⁻¹ * _)) = _
    field_simp [ENNReal.toReal_ne_zero.mpr ⟨hzero,hfinite⟩] <;> rfl

/-- Unconditioned rooted power, restricted to the infinite orbit event. -/
def rootedEscapeAtom (r : ℝ) (j : ℕ) (v : Port d) (z : CutSampleSpace d) : ℝ :=
  if (z.1,v) ∈ centeredEscape d then twoCutMomentAtom r j (z.1,v) z.2 else 0

theorem rootedEscapeAtom_measurable (r : ℝ) (hr : 0 ≤ r) (j : ℕ) (v : Port d) :
    Measurable (rootedEscapeAtom r j v) := by
  have he : Measurable (fun z : CutSampleSpace d => (z.1,v)) :=
    measurable_fst.prodMk measurable_const
  have ht : MeasurableSet {z : CutSampleSpace d |
      terminalReadout z.1 (infiniteKept z.2) (0,v) =
        some (j+1, stateAt z.1 (0,v) (j+1))} :=
    measurableSet_eq_fun (measurable_infiniteTerminalReadout (0,v))
      ((measurable_of_countable (fun a : State d => some (j+1,a))).comp
        ((measurable_stateAt (0,v) (j+1)).comp measurable_fst))
  have hm := (Real.continuous_rpow_const hr).measurable.comp
    ((measurable_midpointDisplacement (d := d) (j+1)).comp he).norm
  convert ((hm.indicator ht).indicator ((measurableSet_centeredEscape d).preimage he)) using 1
  ext z
  simp [rootedEscapeAtom, twoCutMomentAtom, Set.indicator, he]

theorem rootedEscapeAtom_nonneg (r : ℝ) (j : ℕ) (v : Port d) (z : CutSampleSpace d) :
    0 ≤ rootedEscapeAtom r j v z := by
  simp only [rootedEscapeAtom, twoCutMomentAtom, Set.indicator]
  split_ifs <;> positivity

theorem rootedEscapeAtom_le (r : ℝ) (hr : 0 ≤ r) (j : ℕ) (v : Port d) (z : CutSampleSpace d) :
    rootedEscapeAtom r j v z ≤ ((j+1 : ℕ) + 1 : ℝ)^r := by
  simp only [rootedEscapeAtom, twoCutMomentAtom, Set.indicator]
  split_ifs <;> try positivity
  exact Real.rpow_le_rpow (norm_nonneg _) (norm_bondMidpoint_displacement_le z.1 (0,v) (j+1)) hr

theorem integrable_rootedEscapeAtom (r : ℝ) (hr : 0 ≤ r) (j : ℕ) (v : Port d)
    (p : ℝ) (rate : unitInterval) :
    Integrable (rootedEscapeAtom r j v) (cutSampleLaw d p rate) := by
  refine (integrable_const (((j+1 : ℕ) + 1 : ℝ)^r)).mono'
    (rootedEscapeAtom_measurable r hr j v).aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_of_nonneg (rootedEscapeAtom_nonneg r j v z)]
  exact rootedEscapeAtom_le r hr j v z

private theorem integral_uniformPort (d : ℕ) (hd : 0 < d) (f : Port d → ℝ) :
    (∫ v, f v ∂uniformPort d) = (∑ v, f v) / (2 * d : ℝ) := by
  classical
  unfold uniformPort Measure.uniformOfFinset
  rw [integral_finsetSum_measure]
  · simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      Nat.cast_mul, Nat.cast_ofNat, integral_smul_measure, ENNReal.toReal_inv,
      ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_natCast, integral_dirac, smul_eq_mul, ← Finset.mul_sum]
    ring
  · intro i _
    exact (integrable_dirac (a := i) (f := f) (by simp)).smul_measure
      (by simp [Finset.card_univ,Fintype.card_prod,hd.ne'])

/-- Summing each orientation under the original unconditioned frozen
and cut fields gives exactly (2d) times the stationary normalized
nonreturning two-cut contribution. -/
theorem sum_integral_rootedEscapeAtom (r p : ℝ) (hr : 0 ≤ r) (hd : 0 < d)
    (j : ℕ) (rate : unitInterval) :
    (∑ v, ∫ z, rootedEscapeAtom r j v z ∂cutSampleLaw d p rate) =
      (2 * d : ℝ) * ((stationaryLaw d p).real (centeredEscape d) *
        (((rate : ℝ)^2 * (1-(rate : ℝ))^j) * midpointMoment (d := d) p r (j+1))) := by
  letI := uniformPort_isProbability hd
  let μ := stationaryLaw d p
  letI : IsFiniteMeasure μ := by unfold μ stationaryLaw; infer_instance
  let w := (rate : ℝ)^2 * (1-(rate : ℝ))^j
  let g (z : CenteredState d) := (centeredEscape d).indicator
    (fun z => w * ‖midpointDisplacement (j+1) z‖^r) z
  have hg : Integrable g μ := by
    have hmeas : Measurable g :=
      (measurable_const.mul ((Real.continuous_rpow_const hr).measurable.comp
        (measurable_midpointDisplacement (d := d) (j+1)).norm)).indicator
        (measurableSet_centeredEscape d)
    refine (integrable_const (w*(((j+1 : ℕ) + 1 : ℝ)^r))).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards with z
    have hw : 0 ≤ w := by
      dsimp [w]
      exact mul_nonneg (sq_nonneg _) (pow_nonneg (sub_nonneg.mpr rate.property.2) _)
    have hpow := Real.rpow_le_rpow (norm_nonneg _)
      (norm_bondMidpoint_displacement_le z.1 (0,z.2) (j+1)) hr
    by_cases hz : z ∈ centeredEscape d
    · rw [show g z = w * ‖midpointDisplacement (j+1) z‖^r from Set.indicator_of_mem hz _ , Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hw (Real.rpow_nonneg (norm_nonneg _) _))]
      exact mul_le_mul_of_nonneg_left hpow hw
    · simp only [g, Set.indicator_of_notMem hz, Real.norm_eq_abs, abs_zero]
      exact mul_nonneg hw (Real.rpow_nonneg (by positivity) _)
  have hv (v : Port d) :
      (∫ z, rootedEscapeAtom r j v z ∂cutSampleLaw d p rate) =
        ∫ ω, g (ω,v) ∂environmentLaw d p := by
    have hi := integrable_rootedEscapeAtom r hr j v p rate
    unfold cutSampleLaw at hi ⊢
    rw [integral_prod _ hi]
    apply integral_congr_ae
    filter_upwards with ω
    by_cases hz : (ω,v) ∈ centeredEscape d
    · simpa only [rootedEscapeAtom, if_pos hz, g, Set.indicator_of_mem hz] using
        twoCutMomentAtom_integral r j (ω,v) hz rate
    · simp [rootedEscapeAtom, g, hz]
  have hnorm : (∫ z, g z ∂μ) = (∑ v, ∫ ω, g (ω,v) ∂environmentLaw d p) / (2 * d : ℝ) := by
    unfold μ stationaryLaw at hg ⊢
    rw [integral_prod_symm _ hg, integral_uniformPort d hd]
  have hmask :
      (∫ z, g z ∂μ) =
        μ.real (centeredEscape d) * (w * midpointMoment (d := d) p r (j+1)) := by
    rw [show g = (centeredEscape d).indicator (fun z => w * ‖midpointDisplacement (j+1) z‖^r) by rfl,
      integral_indicator (measurableSet_centeredEscape d)]
    rw [← twoCutMomentAtom_escape_integral p r hd j rate]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (measurableSet_centeredEscape d)] with z hz
    exact (twoCutMomentAtom_integral r j z hz rate).symm
  rw [hmask] at hnorm
  simp_rw [hv]
  have hn : (2 * d : ℝ) ≠ 0 := by positivity
  exact (eq_div_iff hn).mp hnorm |>.symm.trans (by ring)

end
end LorentzMirror.Moments
