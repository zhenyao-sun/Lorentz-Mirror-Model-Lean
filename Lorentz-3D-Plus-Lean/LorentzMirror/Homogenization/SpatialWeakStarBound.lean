import LorentzMirror.Homogenization.SpatialTestedStar

open Filter MeasureTheory Set
open scoped Classical ENNReal BigOperators Topology unitInterval

namespace LorentzMirror.Homogenization

theorem weakLp_ae_zero_of_integral_norm_zero
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (W : ℕ → Ω → ℂ) (hW : ∀ n, Integrable (W n) μ) (w : Lp ℂ 2 μ)
    (hsmall : Tendsto (fun n => ∫ z, ‖W n z‖ ∂μ) atTop (𝓝 0))
    (hweak : ∀ g : Lp ℂ 2 μ, Tendsto (fun n => ∫ z, star (W n z) * g z ∂μ)
      atTop (𝓝 (inner ℂ w g))) : ∀ᵐ z ∂μ, w z = 0 := by
  let f (z : Ω) := w z / ((1 + ‖w z‖ : ℝ) : ℂ)
  have hw : AEStronglyMeasurable (fun z => w z) μ := Lp.aestronglyMeasurable w
  have hfc : Continuous (fun z : ℂ => z / ((1 + ‖z‖ : ℝ) : ℂ)) :=
    continuous_id.div (Complex.continuous_ofReal.comp (continuous_const.add continuous_norm))
      (fun z => by exact_mod_cast (show (1 + ‖z‖ : ℝ) ≠ 0 by positivity))
  have hfm : AEStronglyMeasurable f μ := hfc.comp_aestronglyMeasurable hw
  have hfb (z : Ω) : ‖f z‖ ≤ 1 := by
    have hp : 0 < 1 + ‖w z‖ := by positivity
    change ‖w z / ((1 + ‖w z‖ : ℝ) : ℂ)‖ ≤ 1
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hp.le,div_le_one hp]
    linarith
  have hf : MemLp f 2 μ := MemLp.of_bound hfm 1 (Eventually.of_forall hfb)
  let g := hf.toLp f
  have hgf : (fun z => g z) =ᵐ[μ] f := MemLp.coeFn_toLp hf
  have h₁ : Tendsto (fun n => ∫ z, star (W n z) * f z ∂μ) atTop (𝓝 (inner ℂ w g)) := by
    refine (hweak g).congr fun n => integral_congr_ae ?_
    filter_upwards [hgf] with z hz using by rw [hz]
  have h₂ : Tendsto (fun n => ∫ z, star (W n z) * f z ∂μ) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) hsmall
    exact norm_integral_le_of_norm_le (hW n).norm
      (Eventually.of_forall fun z => by
        rw [norm_mul,norm_star]
        exact mul_le_of_le_one_right (norm_nonneg _) (hfb z))
  have hz := tendsto_nhds_unique h₁ h₂
  rw [L2.inner_def] at hz
  let R (z : Ω) := ‖w z‖^2 / (1 + ‖w z‖)
  have hid : (fun z => inner ℂ (w z) (g z)) =ᵐ[μ] (fun z => (R z : ℂ)) := by
    filter_upwards [hgf] with z h using by
      change _ = _
      rw [h]
      change f z * star (w z) = _
      unfold f R
      rw [div_mul_eq_mul_div,Complex.star_def,Complex.mul_conj',Complex.ofReal_div]
      norm_cast
  have hI : Integrable R μ := by
    have hi := (L2.integrable_inner (𝕜 := ℂ) w g).congr hid
    exact (Complex.reCLM.integrable_comp hi).congr (Eventually.of_forall fun z => by simp)
  have hzero : (∫ z, R z ∂μ) = 0 := by
    have hh := integral_congr_ae hid
    rw [hz, integral_complex_ofReal] at hh
    exact_mod_cast hh.symm
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ => by positivity) hI).mp hzero] with z h
  have hpos : 0 < 1 + ‖w z‖ := by positivity
  rcases div_eq_zero_iff.mp (show ‖w z‖ ^ 2 / (1 + ‖w z‖) = 0 from h) with hh | hh
  · exact norm_eq_zero.mp (by nlinarith)
  · exact (hpos.ne' hh).elim

open LorentzMirror.Moments LorentzMirror.Retention

variable {b B d : ℕ} [NeZero b] [NeZero B]
variable {P A : Type*} [Fintype P] [Fintype A]
variable [MeasurableSpace A] [MeasurableSingletonClass A]

set_option maxHeartbeats 800000 in
/-- The full star of normalized atoms has small L¹ norm, uniformly
in the partition depth. The phase test has modulus at most one. -/
theorem normalizedDepartureStar_integral_norm_le
    (D : DeparturePartition b d P A) (L M K slope : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (p : ℝ) (rate : I) (ε : ℝ) (hε : 0 < ε) (hrate : (rate : ℝ) = ε^2)
    (k : Space d) (Z : RootedSignedSample b d → ℂ)
    (hZ : Measurable Z) (hZb : ∀ z, ‖Z z‖ ≤ 1)
    (x : Space d) (y : AmbientCell d B) (port : Port d) :
    (∫ z, ‖∑ a : Port d, normalizedDepartureSlotField (B := B)
      D L M K slope rank p rate ε k (.inl (walkCellState 0 (y,a))) Z (x,z)‖
        ∂zeroObservedLaw b d p rank) ≤ (Fintype.card (WalkCellPort d B) : ℝ) * ε := by
  let μ := zeroObservedLaw b d p rank
  let R := D.zero (B := B) L M K slope
  let mass (i : A) := μ.real {z | R z = i}
  let U (a : Port d) (i : A) := spatialDepartureAtomExpectation (B := B)
    D L M K slope rank p rate ε k (.inl (walkCellState 0 (y,a))) Z (x,i)
  let S (i : A) := ∑ a, U a i
  let F (i : A) := ‖S i / (mass i : ℂ)‖
  let c (i : A) := if mass i = 0 then 0 else star (S i) / (‖S i‖ : ℂ)
  have hc (i : A) : ‖c i‖ ≤ 1 := by
    by_cases hi : mass i = 0
    · simp [c,hi]
    · rw [show c i = _ from if_neg hi,norm_div,norm_star,Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _)]
      by_cases h : ‖S i‖ = 0 <;> simp [h]
  have hphase (i : A) : c i * S i = (if mass i = 0 then 0 else ‖S i‖ : ℝ) := by
    by_cases hi : mass i = 0
    · simp [c,hi]
    · rw [if_neg hi,show c i = _ from if_neg hi,div_mul_eq_mul_div,mul_comm (star (S i)),
        Complex.star_def,Complex.mul_conj']
      by_cases h : ‖S i‖ = 0
      · simp [h]
      · rw [pow_two,mul_div_cancel_right₀ _ (by exact_mod_cast h)]
  have hstar := norm_spatialDepartureStar_pairing_le (B := B) D L M K slope rank hr hb p
    rate ε hε hrate k Z hZ hZb x y port c 1 zero_le_one hc
  change ‖∑ a, ∑ i, c i * U a i‖ ≤ _ at hstar
  rw [Finset.sum_comm] at hstar
  simp_rw [← Finset.mul_sum] at hstar
  change ‖∑ i, c i * S i‖ ≤ _ at hstar
  simp_rw [hphase, ← Complex.ofReal_sum] at hstar
  have hnonneg : 0 ≤ ∑ i : A, if mass i = 0 then 0 else ‖S i‖ :=
    Finset.sum_nonneg fun i _ => by split <;> positivity
  rw [Complex.norm_real,Real.norm_of_nonneg hnonneg,one_mul] at hstar
  let _ : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let _ : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  let _ : IsProbabilityMeasure (rootedZeroSignedLaw b d p) := by unfold rootedZeroSignedLaw; infer_instance
  let _ : IsFiniteMeasure μ := by unfold μ zeroObservedLaw; infer_instance
  have hR := D.measurable_zero (B := B) L M K slope
  have hF : Measurable F := measurable_of_finite F
  have hFi : Integrable F (μ.map R) := Integrable.of_finite
  calc
    _ = ∫ z, F (R z) ∂μ := by
      apply integral_congr_ae
      refine Eventually.of_forall fun z => ?_
      change ‖∑ a, U a (R z) / (mass (R z) : ℂ)‖ = _
      rw [← Finset.sum_div]
    _ = ∫ i, F i ∂μ.map R := (integral_map hR.aemeasurable hF.aestronglyMeasurable).symm
    _ = ∑ i : A, if mass i = 0 then 0 else ‖S i‖ := by
      rw [integral_fintype hFi]
      apply Finset.sum_congr rfl
      intro i _
      rw [smul_eq_mul,measureReal_def,Measure.map_apply hR (measurableSet_singleton i)]
      change mass i * F i = _
      by_cases h : mass i = 0
      · simp [h]
      · rw [if_neg h]
        change mass i * ‖S i / (mass i : ℂ)‖ = _
        rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (show 0 ≤ mass i from measureReal_nonneg),
          mul_comm,div_mul_cancel₀ _ h]
    _ ≤ _ := hstar


end LorentzMirror.Homogenization
