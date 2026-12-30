import LorentzMirror.Moments.MeshIncrementBound
import LorentzMirror.Moments.DyadicTightness

namespace LorentzMirror.Moments

open MeasureTheory Homogenization
open scoped NNReal ENNReal

variable {d : ℕ}

noncomputable section

def stationaryVertex (z : CenteredState d) (j : ℕ) : Space d :=
  realSite (stateAt z.1 (0,z.2) j).1

theorem measurable_stationaryVertex (j : ℕ) : Measurable (fun z : CenteredState d => stationaryVertex z j) := by
  apply measurable_from_prod_countable_left
  intro v
  change Measurable (fun ω => realSite (stateAt ω (0,v) j).1)
  exact (measurable_of_countable (fun a : State d => realSite a.1)).comp (measurable_stateAt (0,v) j)

theorem stationaryVertex_singleStep (z : CenteredState d) (j : ℕ) :
    ‖stationaryVertex z (j+1) - stationaryVertex z j‖ = 1 := by
  unfold stationaryVertex
  rw [stateAt_succ]
  change ‖realSite ((stateAt z.1 (0,z.2) j).1 + (stateAt z.1 (0,z.2) j).2.displacement) -
    realSite (stateAt z.1 (0,z.2) j).1‖ = 1
  rw [realSite_add, add_sub_cancel_left]
  exact norm_realSite_displacement _

theorem integrable_stationaryVertex_increment (p : ℝ) (j k : ℕ) :
    Integrable (fun z : CenteredState d => ‖stationaryVertex z (j+k) - stationaryVertex z j‖^(41/20 : ℝ))
      (stationaryEscapeLaw d p) := by
  letI : IsFiniteMeasure (stationaryEscapeLaw d p) := by unfold stationaryEscapeLaw; infer_instance
  have hm := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 41/20)).measurable.comp
    ((measurable_stationaryVertex (d := d) (j+k)).sub (measurable_stationaryVertex j)).norm
  refine (integrable_const ((k : ℝ)^(41/20 : ℝ))).mono' hm.aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  apply Real.rpow_le_rpow (norm_nonneg _) _ (by norm_num)
  let a := stateAt z.1 (0,z.2) j
  have he : stateAt z.1 (0,z.2) (j+k) = stateAt z.1 a k := by
    unfold a stateAt
    rw [Nat.add_comm, Function.iterate_add_apply]
  simpa only [stationaryVertex, he] using norm_stateAt_sub_root_le z.1 a k

def centeredInterpolatedPath (p : ℝ) (n : ℕ) (z : CenteredState d) : Path d where
  toFun t := Real.sqrt (p / (n : ℝ)) • linearAt (stationaryVertex z) ((n : ℝ≥0) * t)
  continuous_toFun := by
    exact (continuous_const (y := Real.sqrt (p / (n : ℝ)))).smul
      ((continuous_linearAt _).comp (continuous_const.mul continuous_id))

theorem measurable_centeredInterpolatedPath (p : ℝ) (n : ℕ) :
    Measurable (centeredInterpolatedPath (d := d) p n) := by
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  let u : ℝ := ((n : ℝ≥0) * t : ℝ≥0)
  let j := ⌊u⌋₊
  change Measurable (fun z => Real.sqrt (p/(n : ℝ)) •
    ((1-(u-j)) • stationaryVertex z j + (u-j) • stationaryVertex z (j+1)))
  exact (measurable_const (a := Real.sqrt (p/(n : ℝ)))).smul
    (((measurable_const (a := (1-(u-j) : ℝ))).smul (measurable_stationaryVertex (d := d) j)).add
      ((measurable_const (a := (u-j : ℝ))).smul (measurable_stationaryVertex (d := d) (j+1))))

theorem centeredInterpolatedPath_zero (p : ℝ) (n : ℕ) (z : CenteredState d) :
    centeredInterpolatedPath p n z 0 = 0 := by
  change Real.sqrt (p/(n : ℝ)) • linearAt (stationaryVertex z) ((n : ℝ≥0)*0) = 0
  rw [mul_zero, ← Nat.cast_zero, linearAt_natCast]
  simp [stationaryVertex]

private theorem interpolation_scale_rpow {p n t : ℝ}
    (hp : 0 ≤ p) (hn : 0 < n) (ht : 0 ≤ t) :
    (Real.sqrt (p/n))^(41/20 : ℝ) * (n*t)^(41/40 : ℝ) =
      p^(41/40 : ℝ) * t^(41/40 : ℝ) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (div_nonneg hp hn.le),
    show (1/2 : ℝ)*(41/20) = 41/40 by norm_num,
    Real.div_rpow hp hn.le, Real.mul_rpow hn.le ht]
  have hne := (Real.rpow_pos_of_pos hn (41/40 : ℝ)).ne'
  field_simp [hne]

theorem centeredInterpolated_increment_le_of_uniformCutMoment {B b : ℕ}
    (hB : 0 < B) (hb : 1 < b) (p : ℝ) (hp : 0 < p) (hp₁ : p ≤ 1) (hd : 0 < d)
    (hθ : 0 < (stationaryLaw d p).real (centeredEscape d))
    (hM : UniformCutMomentEstimate d B b p) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 0 < n → ∀ s t : ℝ≥0,
      (∫ z : CenteredState d,
        dist (centeredInterpolatedPath p n z s) (centeredInterpolatedPath p n z t)^(41/20 : ℝ)
          ∂stationaryEscapeLaw d p) ≤ K * dist s t^(41/40 : ℝ) := by
  obtain ⟨C,hC,h⟩ := vertexIncrementMoment_le_of_uniformCutMoment hB hb p hp hp₁ hd hθ hM
  let D := (1 + (2 : ℝ)^(41/20 : ℝ) * ((2 : ℝ)^(41/20 : ℝ) + C*(2 : ℝ)^(41/40 : ℝ)))
  refine ⟨D * p^(41/40 : ℝ), by unfold D; positivity, ?_⟩
  letI := isProbabilityMeasure_stationaryEscape p hd hθ
  have hinc (n : ℕ) (hn : 0 < n) (s t : ℝ≥0) (hst : s ≤ t) :
      (∫ z : CenteredState d,
        dist (centeredInterpolatedPath p n z s) (centeredInterpolatedPath p n z t)^(41/20 : ℝ)
          ∂stationaryEscapeLaw d p) ≤ (D*p^(41/40 : ℝ))*dist s t^(41/40 : ℝ) := by
    let s' : ℝ≥0 := n*s
    let t' : ℝ≥0 := n*t
    have hst' : s' ≤ t' := mul_le_mul_of_nonneg_left hst (show (0 : ℝ≥0) ≤ n by positivity)
    have hbnd := integral_linearAt_increment_le (stationaryEscapeLaw d p) stationaryVertex
      (fun z j => (stationaryVertex_singleStep z j).le) C hC.le
      (integrable_stationaryVertex_increment p) h hst'
    have he (z : CenteredState d) :
        dist (centeredInterpolatedPath p n z s) (centeredInterpolatedPath p n z t)^(41/20 : ℝ) =
          (Real.sqrt (p/(n : ℝ)))^(41/20 : ℝ) *
            ‖linearAt (stationaryVertex z) t' - linearAt (stationaryVertex z) s'‖^(41/20 : ℝ) := by
      rw [dist_comm, dist_eq_norm]
      change ‖Real.sqrt (p/(n : ℝ)) • linearAt (stationaryVertex z) t' -
        Real.sqrt (p/(n : ℝ)) • linearAt (stationaryVertex z) s'‖^(41/20 : ℝ) = _
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.mul_rpow (Real.sqrt_nonneg _) (norm_nonneg _)]
    simp_rw [he, integral_const_mul]
    calc
      _ ≤ (Real.sqrt (p/(n : ℝ)))^(41/20 : ℝ) * (D * ((t' : ℝ)-(s' : ℝ))^(41/40 : ℝ)) :=
        mul_le_mul_of_nonneg_left hbnd (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
      _ = _ := by
        have ht : (0 : ℝ) ≤ (t : ℝ)-(s : ℝ) := sub_nonneg.mpr hst
        rw [show (t' : ℝ)-(s' : ℝ) = (n : ℝ)*((t : ℝ)-(s : ℝ)) by
          dsimp [s',t']; push_cast; ring]
        rw [mul_left_comm (Real.sqrt (p/(n : ℝ))^(41/20 : ℝ)),
          interpolation_scale_rpow hp.le (Nat.cast_pos.mpr hn) ht, ← mul_assoc,
          NNReal.dist_eq, abs_sub_comm, abs_of_nonneg ht]
  intro n hn s t
  rcases le_total s t with hst | hts
  · exact hinc n hn s t hst
  · simpa only [dist_comm s t, dist_comm (centeredInterpolatedPath p n _ s)
      (centeredInterpolatedPath p n _ t)] using hinc n hn t s hts

theorem integrable_centeredInterpolated_increment (p : ℝ) (n : ℕ) (s t : ℝ≥0) :
    Integrable (fun z : CenteredState d =>
      dist (centeredInterpolatedPath p n z s) (centeredInterpolatedPath p n z t)^(41/20 : ℝ))
        (stationaryEscapeLaw d p) := by
  letI : IsFiniteMeasure (stationaryEscapeLaw d p) := by unfold stationaryEscapeLaw; infer_instance
  let a := fun (z : CenteredState d) (u : ℝ≥0) => centeredInterpolatedPath p n z u
  let K (u : ℝ≥0) : ℝ := Real.sqrt (p/(n : ℝ)) * (⌊(n : ℝ)*u⌋₊ + 1)
  have hK (z : CenteredState d) (u : ℝ≥0) : ‖a z u‖ ≤ K u := by
    let u' : ℝ≥0 := n*u
    let j := ⌊(u' : ℝ)⌋₊
    have h := norm_linearAt_sub_floor_le (stationaryVertex z)
      (fun j => (stationaryVertex_singleStep z j).le) u'
    have hv : ‖stationaryVertex z j‖ ≤ j := by
      simpa [stationaryVertex] using norm_stateAt_sub_root_le z.1 (0,z.2) j
    have hnorm : ‖linearAt (stationaryVertex z) u'‖ ≤ (j : ℝ)+1 := by
      have hh := norm_add_le (linearAt (stationaryVertex z) u' - stationaryVertex z j)
        (stationaryVertex z j)
      rw [sub_add_cancel] at hh
      exact hh.trans (add_le_add h hv |>.trans_eq (add_comm _ _))
    change ‖Real.sqrt (p/(n : ℝ)) • linearAt (stationaryVertex z) u'‖ ≤ K u
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg _)
  have hmeas (u : ℝ≥0) : Measurable (fun z => a z u) :=
    (continuous_eval_const u).measurable.comp (measurable_centeredInterpolatedPath p n)
  have hm := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 41/20)).measurable.comp
    ((hmeas s).dist (hmeas t))
  refine (integrable_const ((K s + K t)^(41/20 : ℝ))).mono' hm.aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg dist_nonneg _)]
  apply Real.rpow_le_rpow dist_nonneg _ (by norm_num)
  rw [dist_eq_norm]
  exact (norm_sub_le _ _).trans (add_le_add (hK z s) (hK z t))

/-- The original centered escape-conditioned laws of the scaled
interpolations are tight once the uniform finite endpoint estimate
and positive escape probability are established. -/
theorem tight_centeredInterpolatedPath_of_uniformCutMoment {B b : ℕ}
    (hB : 0 < B) (hb : 1 < b) (p : ℝ) (hp : 0 < p) (hp₁ : p ≤ 1) (hd : 0 < d)
    (hθ : 0 < (stationaryLaw d p).real (centeredEscape d))
    (hM : UniformCutMomentEstimate d B b p) :
    IsTightMeasureSet
      { μ : Measure (Path d) | ∃ n : ℕ, 0 < n ∧
        μ = (stationaryEscapeLaw d p).map (centeredInterpolatedPath p n) } := by
  obtain ⟨K,hK,hinc⟩ :=
    centeredInterpolated_increment_le_of_uniformCutMoment hB hb p hp hp₁ hd hθ hM
  refine tight_of_rMoment_increments (0 : Space d) ?_ (ENNReal.ofReal K) ENNReal.ofReal_ne_top ?_ ?_
  · rintro μ ⟨n,hn,rfl⟩
    rw [ae_map_iff (measurable_centeredInterpolatedPath p n).aemeasurable]
    · exact Filter.Eventually.of_forall (centeredInterpolatedPath_zero p n)
    · exact measurableSet_eq_fun (continuous_eval_const 0).measurable measurable_const
  · intro μ _ s t
    exact (ENNReal.measurable_ofReal.comp
      ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 41/20)).measurable.comp
        ((continuous_eval_const s).measurable.dist
          (continuous_eval_const t).measurable))).aemeasurable
  · rintro μ ⟨n,hn,rfl⟩ s t
    have he : Measurable (fun f : Path d => ENNReal.ofReal (dist (f s) (f t)^(41/20 : ℝ))) :=
      ENNReal.measurable_ofReal.comp ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 41/20)).measurable.comp
        ((continuous_eval_const s).measurable.dist
          (continuous_eval_const t).measurable))
    rw [lintegral_map he (measurable_centeredInterpolatedPath p n),
      ← ofReal_integral_eq_lintegral_ofReal (integrable_centeredInterpolated_increment p n s t)
        (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg dist_nonneg _),
      ← ENNReal.ofReal_mul hK]
    exact ENNReal.ofReal_le_ofReal (hinc n hn s t)

end
end LorentzMirror.Moments
