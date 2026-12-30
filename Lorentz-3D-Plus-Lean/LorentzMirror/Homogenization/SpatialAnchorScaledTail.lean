import LorentzMirror.Homogenization.PositiveAnchorWindowMean

open Filter MeasureTheory Set
open scoped Classical ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b B d : ℕ} [NeZero b] [NeZero B]

private theorem ennreal_min_le_geometricMean (x y : ℝ≥0∞) :
    min x y ≤ (x * y) ^ (1/2 : ℝ) := by
  have h : min x y * min x y ≤ x * y := mul_le_mul' (min_le_left _ _) (min_le_right _ _)
  have hp := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 1/2)
  rw [← pow_two, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul] at hp
  rwa [show ((2 : ℕ) : ℝ) * (1/2) = 1 by norm_num,ENNReal.rpow_one] at hp

/-- A height class pays a square-root probability factor even for
interrupted comparisons. The positive-rate cut-window bound and the
trivial bounded-potential estimate are both taken under the original
law. The interpolation removes the factor of (1/ε) from the cost
of interruptions. -/
theorem lintegral_originalRoute_scaled_window_le
    (L M K h : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (hb : 1 < b) (p : ℝ) (rate : I)
    (ε : ℝ) (hε : 0 < ε) (hrate : (rate : ℝ) = ε^2) (k : Space d) (ref : Port d)
    (q : Site d) (R : ℕ) (E : Set (RootedSignedSample b d))
    (x y : RootedSignedSample b d → Site d)
    (hE : ∀ᵐ z ∂(rootedSignedLaw b d p rate).restrict E,
      ∃ w, originalRouteEligible (B := B) L M K h (z.1.1,z.1.2.1) q R (x z) (y z) w) :
    let μ := rootedSignedLaw b d p rate
    let u (z : RootedSignedSample b d) (a : Site d) := chartGroundedWalkMean
      (rootedInfiniteChart (B := B) L M K h rank z) (midpointFourierPayoff k ε) (.inl (a,ref))
    let A := (((2*R+1)^d * B^d : ℕ) : ℝ≥0∞)^2 * (Fintype.card (Port d) : ℝ≥0∞) *
      (ENNReal.ofReal ((B : ℝ)^d * (4 * (d : ℝ)) + 1)) ^ (1/2 : ℝ)
    let H := ((anchorWindowSites B q R).card : ℝ≥0∞) * d
    (∫⁻ z in E, ENNReal.ofReal (‖u z (x z) - u z (y z)‖ / ε) ∂μ) ≤
      2 * (A + H ^ (1/2 : ℝ)) * (μ E)^(1/2 : ℝ) := by
  intro μ u A H
  let a := ENNReal.ofReal ε
  let P := μ E
  let F (z : RootedSignedSample b d) := ENNReal.ofReal ‖u z (x z) - u z (y z)‖
  let T := ∫⁻ z in E, F z ∂μ
  have ha : a ≠ 0 := (ENNReal.ofReal_pos.mpr hε).ne'
  have hat : a ≠ ∞ := ENNReal.ofReal_ne_top
  have h₁ : T ≤ 2 * a * (A * P ^ (1/2 : ℝ)) + 2 * H * a^2 := by
    have hh := lintegral_originalRoute_grounded_window_le (B := B) L M K h rank hr hb p rate ε hε hrate
      k ref q R E x y hE
    simpa only [T,F,A,H,P,a,u,μ,ENNReal.ofReal_pow hε.le,mul_assoc] using hh
  have hu (z : RootedSignedSample b d) (t : Site d) : ‖u z t‖ ≤ 1 :=
    norm_chartWalkMean_le _ _ _ zero_le_one (fun v => (norm_midpointFourierPayoff k ε v).le)
  have h₂ : T ≤ 2 * P := by
    have he (z : RootedSignedSample b d) : F z ≤ 2 := by
      have hh : ‖u z (x z) - u z (y z)‖ ≤ (2 : ℝ) :=
        (norm_sub_le _ _).trans ((add_le_add (hu z (x z)) (hu z (y z))).trans_eq (by norm_num))
      simpa only [F,ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hh
    refine (lintegral_mono (μ := μ.restrict E) he).trans_eq ?_
    rw [lintegral_const,Measure.restrict_apply_univ]
  have hmin : T ≤ 2 * a * (A * P ^ (1/2 : ℝ)) + 2 * min P (H * a^2) := by
    rcases le_total P (H*a^2) with hh | hh
    · rw [min_eq_left hh]
      exact h₂.trans (le_add_of_nonneg_left (show (0 : ℝ≥0∞) ≤ _ from bot_le))
    · rw [min_eq_right hh]
      simpa only [mul_assoc] using h₁
  have hroot : (P * (H * a^2)) ^ (1/2 : ℝ) =
      (P ^ (1/2 : ℝ)) * (H ^ (1/2 : ℝ)) * a := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1/2),
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1/2),
      ← mul_assoc, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    rw [show ((2 : ℕ) : ℝ) * (1/2) = 1 by norm_num,ENNReal.rpow_one]
  have hT : T ≤ a * (2 * (A + H ^ (1/2 : ℝ)) * P^(1/2 : ℝ)) := by
    refine hmin.trans ((add_le_add le_rfl (mul_le_mul' le_rfl (ennreal_min_le_geometricMean P (H*a^2)))).trans_eq ?_)
    rw [hroot]
    simp only [mul_add,add_mul]
    ac_rfl
  have he (z : RootedSignedSample b d) : ENNReal.ofReal (‖u z (x z) - u z (y z)‖ / ε) =
      a⁻¹ * F z := by rw [ENNReal.ofReal_div_of_pos hε,div_eq_mul_inv,mul_comm]
  simp_rw [he]
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr ha)]
  exact (mul_le_mul' (show a⁻¹ ≤ a⁻¹ from le_rfl) hT).trans_eq (by rw [← mul_assoc,ENNReal.inv_mul_cancel ha hat,one_mul])


/-- At a deterministic comparison radius the interrupted contribution
itself costs at most a constant times (ε) in the normalized line
integral. The bound uses the original cut marginals and does not
condition the cut law on the selected route. -/
theorem lintegral_scaled_anchorWindowInterruption_le
    (L M K h : ℝ) (rank : State d → ℕ) (p : ℝ) (rate : I)
    (ε : ℝ) (hε : 0 < ε) (hrate : (rate : ℝ) = ε^2) (k : Space d)
    (ref : Port d) (q : Site d) (R : ℕ) (E : Set (RootedSignedSample b d))
    (x y : RootedSignedSample b d → Site d) :
    let μ := rootedSignedLaw b d p rate
    let u (z : RootedSignedSample b d) (a : Site d) := chartGroundedWalkMean
      (rootedInfiniteChart (B := B) L M K h rank z) (midpointFourierPayoff k ε) (.inl (a,ref))
    (∫⁻ z in E ∩ anchorWindowInterruption B q R, ENNReal.ofReal (‖u z (x z) - u z (y z)‖ / ε) ∂μ) ≤
      2 * ((anchorWindowSites B q R).card : ℝ≥0∞) * d * ENNReal.ofReal ε := by
  intro μ u
  let a := ENNReal.ofReal ε
  have ha : a ≠ 0 := (ENNReal.ofReal_pos.mpr hε).ne'
  have hat : a ≠ ⊤ := ENNReal.ofReal_ne_top
  have hu (z : RootedSignedSample b d) (t : Site d) : ‖u z t‖ ≤ 1 :=
    norm_chartWalkMean_le _ _ _ zero_le_one (fun v => (norm_midpointFourierPayoff k ε v).le)
  calc
    _ ≤ ∫⁻ _ in E ∩ anchorWindowInterruption B q R, 2 / a ∂μ := by
      apply lintegral_mono
      intro z
      change ENNReal.ofReal (‖u z (x z) - u z (y z)‖ / ε) ≤ _
      rw [ENNReal.ofReal_div_of_pos hε]
      exact ENNReal.div_le_div_right (by
        simpa using ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans
          ((add_le_add (hu z (x z)) (hu z (y z))).trans_eq (by norm_num : (1 : ℝ)+1 = 2)))) _
    _ = (2 / a) * μ (E ∩ anchorWindowInterruption B q R) := by rw [lintegral_const,Measure.restrict_apply_univ]
    _ ≤ (2 / a) * (((anchorWindowSites B q R).card : ℝ≥0∞) * d * a^2) := by
      have hm := rootedSignedLaw_anchorWindowInterruption_le (B := B) (b := b) q R p rate
      rw [hrate,ENNReal.ofReal_pow hε.le] at hm
      exact mul_le_mul' le_rfl ((measure_mono inter_subset_right).trans hm)
    _ = _ := by
      rw [div_eq_mul_inv,pow_two]
      calc
        _ = (2 * ((anchorWindowSites B q R).card : ℝ≥0∞) * d) * ((a⁻¹ * a) * a) := by ac_rfl
        _ = _ := by rw [ENNReal.inv_mul_cancel ha hat,one_mul]

end LorentzMirror.Homogenization
