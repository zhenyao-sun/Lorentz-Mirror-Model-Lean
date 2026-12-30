import LorentzMirror.Homogenization.PositiveAnchorWindow
import LorentzMirror.Homogenization.AncestorRouteExpense

open Filter MeasureTheory Set
open LorentzMirror.Retention LorentzMirror.Moments
open scoped Classical ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

variable {d B b : ℕ} [NeZero B] [NeZero b]

/-- Uniform square-mean bound for the exact physical gradient divided
by the positive macroscopic scale. -/
theorem eLpNorm_rootedGroundedFourierScaledSlot_le (L M K h : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (hb : 1 < b) (p : ℝ) (rate : I)
    (ε : ℝ) (hε : 0 < ε) (hrate : (rate : ℝ) = ε^2) (k : Space d) (a : PhysicalDart d) :
    eLpNorm (fun z => ‖rootedGroundedWalkGradient (B := B) L M K h rank
      (midpointFourierPayoff k ε) a z / (ε : ℂ)‖) 2 (rootedSignedLaw b d p rate) ≤
        (ENNReal.ofReal ((B : ℝ)^d * (4 * (d : ℝ)) + 1)) ^ (1/2 : ℝ) := by
  let G := rootedGroundedWalkGradient (B := B) (b := b) L M K h rank
    (midpointFourierPayoff k ε) a
  have hG : Measurable (fun z => ‖G z / (ε : ℂ)‖) :=
    ((measurable_rootedGroundedWalkGradient (B := B) L M K h rank _ a).div_const _).norm
  change eLpNorm (fun z => ‖G z / (ε : ℂ)‖) 2 _ ≤ _
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hG.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  have he (z : RootedSignedSample b d) :
      ‖‖G z / (ε : ℂ)‖‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (Complex.normSq (G z / (ε : ℂ))) := by
    rw [ENNReal.rpow_ofNat,Real.enorm_eq_ofReal_abs,abs_of_nonneg (norm_nonneg _),
      ← ENNReal.ofReal_pow (norm_nonneg _),Complex.sq_norm]
  simp_rw [he]
  exact rootedGroundedFourierScaledSlot_lintegral_le (B := B) L M K h rank hr hb
    p rate ε hε hrate k a

/-- On any event admitting actual original comparison words in one
fixed window, the physical midpoint-wave oscillation has the stated
mean bound. The estimate allows the positions and words to depend on
the original fields. -/
theorem lintegral_originalRoute_grounded_window_le_interruption (L M K h : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (hb : 1 < b) (p : ℝ) (rate : I)
    (ε : ℝ) (hε : 0 < ε) (hrate : (rate : ℝ) = ε^2) (k : Space d) (ref : Port d)
    (q : Site d) (R : ℕ) (E : Set (RootedSignedSample b d))
    (x y : RootedSignedSample b d → Site d)
    (P : RootedSignedSample b d → RootedSignedSample b d)
    (hP : MeasurePreserving P (rootedSignedLaw b d p rate) (rootedSignedLaw b d p rate))
    (hE : ∀ᵐ z ∂(rootedSignedLaw b d p rate).restrict E,
      ∃ w, originalRouteEligible (B := B) L M K h ((P z).1.1,(P z).1.2.1) q R (x z) (y z) w) :
    let μ := rootedSignedLaw b d p rate
    let u (z : RootedSignedSample b d) (a : Site d) := chartGroundedWalkMean
      (rootedInfiniteChart (B := B) L M K h rank (P z)) (midpointFourierPayoff k ε) (.inl (a,ref))
    (∫⁻ z in E, ENNReal.ofReal ‖u z (x z) - u z (y z)‖ ∂μ) ≤
      2 * ENNReal.ofReal ε * ((((2*R+1)^d * B^d : ℕ) : ℝ≥0∞)^2 *
        (Fintype.card (Port d) : ℝ≥0∞) * (ENNReal.ofReal ((B : ℝ)^d * (4 * (d : ℝ)) + 1)) ^
          (1/2 : ℝ) * (μ E)^(1/2 : ℝ)) +
      2 * μ (E ∩ P ⁻¹' anchorWindowInterruption B q R) := by
  intro μ u
  let f := midpointFourierPayoff k ε
  let V (a : State d) (z : RootedSignedSample b d) :=
    ‖rootedGroundedWalkGradient (B := B) L M K h rank f (.inl a) z / (ε : ℂ)‖
  let W (z : RootedSignedSample b d) (a : State d) := V a (P z)
  let S := anchorWindowSites B q R
  let H := anchorWindowInterruption (b := b) B q R
  let F (z : RootedSignedSample b d) := (S.card : ℝ≥0∞) *
    ∑ x ∈ S, ∑ j : Port d, ENNReal.ofReal |W z (x,j)|
  have hV (a : State d) : Measurable (V a) :=
    ((measurable_rootedGroundedWalkGradient (B := B) L M K h rank f (.inl a)).div_const _).norm
  have hW (a : State d) : Measurable (fun z => W z a) := (hV a).comp hP.measurable
  have hF : Measurable F := by
    apply Measurable.const_mul
    refine Finset.measurable_sum _ fun x _ => Finset.measurable_sum _ fun j _ => ?_
    simpa only [Real.norm_eq_abs] using ((hW (x,j)).norm.ennreal_ofReal)
  have hH : MeasurableSet H := measurableSet_anchorWindowInterruption q R
  have hf (a : State d) : ‖f a‖ ≤ 1 := (norm_midpointFourierPayoff k ε a).le
  have hp : 0 < (rate : ℝ) := by rw [hrate]; positivity
  have hcompare := ae_originalRoute_grounded_window_le (B := B) L M K h rank hr hb p rate hp f hf ref
  calc
    _ ≤ ∫⁻ z in E, (2 * ENNReal.ofReal ε * F z + H.indicator (fun _ => (2 : ℝ≥0∞)) (P z)) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_of_ae (hP.quasiMeasurePreserving.ae hcompare),hE] with z hz hroute
      obtain ⟨w,hw⟩ := hroute
      have heq (a : State d) :
          ‖rootedGroundedWalkGradient (B := B) L M K h rank f (.inl a) (P z)‖ = ε * |W z a| := by
        dsimp only [W,V]
        rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hε.le,abs_of_nonneg (div_nonneg (norm_nonneg _) hε.le)]
        field_simp
      have hg :
          (2 : ℝ) * S.card * (∑ x ∈ S, ∑ j : Port d,
            ‖rootedGroundedWalkGradient (B := B) L M K h rank f (.inl (x,j)) (P z)‖) =
          2 * ε * ((S.card : ℝ) * ∑ x ∈ S, ∑ j : Port d, |W z (x,j)|) := by
        simp_rw [heq,← Finset.mul_sum]
        ring
      have hh := hz q (x z) (y z) R w hw
      change ‖u z (x z) - u z (y z)‖ ≤ _ + H.indicator (fun _ => (2 : ℝ)) (P z) at hh
      rw [hg] at hh
      have hI : ENNReal.ofReal (H.indicator (fun _ => (2 : ℝ)) (P z)) =
          H.indicator (fun _ => (2 : ℝ≥0∞)) (P z) := by
        by_cases ht : P z ∈ H <;> simp [ht]
      have ha := ENNReal.ofReal_le_ofReal hh
      rw [ENNReal.ofReal_add (by positivity)
        (show 0 ≤ H.indicator (fun _ => (2 : ℝ)) (P z) from indicator_nonneg (fun _ _ => by norm_num) (P z)),
        hI,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.ofReal_mul (by positivity)] at ha
      simpa only [F,ENNReal.ofReal_natCast,ENNReal.ofReal_ofNat,
        ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _),
        ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)] using ha
    _ = 2 * ENNReal.ofReal ε * (∫⁻ z in E, F z ∂μ) +
        (∫⁻ z in E, H.indicator (fun _ => (2 : ℝ≥0∞)) (P z) ∂μ) := by
      rw [lintegral_add_left (hF.const_mul _),lintegral_const_mul _ hF]
    _ ≤ _ := by
      have hwindow := lintegral_anchorWindow_restrict_le (B := B) μ E q R W
        (fun a => (hW a).aestronglyMeasurable) _
        (fun a => by
          change eLpNorm (V a ∘ P) 2 μ ≤ _
          rw [eLpNorm_comp_measurePreserving (hV a).aestronglyMeasurable hP]
          exact eLpNorm_rootedGroundedFourierScaledSlot_le (B := B) L M K h rank hr hb
            p rate ε hε hrate k (.inl a))
      have hT : MeasurableSet (P ⁻¹' H) := hP.measurable hH
      have hrest : (∫⁻ z in E, H.indicator (fun _ => (2 : ℝ≥0∞)) (P z) ∂μ) =
          2 * μ (E ∩ P ⁻¹' H) := by
        change (∫⁻ z in E, (P ⁻¹' H).indicator (fun _ => (2 : ℝ≥0∞)) z ∂μ) = _
        rw [lintegral_indicator hT,lintegral_const,Measure.restrict_apply_univ,
          Measure.restrict_apply hT,inter_comm]
      rw [hrest]
      exact add_le_add (mul_le_mul_right hwindow _) le_rfl

/-- On any event admitting actual original comparison words in one
fixed window, the physical midpoint-wave oscillation has the stated
mean bound. The estimate allows the positions and words to depend on
the original fields. -/
theorem lintegral_originalRoute_grounded_window_le_map (L M K h : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (hb : 1 < b) (p : ℝ) (rate : I)
    (ε : ℝ) (hε : 0 < ε) (hrate : (rate : ℝ) = ε^2) (k : Space d) (ref : Port d)
    (q : Site d) (R : ℕ) (E : Set (RootedSignedSample b d))
    (x y : RootedSignedSample b d → Site d)
    (P : RootedSignedSample b d → RootedSignedSample b d)
    (hP : MeasurePreserving P (rootedSignedLaw b d p rate) (rootedSignedLaw b d p rate))
    (hE : ∀ᵐ z ∂(rootedSignedLaw b d p rate).restrict E,
      ∃ w, originalRouteEligible (B := B) L M K h ((P z).1.1,(P z).1.2.1) q R (x z) (y z) w) :
    let μ := rootedSignedLaw b d p rate
    let u (z : RootedSignedSample b d) (a : Site d) := chartGroundedWalkMean
      (rootedInfiniteChart (B := B) L M K h rank (P z)) (midpointFourierPayoff k ε) (.inl (a,ref))
    (∫⁻ z in E, ENNReal.ofReal ‖u z (x z) - u z (y z)‖ ∂μ) ≤
      2 * ENNReal.ofReal ε * ((((2*R+1)^d * B^d : ℕ) : ℝ≥0∞)^2 *
        (Fintype.card (Port d) : ℝ≥0∞) * (ENNReal.ofReal ((B : ℝ)^d * (4 * (d : ℝ)) + 1)) ^
          (1/2 : ℝ) * (μ E)^(1/2 : ℝ)) +
      2 * ((anchorWindowSites B q R).card : ℝ≥0∞) * d * ENNReal.ofReal (ε^2) := by
  intro μ u
  have hbound := lintegral_originalRoute_grounded_window_le_interruption (B := B)
    L M K h rank hr hb p rate ε hε hrate k ref q R E x y P hP hE
  refine hbound.trans (add_le_add_right ?_ _)
  have hH := measurableSet_anchorWindowInterruption (b := b) (B := B) q R
  refine (mul_le_mul_right (measure_mono Set.inter_subset_right) 2).trans ?_
  rw [hP.measure_preimage hH.nullMeasurableSet]
  have hcuts := rootedSignedLaw_anchorWindowInterruption_le (B := B) (b := b) q R p rate
  rw [hrate] at hcuts
  exact (mul_le_mul_right hcuts 2).trans_eq (by ac_rfl)

/-- On any event admitting actual original comparison words in one
fixed window, the physical midpoint-wave oscillation has the stated
mean bound. The estimate allows the positions and words to depend on
the original fields. -/
theorem lintegral_originalRoute_grounded_window_le (L M K h : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (hb : 1 < b) (p : ℝ) (rate : I)
    (ε : ℝ) (hε : 0 < ε) (hrate : (rate : ℝ) = ε^2) (k : Space d) (ref : Port d)
    (q : Site d) (R : ℕ) (E : Set (RootedSignedSample b d))
    (x y : RootedSignedSample b d → Site d)
    (hE : ∀ᵐ z ∂(rootedSignedLaw b d p rate).restrict E,
      ∃ w, originalRouteEligible (B := B) L M K h (z.1.1,z.1.2.1) q R (x z) (y z) w) :
    let μ := rootedSignedLaw b d p rate
    let u (z : RootedSignedSample b d) (a : Site d) := chartGroundedWalkMean
      (rootedInfiniteChart (B := B) L M K h rank z) (midpointFourierPayoff k ε) (.inl (a,ref))
    (∫⁻ z in E, ENNReal.ofReal ‖u z (x z) - u z (y z)‖ ∂μ) ≤
      2 * ENNReal.ofReal ε * ((((2*R+1)^d * B^d : ℕ) : ℝ≥0∞)^2 *
        (Fintype.card (Port d) : ℝ≥0∞) * (ENNReal.ofReal ((B : ℝ)^d * (4 * (d : ℝ)) + 1)) ^
          (1/2 : ℝ) * (μ E)^(1/2 : ℝ)) +
      2 * ((anchorWindowSites B q R).card : ℝ≥0∞) * d * ENNReal.ofReal (ε^2)
    := lintegral_originalRoute_grounded_window_le_map (B := B) L M K h rank hr hb
      p rate ε hε hrate k ref q R E x y id (MeasurePreserving.id _) hE

end LorentzMirror.Homogenization
