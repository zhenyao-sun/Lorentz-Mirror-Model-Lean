import LorentzMirror.Homogenization.SpatialCappedSlopeError
import LorentzMirror.Homogenization.SpatialAnchorValue

open Filter MeasureTheory Set
open scoped Classical ENNReal Topology unitInterval BigOperators

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b B : ℕ} [NeZero b] [NeZero B]

/-- The normalized cap error transfers to the original mixed anchor
expectation with any bounded whole-sample multiplier and bounded
spatial test. The bound is uniform over the spatial cells. -/
theorem spatialAnchorExpectation_capped_error_le {n : ℕ} (hb : 3 ≤ b)
    (L K M : ℕ) (h p : ℝ) (hcap : 2*(K : ℝ) < B) (hsize : (K : ℝ)+1 < B) (hpos : 0 < h)
    (rank : State (n+3) → ℕ) (hr : Function.Injective rank)
    (rate : I) (ε : ℝ) (hε : 0 < ε) (hrate : (rate : ℝ) = ε^2)
    (k : Space (n+3)) (ref : Port (n+3)) (i : Fin (n+3)) (J : ℕ)
    (r : ℝ≥0∞) (hrsmall : r ≤ 1/2)
    (w : ∀ (anchor : Site (n+3)) (top : ℕ), FullBoxWitnessBound anchor B b top p L K M h r)
    (Z : RootedSignedSample b (n+3) → ℂ) (hZ : Measurable Z) (hZb : ∀ z, ‖Z z‖ ≤ 1) :
    let μ := rootedSignedLaw b (n+3) p rate
    let T := ((anchorWindowSites B (0 : Site (n+3)) (2*b^J)).card : ℝ≥0∞)
    let f := midpointFourierPayoff k ε
    let mesh := ε * (B : ℝ)
    let U := spatialAnchorExpectation (B := B) L M K h rank μ f ref mesh Z
    let A (x : Space (n+3)) := ∫ z, Z z * exposedCappedAnchorIntegral (B := B) L M K h rank f ε
      (fun j => ⌊x j / mesh⌋) i J z ∂μ
    ∀ x, ENNReal.ofReal ‖(U (x + mesh • realSite (Port.displacement (i,true))) - U x) / (ε : ℂ) - A x‖ ≤
      (∑' j, neighborAnchorHeightBudget (B := B) (b := b) (0 : Site (n+3)) r (J+j)) +
        (2*T*(n+3 : ℕ) + 4*T^2*(n+3 : ℕ)) * ENNReal.ofReal ε := by
  intro μ T f mesh U A x
  have hmesh : 0 < mesh := mul_pos hε (by exact_mod_cast NeZero.pos B)
  have hb' : 1 < b := by omega
  have hrate' : 0 < (rate : ℝ) := by rw [hrate]; exact pow_pos hε _
  let q : Site (n+3) := fun j => ⌊x j / mesh⌋
  let q' := q + Port.displacement (i,true)
  let V := spatialAnchorValue (B := B) (b := b) L M K h rank f ref
  let Δ (z : RootedSignedSample b (n+3)) := (V q' z - V q z) / (ε : ℂ)
  let E := exposedCappedAnchorIntegral (B := B) (b := b) L M K h rank f ε q i J
  let _ : IsProbabilityMeasure μ := by unfold μ rootedSignedLaw gridDigitLaw commonSignLaw; infer_instance
  have hV (t : Site (n+3)) : Integrable (fun z => Z z * V t z) μ :=
    Integrable.of_bound (hZ.mul (measurable_spatialAnchorValue (B := B) L M K h rank f ref t)).aestronglyMeasurable 1
      (Eventually.of_forall fun z => by
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hZb z)).trans
          (norm_spatialAnchorValue_le (B := B) L M K h rank f ref t (fun s => (norm_midpointFourierPayoff k ε s).le) z))
  have hE : Integrable (fun z => Z z * E z) μ := by
    have hI := integrable_exposedCappedAnchorIntegral (B := B) (b := b) L M K h rank hr hb' p rate hrate' ε hε k q i J
    simpa only [mul_comm] using hI.mul_bdd hZ.aestronglyMeasurable (c := 1) (Eventually.of_forall hZb)
  have hΔ : Integrable (fun z => Z z * Δ z) μ := by
    apply ((hV q').sub (hV q)).div_const (ε : ℂ) |>.congr
    exact Eventually.of_forall fun z => by simp only [Δ,div_eq_mul_inv,Pi.sub_apply]; ring
  have he : (U (x + mesh • realSite (Port.displacement (i,true))) - U x) / (ε : ℂ) - A x =
      ∫ z, Z z * (Δ z - E z) ∂μ := by
    dsimp only [U,spatialAnchorExpectation,A]
    rw [spatialFloorCell_add_offset x (Port.displacement (i,true)) mesh hmesh]
    change ((∫ z, Z z * V q' z ∂μ) - ∫ z, Z z * V q z ∂μ) / (ε : ℂ) - (∫ z, Z z * E z ∂μ) = _
    rw [← integral_sub (hV q') (hV q),← integral_div]
    have hd : (∫ z, (Z z * V q' z - Z z * V q z) / (ε : ℂ) ∂μ) = ∫ z, Z z * Δ z ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by simp only [Δ,div_eq_mul_inv,Pi.sub_apply]; ring
    rw [hd,← integral_sub hΔ hE]
    simp only [mul_sub]
  have hD : Integrable (fun z => Z z * (Δ z - E z)) μ := (hΔ.sub hE).congr
    (Eventually.of_forall fun z => by change _ = Z z * (Δ z - E z); rw [mul_sub]; rfl)
  have hx := ae_actualNeighborAnchorHeightSlice_exists hb L K M h p hcap hsize hpos rate r hrsmall w
  have hvalue : ∀ᵐ z ∂μ, Δ z =
      (chartGroundedWalkMean (rootedInfiniteChart (B := B) L M K h rank z) f
          (.inl (neighborAnchorSite (B := B) L M K h q' z,ref)) -
        chartGroundedWalkMean (rootedInfiniteChart (B := B) L M K h rank z) f
          (.inl (neighborAnchorSite (B := B) L M K h q z,ref))) / (ε : ℂ) := by
    filter_upwards [hx] with z hz
    obtain ⟨j,m₁,m₂,a,a',ha,ha',_⟩ := hz q i
    have hVt (t : Site (n+3)) (m : ℕ) (y : Site (n+3))
        (hy : originalAnchorHeightRead (B := B) L M K h t (forgetRootedCuts z) = some (m,y)) :
        V t z = chartGroundedWalkMean (rootedInfiniteChart (B := B) L M K h rank z) f
          (.inl (neighborAnchorSite (B := B) L M K h t z,ref)) := by
      have ha : zeroCutAnchor (B := B) L M K h (fun y => (z.1.2.1 y).1)
          (fun y => (z.1.2.1 y).2) (fun j n => z.1.1 (j,n)) t = some (m,y) := hy
      rw [show V t z = _ from spatialAnchorValue_eq_of_zeroCutAnchor (B := B) L M K h rank f ref t y m z ha]
      simp only [neighborAnchorSite,hy,Option.map_some,Option.getD_some,chartGroundedWalkMean,chartWalkMean]
      rw [reportedWalkChart_eq_rootedInfiniteChart L M K h rank z ref]
    change (V q' z - V q z) / (ε : ℂ) = _
    rw [hVt q' m₂ a' ha',hVt q m₁ a ha]
  rw [he]
  refine (ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)).trans ?_
  rw [ofReal_integral_norm_eq_lintegral_enorm hD]
  simp only [← ofReal_norm]
  refine (lintegral_mono_ae ?_).trans (exposedCappedAnchorIntegral_uniform_error_le
    (B := B) hb L K M h p hcap hsize hpos rank hr rate ε hε hrate k ref q i J r hrsmall w)
  filter_upwards [hvalue] with z hz
  apply ENNReal.ofReal_le_ofReal
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hZb z)).trans_eq (congrArg (fun v => ‖v - E z‖) hz)

end LorentzMirror.Homogenization
