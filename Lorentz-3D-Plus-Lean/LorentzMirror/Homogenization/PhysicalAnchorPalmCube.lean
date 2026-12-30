import LorentzMirror.Homogenization.PhysicalPortAmplitudeBridge

open Filter MeasureTheory Set
open LorentzMirror.Retention LorentzMirror.Moments
open scoped Classical ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

variable {B b d : ℕ} [NeZero B] [NeZero b]

/-- The average of recentered physical anchor errors also controls the
uncentered cube mean used by the rooted harmonic comparison. -/
theorem integral_rootedAnchorMean_error_le_palmCube
    (L M K h : ℝ) (rank : State d → ℕ)
    (k : Space d) (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ)
    (ref : Port d) (c : ℂ) (p : ℝ) (rate : I) (a : State d) :
    let R := ⌊δ/(ε*(B : ℝ))⌋₊
    let W := zeroWalkCellWindow d R
    let ν := escapingSignedPalm (b := b) p rate a rank
    (∫ z, ‖rootedAnchorMean (B := B) L M K h rank
      (midpointFourierPayoff k ε) ref 0 R z-c‖ ∂ν) ≤
      (W.card : ℝ)⁻¹ * ∑ q ∈ W, (∫ z, ‖spatialAnchorValue (B := B) L M K h rank
        (midpointFourierPayoff k ε) ref q z - c * positiveAnchorShiftPhase B k ε q‖ ∂ν) +
      ‖c‖ * (δ * (Real.sqrt d * ‖k‖)) := by
  let R := ⌊δ/(ε*(B : ℝ))⌋₊
  let W := zeroWalkCellWindow d R
  let ν := escapingSignedPalm (b := b) p rate a rank
  let : IsFiniteMeasure ν := inferInstanceAs (IsFiniteMeasure
    (ProbabilityTheory.cond (rootedSignedLaw b d p rate) _))
  let U := spatialAnchorValue (B := B) (b := b) L M K h rank (midpointFourierPayoff k ε) ref
  let A := rootedAnchorMean (B := B) (b := b) L M K h rank (midpointFourierPayoff k ε) ref 0 R
  let F (q : Site d) (z : RootedSignedSample b d) := ‖U q z-c*positiveAnchorShiftPhase B k ε q‖
  let e := ‖c‖ * (δ * (Real.sqrt d * ‖k‖))
  have he : 0 ≤ e := by dsimp only [e]; positivity
  have hw : 0 < (W.card : ℝ) := by
    dsimp only [W]
    rw [zeroWalkCellWindow_card]
    positivity
  have hBound (q : Site d) (z : RootedSignedSample b d) : ‖U q z‖ ≤ 1 :=
    norm_spatialAnchorValue_le L M K h rank _ ref q
      (fun t => (norm_midpointFourierPayoff k ε t).le) z
  have hF (q : Site d) : Integrable (F q) ν := by
    have hm : Measurable (U q) := measurable_spatialAnchorValue L M K h rank _ ref q
    refine Integrable.of_bound (hm.sub measurable_const).norm.aestronglyMeasurable (1+‖c‖)
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (norm_sub_le _ _).trans (by
      rw [norm_mul,norm_positiveAnchorShiftPhase,mul_one]
      exact add_le_add (hBound q z) le_rfl)
  have hi : Integrable (fun z => (W.card : ℝ)⁻¹ * ∑ q ∈ W, F q z) ν :=
    (integrable_finsetSum W (fun q _ => hF q)).const_mul _
  have hpoint (z : RootedSignedSample b d) :
      ‖A z-c‖ ≤ (W.card : ℝ)⁻¹ * ∑ q ∈ W, F q z + e := by
    have hA : A z - c = (W.card : ℝ)⁻¹ • ∑ q ∈ W, (U q z-c) := by
      dsimp only [A,U]
      rw [rootedAnchorMean_eq_physicalAnchorCubeMean]
      unfold physicalAnchorCubeMean anchorVectorAverage
      change (W.card : ℝ)⁻¹ • (∑ q ∈ W, U q z) - c =
        (W.card : ℝ)⁻¹ • ∑ q ∈ W, (U q z-c)
      rw [Finset.sum_sub_distrib,Finset.sum_const,← Nat.cast_smul_eq_nsmul ℝ,smul_sub,smul_smul,
        inv_mul_cancel₀ hw.ne',one_smul]
    rw [hA,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hw)]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hw.le)).trans ?_
    calc
      _ ≤ (W.card : ℝ)⁻¹ * ∑ q ∈ W, (F q z+e) := by
        apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q hq => ?_) (inv_nonneg.mpr hw.le)
        rw [show U q z-c = (U q z-c*positiveAnchorShiftPhase B k ε q) +
            c * (positiveAnchorShiftPhase B k ε q - 1) by ring]
        refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left
          (norm_positiveAnchorShiftPhase_sub_one_le_window k ε δ hε hδ q hq) (norm_nonneg _)
      _ = _ := by
        rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_add,← mul_assoc,
          inv_mul_cancel₀ hw.ne',one_mul]
  have hmass : ν.real univ ≤ 1 := by
    unfold Measure.real ν escapingSignedPalm ProbabilityTheory.cond
    rw [Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul]
    refine (ENNReal.toReal_mono (by norm_num : (1 : ℝ≥0∞) ≠ ⊤) ?_).trans_eq ENNReal.toReal_one
    exact ENNReal.inv_mul_le_one _
  change (∫ z, ‖A z-c‖ ∂ν) ≤ _
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    (hi.add (integrable_const e)) (Eventually.of_forall hpoint)).trans ?_
  change (∫ z, (W.card : ℝ)⁻¹ * ∑ q ∈ W, F q z + e ∂ν) ≤ _
  rw [integral_add hi (integrable_const e),integral_const,smul_eq_mul,integral_const_mul,
    integral_finsetSum _ (fun q _ => hF q)]
  exact add_le_add le_rfl (mul_le_of_le_one_left he hmass)

set_option maxHeartbeats 500000 in
/-- The actual Palm cube comparison and ordinary-law concentration
combine with the physical harmonic source-to-anchor estimate. -/
theorem rootedSourceAmplitude_tendsto_of_ordinaryAnchor_and_rareRoot
    (hd : 3 ≤ d) (hb : 1 < b) (L M K h p : ℝ) (rank : State d → ℕ)
    (hrank : Function.Injective rank)
    (rate : ℕ → I) (ε : ℕ → ℝ) (hε : ∀ m, 0 < ε m)
    (hrate : ∀ m, (rate m : ℝ) = (ε m)^2) (hlim : Tendsto ε atTop (𝓝 0))
    (a t : State d) (hθ : 0 < (environmentLaw d p).real {ω | Nonreturning ω a})
    (ref : Port d) (k : Space d) (c : ℂ)
    (hroot : Tendsto (fun m => ∫ z, ‖spatialAnchorValue (B := B) L M K h rank
      (midpointFourierPayoff k (ε m)) ref 0 z - c‖ ∂rootedSignedLaw b d p (rate m)) atTop (𝓝 0))
    (hrare : ∀ η > (0 : ℝ), ∃ δ ∈ Ioo 0 η, ∀ᶠ m in atTop,
      (∫ z, ‖rootedSourceFourierValue (B := B) L M K h rank k (ε m) t z -
        rootedAnchorMean (B := B) L M K h rank (midpointFourierPayoff k (ε m)) ref 0
          ⌊δ/(ε m*(B : ℝ))⌋₊ z‖ ∂escapingSignedPalm (b := b) p (rate m) a rank) ≤ η) :
    Tendsto (fun m => ∫ z, ‖rootedSourceFourierValue (B := B) L M K h rank k (ε m) t z-c‖
      ∂escapingSignedPalm (b := b) p (rate m) a rank) atTop (𝓝 0) := by
  let C := ‖c‖ * (Real.sqrt d * ‖k‖)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hpos (m : ℕ) : 0 < (rate m : ℝ) := by rw [hrate]; exact sq_pos_of_pos (hε m)
  refine tendsto_order.2 ⟨fun s hs => Eventually.of_forall fun m =>
    hs.trans_le (integral_nonneg fun _ => norm_nonneg _),?_⟩
  intro s hs
  let η := s/(3+C)
  have hη : 0 < η := by positivity
  obtain ⟨δ,hδ,hRare⟩ := hrare η hη
  let R m := ⌊δ/(ε m*(B : ℝ))⌋₊
  let W m := zeroWalkCellWindow d (R m)
  let ν m := escapingSignedPalm (b := b) p (rate m) a rank
  let V m := rootedSourceFourierValue (B := B) (b := b) L M K h rank k (ε m) t
  let U m := rootedAnchorMean (B := B) (b := b) L M K h rank (midpointFourierPayoff k (ε m)) ref 0 (R m)
  have hAvg := escapingSignedPalm_anchorError_average_tendsto (B := B) L M K h p rate hpos hb
    rank hrank a hθ W (physicalAnchorMacroCube_eventually_countRate (B := B) hd δ hδ.1 ε hε hlim rate hrate)
    k ε ref c hroot
  filter_upwards [hAvg.eventually_lt_const hη,hRare] with m hm hrareM
  let : IsFiniteMeasure (ν m) := inferInstanceAs (IsFiniteMeasure
    (ProbabilityTheory.cond (rootedSignedLaw b d p (rate m)) _))
  have hV (z : RootedSignedSample b d) : ‖V m z‖ ≤ 1 :=
    norm_rootedSourceFourierValue_le (B := B) L M K h rank k (ε m) t z
  have hU (z : RootedSignedSample b d) : ‖U m z‖ ≤ 1 :=
    norm_rootedAnchorMean_le (B := B) L M K h rank (midpointFourierPayoff k (ε m))
      (fun x => (norm_midpointFourierPayoff k (ε m) x).le) ref 0 (R m) z
  have hmV : Measurable (V m) := measurable_rootedSourceFourierValue (B := B) (b := b) L M K h rank k (ε m) t
  have hmU : Measurable (U m) :=
    measurable_rootedAnchorMean (B := B) (b := b) L M K h rank (midpointFourierPayoff k (ε m))
      (fun x => (norm_midpointFourierPayoff k (ε m) x).le) ref 0 (R m)
  have hiV : Integrable (fun z => ‖V m z-U m z‖) (ν m) := by
    refine Integrable.of_bound (hmV.sub hmU).norm.aestronglyMeasurable 2
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (norm_sub_le _ _).trans (by linarith [hV z,hU z])
  have hiU : Integrable (fun z => ‖U m z-c‖) (ν m) := by
    refine Integrable.of_bound (hmU.sub measurable_const).norm.aestronglyMeasurable (1+‖c‖)
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (norm_sub_le _ _).trans (add_le_add (hU z) le_rfl)
  have hh : (∫ z, ‖V m z-c‖ ∂ν m) ≤
      (∫ z, ‖V m z-U m z‖ ∂ν m) + (∫ z, ‖U m z-c‖ ∂ν m) := by
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
      (hiV.add hiU) (Eventually.of_forall fun z => ?_)).trans_eq ?_
    · change ‖V m z-c‖ ≤ ‖V m z-U m z‖ + ‖U m z-c‖
      rw [show V m z-c = (V m z-U m z)+(U m z-c) by ring]
      exact norm_add_le _ _
    · exact integral_add hiV hiU
  have hpalm := integral_rootedAnchorMean_error_le_palmCube (B := B) (b := b) L M K h rank
    k (ε m) δ (hε m) hδ.1 ref c p (rate m) a
  have hrad : ‖c‖ * (δ * (Real.sqrt d * ‖k‖)) ≤ η*C := by
    convert mul_le_mul_of_nonneg_right hδ.2.le hC using 1 <;> dsimp only [C] <;> ring
  change (∫ z, ‖V m z-c‖ ∂ν m) < s
  refine hh.trans_lt ((add_le_add hrareM hpalm).trans_lt ?_)
  have hmargin : η*(3+C) = s := div_mul_cancel₀ _ (by positivity)
  linarith [hm,hrad, show η*3 = 3*η by ring]

end LorentzMirror.Homogenization
