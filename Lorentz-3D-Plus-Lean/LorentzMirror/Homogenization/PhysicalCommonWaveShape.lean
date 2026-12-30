import LorentzMirror.Homogenization.PhysicalAnchorTestConcentration
import LorentzMirror.Homogenization.PositiveAnchorPhaseStationarity
import LorentzMirror.Homogenization.CommonAmplitudeResolvent

open Filter MeasureTheory Set
open LorentzMirror.Retention LorentzMirror.Moments
open scoped Classical ENNReal Topology unitInterval InnerProductSpace SchwartzMap Laplacian

namespace LorentzMirror.Homogenization

variable {d b B : ℕ} [NeZero b] [NeZero B]

/-- Under the original signed law, the unmultiplied mean at any cell is
the mean at the origin times the exact physical translation phase. -/
theorem integral_spatialAnchorValue_eq_phase_mul_root (L M K h p : ℝ) (rate : I)
    (hpos : 0 < (rate : ℝ)) (hb : 1 < b) (rank : State d → ℕ)
    (hrank : Function.Injective rank) (ref : Port d) (q : Site d) (k : Space d) (ε : ℝ) :
    (∫ z, spatialAnchorValue (B := B) L M K h rank (midpointFourierPayoff k ε) ref q z
      ∂rootedSignedLaw b d p rate) =
    positiveAnchorShiftPhase B k ε q *
      (∫ z, spatialAnchorValue (B := B) L M K h rank (midpointFourierPayoff k ε) ref 0 z
        ∂rootedSignedLaw b d p rate) := by
  let μ := rootedSignedLaw b d p rate
  let ν := positiveObservedLaw b d p rate rank
  let f := midpointFourierPayoff k ε
  let O := observePositiveSigns (b := b) rank
  let T := shiftPositiveObserved (B := B) (b := b) q
  let U := positiveObservedAnchorValue (B := B) (b := b) L M K h f ref
  let V := spatialAnchorValue (B := B) (b := b) L M K h rank f ref
  let c := positiveAnchorShiftPhase B k ε q
  have hO : MeasurePreserving O μ ν := ⟨measurable_observePositiveSigns rank,rfl⟩
  have hT : MeasurePreserving T ν ν := shiftPositiveObserved_preserves p rate hpos hb q rank hrank
  have hU (q : Site d) : Measurable (U q) := measurable_positiveObservedAnchorValue L M K h f ref q
  have ho (q : Site d) : (∫ z, U q z ∂ν) = ∫ z, V q z ∂μ := by
    rw [← hO.map_eq,integral_map hO.measurable.aemeasurable (hU q).aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [ae_positiveObservedAnchorValue_eq_spatialAnchorValue
      (B := B) (b := b) L M K h f ref p rate hpos hb rank] with z hz
    exact hz q
  change (∫ z, V q z ∂μ) = c * ∫ z, V 0 z ∂μ
  rw [← ho,← ho,← integral_const_mul]
  calc
    _ = ∫ z, c * U 0 (T z) ∂ν := by
      apply integral_congr_ae
      filter_upwards [ae_positiveObservedAnchorValue_phase_shift (B := B) (b := b)
        L M K h p rate hpos hb rank hrank q k ε ref] with z hz
      simpa only [add_zero] using hz 0
    _ = _ := by
      exact (integral_map hT.measurable.aemeasurable
        ((hU 0).const_mul c).aestronglyMeasurable).symm.trans
        (congrArg (fun μ => ∫ z, c * U 0 z ∂μ) hT.map_eq)

/-- The physical phase on the cell containing x differs from its
continuum phase by at most the cell diameter times the angular mode. -/
theorem norm_physicalCellPhase_sub_planeWave_le (k x : Space d) (ε : ℝ) (hε : 0 < ε) :
    ‖positiveAnchorShiftPhase B k ε (fun i => ⌊x i/(ε*(B:ℝ))⌋) - amplitudePlaneWave k x‖ ≤
      ‖k‖ * (Real.sqrt d * (ε*(B:ℝ))) := by
  let mesh := ε*(B:ℝ)
  let q : Site d := fun i => ⌊x i/mesh⌋
  let y := ε • realSite (cellOffset B q)
  have hB : (0:ℝ) < B := by exact_mod_cast NeZero.pos B
  have hs : 0 < mesh := mul_pos hε hB
  have hy (i : Fin d) : y i = mesh * (q i : ℝ) := by
    change ε * ((((B : ℤ) * q i : ℤ) : ℝ)) = _
    rw [Int.cast_mul,Int.cast_natCast]
    exact (mul_assoc ε (B:ℝ) (q i:ℝ)).symm
  have hcoord (i : Fin d) : ‖(y-x) i‖ ≤ mesh := by
    change |y i-x i| ≤ mesh
    rw [hy,abs_le]
    have h₁ := (le_div_iff₀ hs).mp (Int.floor_le (x i/mesh))
    have h₂ := (div_lt_iff₀ hs).mp (Int.lt_floor_add_one (x i/mesh))
    change (q i:ℝ)*mesh ≤ x i at h₁
    change x i < ((q i:ℝ)+1)*mesh at h₂
    rw [add_mul,one_mul] at h₂
    exact ⟨by linarith [mul_comm mesh (q i:ℝ)],by linarith [mul_comm mesh (q i:ℝ)]⟩
  have hdist : ‖y-x‖ ≤ Real.sqrt d*mesh := by
    have hsq : Real.sqrt ((d:ℝ)*mesh^2) = Real.sqrt d*mesh := by
      rw [Real.sqrt_mul (by positivity : 0 ≤ (d:ℝ)),Real.sqrt_sq hs.le]
    rw [PiLp.norm_eq_of_L2,← hsq]
    apply Real.sqrt_le_sqrt
    exact (Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hcoord i) 2)).trans_eq
      (by simp [nsmul_eq_mul])
  have hyPhase : positiveAnchorShiftPhase B k ε q = amplitudePlaneWave k y := by
    simp only [positiveAnchorShiftPhase,amplitudePlaneWave,y,real_inner_smul_right]
  have hsub : amplitudePlaneWave k y - amplitudePlaneWave k x =
      amplitudePlaneWave k x * (amplitudePlaneWave k (y-x)-1) := by
    rw [mul_sub,mul_one]
    unfold amplitudePlaneWave
    rw [← Complex.exp_add]
    congr 2
    rw [inner_sub_right]
    push_cast
    ring
  rw [hyPhase,hsub,norm_mul,norm_amplitudePlaneWave,one_mul]
  have hphase : ‖amplitudePlaneWave k (y-x)-1‖ ≤ ‖k‖*‖y-x‖ := by
    unfold amplitudePlaneWave
    rw [mul_comm (↑⟪k,y-x⟫_ℝ : ℂ) _]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans (norm_inner_le_norm _ _)
  exact hphase.trans (mul_le_mul_of_nonneg_left hdist (norm_nonneg _))

/-- This is the unmultiplied continuum field of (29), with the same
anchor expectation used by the multiplier problem. -/
theorem spatialAnchorExpectation_one_sub_wave_le (L M K h p : ℝ) (rate : I)
    (hpos : 0 < (rate : ℝ)) (hb : 1 < b) (rank : State d → ℕ)
    (hrank : Function.Injective rank) (ref : Port d) (k x : Space d) (ε : ℝ) (hε : 0 < ε) :
    ‖spatialAnchorExpectation (B := B) L M K h rank (rootedSignedLaw b d p rate)
      (midpointFourierPayoff k ε) ref (ε*B) (fun _ => 1) x -
      amplitudePlaneWave k x * (∫ z, spatialAnchorValue (B := B) L M K h rank
        (midpointFourierPayoff k ε) ref 0 z ∂rootedSignedLaw b d p rate)‖ ≤
      ‖k‖ * (Real.sqrt d * (ε*(B:ℝ))) := by
  let μ := rootedSignedLaw b d p rate
  let : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  let : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let : IsProbabilityMeasure μ := by unfold μ rootedSignedLaw markedCutSampleLaw; infer_instance
  let f := midpointFourierPayoff k ε
  let A := ∫ z, spatialAnchorValue (B := B) L M K h rank f ref 0 z ∂μ
  have hA : ‖A‖ ≤ 1 := by
    refine (norm_integral_le_of_norm_le_const (C := 1) (Eventually.of_forall fun z => ?_)).trans_eq ?_
    · exact norm_spatialAnchorValue_le (B := B) L M K h rank f ref 0
        (fun t => (norm_midpointFourierPayoff k ε t).le) z
    · simp only [probReal_univ,mul_one]
  unfold spatialAnchorExpectation
  simp only [one_mul]
  rw [integral_spatialAnchorValue_eq_phase_mul_root (B := B) L M K h p rate hpos hb rank hrank,
    ← sub_mul,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hA).trans
    (norm_physicalCellPhase_sub_planeWave_le (B := B) k x ε hε)

/-- Each cluster point of the ordinary root mean supplies exactly
one unmultiplied continuum wave, jointly for every square-integrable
test on a finite spatial measure. -/
theorem spatialAnchorExpectation_one_pairing_tendsto (L M K h p : ℝ)
    (hb : 1 < b) (rank : State d → ℕ) (hrank : Function.Injective rank)
    (ref : Port d) (k : Space d) (rate : ℕ → I) (hrate : ∀ m, 0 < (rate m:ℝ))
    (ε : ℕ → ℝ) (hε : ∀ m, 0 < ε m) (hlim : Tendsto ε atTop (𝓝 0)) (c : ℂ)
    (hc : Tendsto (fun m => ∫ z, spatialAnchorValue (B := B) L M K h rank
      (midpointFourierPayoff k (ε m)) ref 0 z ∂rootedSignedLaw b d p (rate m)) atTop (𝓝 c))
    (ν : Measure (Space d)) (g : Space d → ℂ) (hg : Integrable g ν) :
    Tendsto (fun m => ∫ x, g x * spatialAnchorExpectation (B := B) L M K h rank
      (rootedSignedLaw b d p (rate m)) (midpointFourierPayoff k (ε m)) ref (ε m*B) (fun _ => 1) x ∂ν)
      atTop (𝓝 (c * ∫ x, g x * amplitudePlaneWave k x ∂ν)) := by
  let μ m := rootedSignedLaw b d p (rate m)
  let U (m : ℕ) := spatialAnchorExpectation (B := B) L M K h rank (μ m)
      (midpointFourierPayoff k (ε m)) ref (ε m*B) (fun _ => 1)
  let A (m : ℕ) := ∫ z, spatialAnchorValue (B := B) L M K h rank
      (midpointFourierPayoff k (ε m)) ref 0 z ∂μ m
  let C (m : ℕ) := ‖k‖ * (Real.sqrt d * (ε m*(B:ℝ)))
  have hC (m : ℕ) : 0 ≤ C m :=
    mul_nonneg (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (hε m).le (Nat.cast_nonneg B)))
  have hC₀ : Tendsto C atTop (𝓝 0) := by
    simpa only [C,zero_mul,mul_zero] using ((hlim.mul_const (B:ℝ)).const_mul (Real.sqrt d)).const_mul ‖k‖
  have hw : Integrable (fun x => g x * amplitudePlaneWave k x) ν :=
    hg.norm.mono' (hg.aestronglyMeasurable.mul (continuous_amplitudePlaneWave k).measurable.aestronglyMeasurable)
      (Eventually.of_forall fun x => by simp [norm_mul,norm_amplitudePlaneWave])
  have hsmall (m : ℕ) (x : Space d) : ‖U m x-amplitudePlaneWave k x*A m‖ ≤ C m :=
    spatialAnchorExpectation_one_sub_wave_le (B := B) L M K h p (rate m) (hrate m) hb rank hrank ref k x (ε m) (hε m)
  let E m := ∫ x, g x*(U m x-amplitudePlaneWave k x*A m) ∂ν
  have hE (m : ℕ) : ‖E m‖ ≤ C m * ∫ x, ‖g x‖ ∂ν := by
    have hi : Integrable (fun x => C m*‖g x‖) ν := hg.norm.const_mul _
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le hi (Eventually.of_forall fun x => ?_)
    rw [norm_mul,mul_comm (C m)]
    exact mul_le_mul_of_nonneg_left (hsmall m x) (norm_nonneg _)
  have hlimE : Tendsto E atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) hE (by
      simpa only [zero_mul] using hC₀.mul_const (∫ x, ‖g x‖ ∂ν)))
  have hEq (m : ℕ) : (∫ x, g x*U m x ∂ν) = E m + A m * ∫ x, g x*amplitudePlaneWave k x ∂ν := by
    have hU : Measurable (U m) := measurable_spatialAnchorExpectation (B := B) L M K h rank
      (μ m) _ ref _ _
    have hi : Integrable (fun x => g x*(U m x-amplitudePlaneWave k x*A m)) ν :=
      (hg.norm.const_mul (C m)).mono'
        (hg.aestronglyMeasurable.mul (hU.sub
          ((continuous_amplitudePlaneWave k).measurable.mul measurable_const)).aestronglyMeasurable)
        (Eventually.of_forall fun x => by
          rw [norm_mul,mul_comm (C m)]
          exact mul_le_mul_of_nonneg_left (hsmall m x) (norm_nonneg _))
    rw [← integral_const_mul,← integral_add hi (hw.const_mul (A m))]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by ring
  change Tendsto (fun m => ∫ x, g x * U m x ∂ν) atTop _
  simp_rw [hEq]
  simpa only [zero_add] using hlimE.add (hc.mul_const (∫ x, g x * amplitudePlaneWave k x ∂ν))

/-- The Fourier-distribution convention uses frequency k/(2π) for
the angular frequency in the original physical payoff. -/
theorem physicalPlaneWave_angular_apply (k : Space d) (φ : 𝓢(Space d, ℂ)) :
    physicalPlaneWave ((2*Real.pi)⁻¹ • k) φ =
      ∫ x, amplitudePlaneWave k x * φ x := by
  rw [physicalPlaneWave_apply]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    have he : 2 * (Real.pi : ℂ) * Complex.I * (↑⟪x,(2*Real.pi)⁻¹ • k⟫_ℝ) =
        (↑⟪k,x⟫_ℝ : ℂ) * Complex.I := by
      rw [real_inner_smul_right,real_inner_comm x k]
      have hp : (2*Real.pi : ℝ) ≠ 0 := (by positivity : 0 < 2*Real.pi).ne'
      push_cast
      field_simp [hp,Real.pi_ne_zero]
      <;> ring
    exact congrArg (fun a : ℂ => Complex.exp a * φ x) he

/-- The massive distributional solution gives the physical angular
wave as an almost-everywhere identity of bounded fields. -/
theorem boundedPhysicalField_eq_of_massiveEquation (m D : ℝ) (hm : 0 < m) (hD : 0 ≤ D)
    (k : Space d) (z : ℂ) (u : Space d → ℂ) (hu : MemLp u ∞ volume)
    (he : let U : 𝓢'(Space d, ℂ) := MeasureTheory.Lp.toTemperedDistribution (p := ∞) (hu.toLp u)
      (m : ℂ) • U - (D : ℂ) • Δ U = ((m : ℂ)*z) • physicalPlaneWave ((2*Real.pi)⁻¹ • k)) :
    u =ᵐ[volume] fun x => (z * ((m : ℂ)/(m + D*‖k‖^2 : ℝ))) * amplitudePlaneWave k x := by
  let L := MeasureTheory.Lp.toTemperedDistributionCLM ℂ (volume : Measure (Space d)) ∞
  let c := z * ((m : ℂ)/(m + D*‖k‖^2 : ℝ))
  let f x := c * amplitudePlaneWave k x
  have hfm : MemLp f ∞ volume := by
    refine memLp_top_of_bound
      ((continuous_const.mul (continuous_amplitudePlaneWave k)).measurable.aestronglyMeasurable)
      ‖c‖ (Eventually.of_forall fun x => ?_)
    simp [f,norm_mul,norm_amplitudePlaneWave]
  have hnorm : (2*Real.pi)^2 * ‖(2*Real.pi)⁻¹ • k‖^2 = ‖k‖^2 := by
    have hp : 0 < 2*Real.pi := by positivity
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le),mul_pow]
    field_simp [hp.ne']
  have hu' : L (hu.toLp u) = c • physicalPlaneWave ((2*Real.pi)⁻¹ • k) := by
    have hh := massiveLaplacian_planeWave_solution m D hm hD ((2*Real.pi)⁻¹ • k) z _ he
    change MeasureTheory.Lp.toTemperedDistribution (p := ∞) (hu.toLp u) = _
    simpa only [c,mul_assoc D,hnorm] using hh
  have hf' : L (hfm.toLp f) = c • physicalPlaneWave ((2*Real.pi)⁻¹ • k) := by
    ext φ
    change MeasureTheory.Lp.toTemperedDistribution (p := ∞) (hfm.toLp f) φ = c * physicalPlaneWave ((2*Real.pi)⁻¹ • k) φ
    rw [MeasureTheory.Lp.toTemperedDistribution_apply,physicalPlaneWave_angular_apply,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp hfm] with x hx
    rw [hx,smul_eq_mul]
    dsimp only [f]
    ring
  have hLp : hu.toLp u = hfm.toLp f := by
    apply (LinearMap.ker_eq_bot.mp (MeasureTheory.Lp.ker_toTemperedDistributionCLM_eq_bot
      (F := ℂ) (μ := (volume : Measure (Space d))) (p := ∞)))
    exact hu'.trans hf'.symm
  filter_upwards [MemLp.coeFn_toLp hu,MemLp.coeFn_toLp hfm] with x hx hy
  exact hx.symm.trans ((congrArg (fun v : Lp ℂ ∞ volume => v x) hLp).trans hy)

end LorentzMirror.Homogenization
