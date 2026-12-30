import LorentzMirror.Homogenization.PhysicalAnchorCubeCost
import LorentzMirror.Homogenization.PhysicalAnchorTestConcentration
import LorentzMirror.Homogenization.SpatialCellVolume

open Filter MeasureTheory Set
open LorentzMirror.Moments LorentzMirror.Retention
open scoped Classical Topology ENNReal InnerProductSpace unitInterval

namespace LorentzMirror.Homogenization

variable {B b d : ℕ} [NeZero B] [NeZero b]

/-- The fixed continuum cube used as a physical weak test. -/
def physicalAmplitudeTestCube (d : ℕ) (δ : ℝ) : Set (Space d) :=
  {x | ∀ i, x i ∈ Ico (-δ) δ}

theorem measurableSet_physicalAmplitudeTestCube (d : ℕ) (δ : ℝ) :
    MeasurableSet (physicalAmplitudeTestCube d δ) := by
  let T : Set (Fin d → ℝ) := Set.pi univ (fun _ => Ico (-δ) δ)
  have ht : MeasurableSet T := (measurableSet_pi finite_univ.countable).mpr
    (Or.inl fun _ _ => measurableSet_Ico)
  convert (WithLp.measurable_ofLp 2 (Fin d → ℝ)) ht using 1
  ext x
  simp [physicalAmplitudeTestCube,T]

theorem volume_physicalAmplitudeTestCube (d : ℕ) (δ : ℝ) :
    volume (physicalAmplitudeTestCube d δ) = ENNReal.ofReal (2*δ)^d := by
  let T : Set (Fin d → ℝ) := Set.pi univ (fun _ => Ico (-δ) δ)
  let f : Space d → (Fin d → ℝ) := WithLp.ofLp
  have hf : MeasurePreserving f := PiLp.volume_preserving_ofLp (Fin d)
  have ht : MeasurableSet T := (measurableSet_pi finite_univ.countable).mpr
    (Or.inl fun _ _ => measurableSet_Ico)
  have h : physicalAmplitudeTestCube d δ = f ⁻¹' T := by
    ext x
    simp [physicalAmplitudeTestCube,T,f]
  rw [h]
  rw [hf.measure_preimage ht.nullMeasurableSet,Real.volume_pi_Ico]
  simp [two_mul]

/-- Normalize Lebesgue measure on the actual fixed continuum cube. -/
noncomputable def physicalAmplitudeTestCubeLaw (d : ℕ) (δ : ℝ) : Measure (Space d) :=
  (volume (physicalAmplitudeTestCube d δ))⁻¹ • volume.restrict (physicalAmplitudeTestCube d δ)

theorem physicalAmplitudeTestCubeLaw_probability (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    IsProbabilityMeasure (physicalAmplitudeTestCubeLaw d δ) :=
  ProbabilityTheory.cond_isProbabilityMeasure_of_finite
    (by rw [volume_physicalAmplitudeTestCube]; exact pow_ne_zero _ (ENNReal.ofReal_ne_zero_iff.mpr (by positivity)))
    (by rw [volume_physicalAmplitudeTestCube]; exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top)

private theorem ae_physicalAmplitudeTestCubeLaw_mem (d : ℕ) (δ : ℝ) :
    ∀ᵐ x ∂physicalAmplitudeTestCubeLaw d δ, x ∈ physicalAmplitudeTestCube d δ :=
  ProbabilityTheory.ae_cond_mem (measurableSet_physicalAmplitudeTestCube d δ)

private theorem amplitudeCube_norm_le {δ : ℝ} (hδ : 0 < δ) (x : Space d)
    (hx : x ∈ physicalAmplitudeTestCube d δ) : ‖x‖ ≤ Real.sqrt d * δ := by
  have hsq : Real.sqrt ((d : ℝ)*δ^2) = Real.sqrt d * δ := by
    rw [Real.sqrt_mul (by positivity : 0 ≤ (d : ℝ)),Real.sqrt_sq hδ.le]
  rw [PiLp.norm_eq_of_L2,← hsq]
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ _i : Fin d, δ^2 := Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (by
        rw [Real.norm_eq_abs,abs_le]
        exact ⟨(hx i).1,(hx i).2.le⟩) _
    _ = _ := by simp [nsmul_eq_mul]

private theorem norm_amplitudePlaneWave_sub_one_le (k x : Space d) :
    ‖amplitudePlaneWave k x-1‖ ≤ ‖k‖*‖x‖ := by
  unfold amplitudePlaneWave
  rw [mul_comm (↑(⟪k,x⟫_ℝ) : ℂ) _]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans (norm_inner_le_norm k x)

set_option maxHeartbeats 400000 in
/-- A tested physical cube mean and the uniform neighbor estimate
control the ordinary-law mean absolute error at the root. -/
theorem integral_rootAmplitudeError_le_fixedCube (L M K h : ℝ) (rank : State d → ℕ)
    (f : State d → ℂ) (hf : ∀ a, ‖f a‖ ≤ 1) (ref : Port d)
    (μ : Measure (RootedSignedSample b d)) [IsProbabilityMeasure μ]
    (mesh : ℝ) (hmesh : 0 < mesh) (δ : ℝ) (hδ : 0 < δ) (k : Space d) (c : ℂ)
    (C : ℝ) (hC : 0 ≤ C)
    (hstep : ∀ q i, (∫ z, ‖spatialAnchorValue (B := B) L M K h rank f ref q z -
      spatialAnchorValue (B := B) L M K h rank f ref (q + Port.displacement (i,true)) z‖ ∂μ) ≤ C) :
    (∫ z, ‖spatialAnchorValue (B := B) L M K h rank f ref 0 z - c‖ ∂μ) ≤
      (∫ z, ‖physicalAnchorTestError (B := B) L M K h rank f ref mesh
        (physicalAmplitudeTestCubeLaw d δ) (fun _ => 1) k c z‖ ∂μ) +
      d * (δ/mesh+1) * C + ‖c‖*‖k‖*Real.sqrt d*δ := by
  let ν := physicalAmplitudeTestCubeLaw d δ
  let : IsProbabilityMeasure ν := physicalAmplitudeTestCubeLaw_probability d hδ
  let U := spatialAnchorValue (B := B) (b := b) L M K h rank f ref
  let V := physicalCellAnchor (B := B) (b := b) L M K h rank f ref mesh
  let T := physicalAnchorTestError (B := B) (b := b) L M K h rank f ref mesh ν (fun _ => 1) k c
  let A (z : RootedSignedSample b d) := ∫ x, ‖U 0 z - V z x‖ ∂ν
  have hU (q : Site d) : Measurable (U q) := measurable_spatialAnchorValue L M K h rank f ref q
  have hV : Measurable (fun zx : RootedSignedSample b d × Space d => V zx.1 zx.2) :=
    measurable_physicalCellAnchor (B := B) (b := b) L M K h rank f ref mesh
  have hBound (z : RootedSignedSample b d) (q : Site d) : ‖U q z‖ ≤ 1 :=
    norm_spatialAnchorValue_le (B := B) L M K h rank f ref q hf z
  have hValue (z : RootedSignedSample b d) (x : Space d) : ‖V z x‖ ≤ 1 :=
    hBound z (fun i => ⌊x i / mesh⌋)
  have hvz (z : RootedSignedSample b d) : Measurable (V z) := by
    let P (x : Space d) : RootedSignedSample b d × Space d := (z,x)
    have hm : Measurable P := measurable_const.prodMk measurable_id
    change Measurable ((fun zx : RootedSignedSample b d × Space d => V zx.1 zx.2) ∘ P)
    exact hV.comp hm
  have hIntV (z : RootedSignedSample b d) : Integrable (V z) ν :=
    Integrable.of_bound (hvz z).aestronglyMeasurable 1 (Eventually.of_forall (hValue z))
  have hPF : Integrable (amplitudePlaneWave k) ν :=
    Integrable.of_bound (continuous_amplitudePlaneWave k).measurable.aestronglyMeasurable 1
      (Eventually.of_forall fun x => (norm_amplitudePlaneWave k x).le)
  have hAi : Integrable (fun zx : RootedSignedSample b d × Space d => ‖U 0 zx.1 - V zx.1 zx.2‖)
      (μ.prod ν) := by
    have hm : Measurable (fun zx : RootedSignedSample b d × Space d => ‖U 0 zx.1 - V zx.1 zx.2‖) :=
      (((hU 0).comp measurable_fst).sub hV).norm
    apply Integrable.of_bound hm.aestronglyMeasurable 2
    exact Eventually.of_forall fun zx => by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact (norm_sub_le _ _).trans ((add_le_add (hBound zx.1 0) (hValue zx.1 zx.2)).trans_eq (by norm_num))
  have hAint : Integrable A μ := hAi.integral_prod_left
  have hTm : Measurable T :=
    measurable_physicalAnchorTestError (B := B) (b := b) L M K h rank f ref mesh ν _ measurable_const k c
  have hTi : Integrable (fun z => ‖T z‖) μ := by
    apply Integrable.of_bound hTm.norm.aestronglyMeasurable (1+‖c‖)
    exact Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      dsimp only [T,physicalAnchorTestError]
      simp only [one_mul]
      refine (norm_integral_le_of_norm_le_const (C := 1+‖c‖) (Eventually.of_forall fun x => ?_)).trans_eq (by simp)
      exact (norm_sub_le _ _).trans (by rw [norm_mul,norm_amplitudePlaneWave,mul_one]; gcongr; exact hValue z x)
  let phaseErr := ‖c‖*‖k‖*Real.sqrt d*δ
  have hpoint (z : RootedSignedSample b d) : ‖U 0 z-c‖ ≤ ‖T z‖ + A z + phaseErr := by
    have hc : U 0 z-c = T z + (∫ x, U 0 z - V z x ∂ν) +
        (∫ x, c * (amplitudePlaneWave k x-1) ∂ν) := by
      dsimp only [T,physicalAnchorTestError]
      simp only [one_mul]
      have hPhaseEq : (∫ x, c * (amplitudePlaneWave k x-1) ∂ν) =
          c * ((∫ x, amplitudePlaneWave k x ∂ν)-1) := by
        rw [integral_const_mul,integral_sub hPF (integrable_const (1 : ℂ))]
        simp only [integral_const,probReal_univ,one_smul]
      rw [hPhaseEq,integral_sub (hIntV z) (hPF.const_mul _),
        integral_sub (integrable_const _) (hIntV z),integral_const_mul]
      simp only [integral_const,probReal_univ,one_smul]
      ring
    have hphase : ‖∫ x, c * (amplitudePlaneWave k x-1) ∂ν‖ ≤ phaseErr := by
      refine (norm_integral_le_of_norm_le_const (C := phaseErr) ?_).trans_eq (by simp only [probReal_univ,mul_one])
      filter_upwards [ae_physicalAmplitudeTestCubeLaw_mem d δ] with x hx
      rw [norm_mul]
      have hw := (norm_amplitudePlaneWave_sub_one_le k x).trans
        (mul_le_mul_of_nonneg_left (amplitudeCube_norm_le hδ x hx) (norm_nonneg _))
      exact (mul_le_mul_of_nonneg_left hw (norm_nonneg _)).trans_eq (by dsimp only [phaseErr]; ring)
    rw [hc]
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add le_rfl (norm_integral_le_integral_norm _))) hphase)
  have hAmean : (∫ z, A z ∂μ) ≤ d*(δ/mesh+1)*C := by
    dsimp only [A]
    rw [integral_integral_swap hAi]
    have H : Integrable (fun x => ∫ z, ‖U 0 z - V z x‖ ∂μ) ν := hAi.integral_prod_right
    refine (integral_mono_ae H (integrable_const (d*(δ/mesh+1)*C)) ?_).trans_eq ?_
    swap
    · rw [integral_const,probReal_univ,one_smul]
    filter_upwards [ae_physicalAmplitudeTestCubeLaw_mem d δ] with x hx
    let q : Site d := fun i => ⌊x i / mesh⌋
    have hcoord (i : Fin d) : |(q i : ℝ)| ≤ δ/mesh + 1 := by
      rw [abs_le]
      have hi := Int.floor_le (x i / mesh)
      have hj := Int.lt_floor_add_one (x i / mesh)
      have hlo : -(δ/mesh) ≤ x i / mesh := by
        rw [← neg_div]
        exact div_le_div_of_nonneg_right (hx i).1 hmesh.le
      have hup : x i / mesh ≤ δ/mesh := div_le_div_of_nonneg_right (hx i).2.le hmesh.le
      change -(δ/mesh+1) ≤ (⌊x i/mesh⌋ : ℝ) ∧ _ ≤ _
      exact ⟨by linarith,by linarith⟩
    have hg := integral_physicalAnchor_sub_root_le_coordinate (B := B) L M K h rank f hf ref μ C hC hstep q
    refine hg.trans (mul_le_mul_of_nonneg_right ?_ hC)
    exact (Finset.sum_le_sum fun i _ => hcoord i).trans_eq (by simp [nsmul_eq_mul, mul_add])
  have hRoot : Integrable (fun z => ‖U 0 z-c‖) μ :=
    Integrable.of_bound ((hU 0).sub measurable_const).norm.aestronglyMeasurable (1+‖c‖)
      (Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact (norm_sub_le _ _).trans (add_le_add_left (hBound z 0) _))
  change (∫ z, ‖U 0 z-c‖ ∂μ) ≤ _
  refine (integral_mono hRoot ((hTi.add hAint).add (integrable_const _)) hpoint).trans ?_
  change (∫ z, ((fun z => ‖T z‖) + A) z + phaseErr ∂μ) ≤ _
  rw [integral_add (hTi.add hAint) (integrable_const phaseErr)]
  change ((∫ z, ‖T z‖ + A z ∂μ) + _) ≤ _
  rw [integral_add hTi hAint,
    integral_const,probReal_univ,one_smul]
  exact add_le_add (add_le_add le_rfl hAmean) le_rfl

/-- Once fixed physical cube tests concentrate at the common
plane-wave solution, the ordinary-law anchor at the origin has the
same amplitude. The cube is kept fixed as the cut rate tends to zero
and its radius is decreased only afterwards. -/
theorem physicalAnchorRoot_mean_tendsto_of_cubeTests {n : ℕ} (hb : 3 ≤ b)
    (L K M : ℕ) (h p : ℝ) (hcap : 2*(K : ℝ) < B) (hsize : (K : ℝ)+1 < B) (hpos : 0 < h)
    (r : ℝ≥0∞) (hr : r ≤ 1/2)
    (hw : ∀ (a : Site (n+3)) (m : ℕ), FullBoxWitnessBound a B b m p L K M h r)
    (rank : State (n+3) → ℕ) (hrank : Function.Injective rank)
    (rate : ℕ → I) (ε : ℕ → ℝ) (hε : ∀ m, 0 < ε m)
    (hrate : ∀ m, (rate m : ℝ) = (ε m)^2) (he : Tendsto ε atTop (𝓝 0))
    (ref : Port (n+3)) (k : Space (n+3)) (c : ℂ)
    (hTest : ∀ δ : ℝ, 0 < δ → Tendsto (fun m => ∫ z,
      ‖physicalAnchorTestError (B := B) L M K h rank (midpointFourierPayoff k (ε m)) ref
        (ε m * B) (physicalAmplitudeTestCubeLaw (n+3) δ) (fun _ => 1) k c z‖
        ∂rootedSignedLaw b (n+3) p (rate m)) atTop (𝓝 0)) :
    Tendsto (fun m => ∫ z, ‖spatialAnchorValue (B := B) L M K h rank
      (midpointFourierPayoff k (ε m)) ref 0 z - c‖ ∂rootedSignedLaw b (n+3) p (rate m)) atTop (𝓝 0) := by
  let d := n+3
  let μ m := rootedSignedLaw b d p (rate m)
  let f m := midpointFourierPayoff k (ε m)
  let U m := spatialAnchorValue (B := B) (b := b) L M K h rank (f m) ref
  let : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  let : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let : ∀ m, IsProbabilityMeasure (μ m) := fun m => by unfold μ rootedSignedLaw markedCutSampleLaw; infer_instance
  obtain ⟨C,hC,hQ⟩ := exists_positiveNeighborAnchor_mean_le (B := B) hb L K M h p hcap hsize hpos r hr hw
  have hf (m : ℕ) (t : State d) : ‖f m t‖ ≤ 1 := (norm_midpointFourierPayoff _ _ _).le
  have hNear (m : ℕ) (q : Site d) (i : Fin d) :
      (∫ z, ‖U m q z - U m (q+Port.displacement (i,true)) z‖ ∂μ m) ≤ ε m * C.toReal := by
    let V z := ‖U m q z - U m (q+Port.displacement (i,true)) z‖
    have hm (v : Site d) : Measurable (U m v) := measurable_spatialAnchorValue L M K h rank (f m) ref v
    have hi : Integrable V (μ m) :=
      Integrable.of_bound (((hm q).sub (hm (q+Port.displacement (i,true)))).norm.aestronglyMeasurable) 2
        (Eventually.of_forall fun z => by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact (norm_sub_le _ _).trans (by
            linarith [norm_spatialAnchorValue_le (B := B) L M K h rank (f m) ref q (hf m) z,
              norm_spatialAnchorValue_le (B := B) L M K h rank (f m) ref
                (q+Port.displacement (i,true)) (hf m) z]))
    have hv := hQ (rate m) (ε m) (hε m) (hrate m) k rank hrank ref q i
    change (∫⁻ z, ENNReal.ofReal (V z) ∂μ m) ≤ _ at hv
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => norm_nonneg _)] at hv
    have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC.ne) hv
    simpa only [ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _),ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (hε m).le,V] using ht
  have hB : (0 : ℝ) < B := by exact_mod_cast NeZero.pos B
  let D : ℝ := d*C.toReal/B + ‖c‖*‖k‖*Real.sqrt d
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun _ =>
    ha.trans_le (integral_nonneg fun _ => norm_nonneg _),?_⟩
  intro a ha
  let δ := a/(2*(D+1))
  have hδ : 0 < δ := by positivity
  have hδD : δ*D < a := by
    dsimp only [δ]
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    nlinarith
  let T m := ∫ z,
    ‖physicalAnchorTestError (B := B) L M K h rank (f m) ref
      (ε m * B) (physicalAmplitudeTestCubeLaw d δ) (fun _ => 1) k c z‖ ∂μ m
  have hT : Tendsto T atTop (𝓝 0) := hTest δ hδ
  have hUpper : Tendsto (fun m => T m + d*C.toReal*ε m + δ*D) atTop (𝓝 (δ*D)) := by
    simpa only [mul_zero,zero_add] using (hT.add (he.const_mul (d*C.toReal))).add tendsto_const_nhds
  filter_upwards [hUpper.eventually_lt_const hδD] with m hm
  refine (integral_rootAmplitudeError_le_fixedCube (B := B) L M K h rank (f m) (hf m) ref
    (μ m) (ε m * B) (mul_pos (hε m) hB) δ hδ k c (ε m*C.toReal)
    (mul_nonneg (hε m).le ENNReal.toReal_nonneg) (hNear m)).trans_lt ?_
  have hEq : d * (δ/(ε m*B)+1) * (ε m*C.toReal) +
      ‖c‖*‖k‖*Real.sqrt d*δ = d*C.toReal*ε m + δ*D := by
    dsimp only [D]
    field_simp [(hε m).ne', hB.ne']
    ring
  change T m + d * (δ/(ε m*B)+1) * (ε m*C.toReal) + ‖c‖*‖k‖*Real.sqrt d*δ < a
  rwa [add_assoc,hEq,← add_assoc]

end LorentzMirror.Homogenization
