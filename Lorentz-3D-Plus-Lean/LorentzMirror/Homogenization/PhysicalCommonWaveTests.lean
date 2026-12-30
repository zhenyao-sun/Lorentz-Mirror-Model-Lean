import LorentzMirror.Homogenization.PhysicalCommonWaveShape
import LorentzMirror.Homogenization.PhysicalAnchorOrdinaryLimit
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

open Filter MeasureTheory Set
open LorentzMirror.Moments
open scoped Classical NNReal ENNReal Topology SchwartzMap Laplacian unitInterval

namespace LorentzMirror.Homogenization

/-- A single strictly positive integrable physical weight allows the
same weak L² subsequence to test every fixed macroscopic cube. -/
noncomputable def physicalCommonWaveWeight (d : ℕ) (x : Space d) : ℝ≥0 :=
  Real.toNNReal ((1+‖x‖)^(-((d:ℝ)+1)))

noncomputable def physicalCommonWaveMeasure (d : ℕ) : Measure (Space d) :=
  volume.withDensity fun x => (physicalCommonWaveWeight d x : ℝ≥0∞)

theorem measurable_physicalCommonWaveWeight (d : ℕ) : Measurable (physicalCommonWaveWeight d) := by
  unfold physicalCommonWaveWeight
  fun_prop

theorem physicalCommonWaveWeight_pos (d : ℕ) (x : Space d) :
    0 < physicalCommonWaveWeight d x :=
  Real.toNNReal_pos.mpr (Real.rpow_pos_of_pos (by positivity) _)

theorem physicalCommonWaveMeasure_finite (d : ℕ) : IsFiniteMeasure (physicalCommonWaveMeasure d) := by
  refine ⟨?_⟩
  rw [physicalCommonWaveMeasure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  have hi : Integrable (fun x : Space d => (1+‖x‖)^(-((d:ℝ)+1))) :=
    integrable_one_add_norm (by
      rw [(WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).finrank_eq,Module.finrank_pi_fintype]
      simp)
  have hl := hi.hasFiniteIntegral
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => Real.rpow_nonneg (by positivity) _)] at hl
  simpa only [physicalCommonWaveWeight,ENNReal.ofNNReal_toNNReal] using hl

theorem ae_physicalCommonWaveMeasure_iff {d : ℕ} {P : Space d → Prop} :
    (∀ᵐ x ∂physicalCommonWaveMeasure d, P x) ↔ ∀ᵐ x ∂volume, P x := by
  unfold physicalCommonWaveMeasure
  rw [ae_withDensity_iff (measurable_physicalCommonWaveWeight d).coe_nnreal_ennreal]
  exact eventually_congr (Eventually.of_forall fun x => by
    simp [(physicalCommonWaveWeight_pos d x).ne'])

private theorem cubeInverseWeight_bound {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (x : Space d) (hx : x ∈ physicalAmplitudeTestCube d δ) :
    ((physicalCommonWaveWeight d x : ℝ)⁻¹) ≤ (1+Real.sqrt d*δ)^((d:ℝ)+1) := by
  have hnorm : ‖x‖ ≤ Real.sqrt d*δ := by
    have hsq : Real.sqrt ((d:ℝ)*δ^2) = Real.sqrt d*δ := by
      rw [Real.sqrt_mul (by positivity : 0 ≤ (d:ℝ)),Real.sqrt_sq hδ.le]
    rw [PiLp.norm_eq_of_L2,← hsq]
    apply Real.sqrt_le_sqrt
    calc
      _ ≤ ∑ _ : Fin d, δ^2 := Finset.sum_le_sum fun i _ =>
        pow_le_pow_left₀ (norm_nonneg _) (by
          rw [Real.norm_eq_abs,abs_le]
          exact ⟨(hx i).1,(hx i).2.le⟩) _
      _ = _ := by simp [nsmul_eq_mul]
  unfold physicalCommonWaveWeight
  rw [Real.coe_toNNReal _ (Real.rpow_nonneg (by positivity) _),Real.rpow_neg (by positivity),inv_inv]
  exact Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)

/-- The constant test on the physical cube is an exact square
integrable test for the common weighted spatial subsequence. -/
theorem restrictCube_pairing_eq_commonWaveTest {d : ℕ} (δ : ℝ) (hδ : 0 < δ) :
    ∃ g : Lp ℂ 2 (physicalCommonWaveMeasure d),
      ∀ u : Space d → ℂ, (∫ x, u x ∂physicalAmplitudeTestCubeLaw d δ) =
        ∫ x, u x * g x ∂physicalCommonWaveMeasure d := by
  let ν := physicalCommonWaveMeasure d
  let : IsFiniteMeasure ν := physicalCommonWaveMeasure_finite d
  let Q := physicalAmplitudeTestCube d δ
  let C := ((volume Q)⁻¹).toReal
  let W (x : Space d) : ℝ := (physicalCommonWaveWeight d x : ℝ)
  let v : Space d → ℂ := Q.indicator fun x => ((C* (W x)⁻¹ : ℝ) : ℂ)
  have hQ : MeasurableSet Q := measurableSet_physicalAmplitudeTestCube d δ
  have hm : Measurable v :=
    ((Complex.continuous_ofReal.measurable.comp
      ((measurable_physicalCommonWaveWeight d).coe_nnreal_real.inv.const_mul C))).indicator hQ
  have hV : MemLp v 2 ν := by
    refine MemLp.of_bound hm.aestronglyMeasurable (C*(1+Real.sqrt d*δ)^((d:ℝ)+1))
      (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Q
    · rw [show v x = _ from indicator_of_mem hx _,Complex.norm_real,Real.norm_of_nonneg (by dsimp [W,C]; positivity)]
      exact mul_le_mul_of_nonneg_left (cubeInverseWeight_bound hδ x hx) ENNReal.toReal_nonneg
    · rw [show v x = 0 from indicator_of_notMem hx _,norm_zero]
      dsimp only [C]
      positivity
  refine ⟨hV.toLp v,fun u => ?_⟩
  calc
    _ = C * ∫ x in Q, u x := by
      rw [physicalAmplitudeTestCubeLaw,integral_smul_measure]
      rfl
    _ = ∫ x, u x * v x ∂ν := by
      change _ = ∫ x, u x * v x ∂physicalCommonWaveMeasure d
      rw [physicalCommonWaveMeasure,integral_withDensity_eq_integral_smul
        (measurable_physicalCommonWaveWeight d),← integral_indicator hQ,← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        change (C:ℂ) * Q.indicator u x = physicalCommonWaveWeight d x • (u x * v x)
        by_cases hx : x ∈ Q
        · rw [show v x = _ from indicator_of_mem hx _,indicator_of_mem hx]
          have hw : W x ≠ 0 := by
            dsimp only [W]
            exact_mod_cast (physicalCommonWaveWeight_pos d x).ne'
          change (C:ℂ)*u x = (W x : ℂ)*(u x*((C*(W x)⁻¹ : ℝ):ℂ))
          push_cast
          field_simp [hw]
          <;> ring
        · simp [v,hx]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [MemLp.coeFn_toLp hV] with x hx
      rw [hx]

/-- If the common weighted weak field solves the tested massive PDE,
the weak test for every fixed physical cube has the exact same
multiplier and Fourier coefficient. -/
theorem physicalCube_pairing_tendsto_of_commonWavePDE {d : ℕ}
    (m D : ℝ) (hm : 0 < m) (hD : 0 ≤ D) (k : Space d) (z : ℂ)
    (U : ℕ → Space d → ℂ) (u : Lp ℂ 2 (physicalCommonWaveMeasure d))
    (hu : MemLp (u : Space d → ℂ) ∞ volume)
    (hPDE : let W : 𝓢'(Space d, ℂ) := MeasureTheory.Lp.toTemperedDistribution (p := ∞) (hu.toLp (u : Space d → ℂ))
      (m : ℂ) • W - (D : ℂ) • Δ W = ((m : ℂ)*z) • physicalPlaneWave ((2*Real.pi)⁻¹ • k))
    (hWeak : ∀ g : Lp ℂ 2 (physicalCommonWaveMeasure d),
      Tendsto (fun j => ∫ x, star (U j x) * g x ∂physicalCommonWaveMeasure d)
        atTop (𝓝 (inner ℂ u g))) (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun j => ∫ x, U j x ∂physicalAmplitudeTestCubeLaw d δ) atTop
      (𝓝 ((z*((m : ℂ)/(m+D*‖k‖^2 : ℝ))) *
        ∫ x, amplitudePlaneWave k x ∂physicalAmplitudeTestCubeLaw d δ)) := by
  let ν := physicalCommonWaveMeasure d
  let c := z*((m : ℂ)/(m+D*‖k‖^2 : ℝ))
  obtain ⟨g,hg⟩ := restrictCube_pairing_eq_commonWaveTest (d := d) δ hδ
  have he : (u : Space d → ℂ) =ᵐ[ν] fun x => c * amplitudePlaneWave k x :=
    (ae_physicalCommonWaveMeasure_iff (d := d)).mpr
      (boundedPhysicalField_eq_of_massiveEquation m D hm hD k z u hu hPDE)
  have hgc : MemLp (fun x => star (g x)) 2 ν :=
    (Lp.memLp g).norm.mono' (Complex.continuous_conj.measurable.comp
      (Lp.stronglyMeasurable g).measurable).aestronglyMeasurable
      (Eventually.of_forall fun x => (Complex.norm_conj (g x)).le)
  let G := hgc.toLp _
  have hh := (Complex.continuous_conj.tendsto (inner ℂ u G)).comp (hWeak G)
  have hseq (j : ℕ) : star (∫ x, star (U j x)*G x ∂ν) =
      ∫ x, U j x ∂physicalAmplitudeTestCubeLaw d δ := by
    change (starRingEnd ℂ) (∫ x, star (U j x)*G x ∂ν) = _
    rw [hg,← integral_conj]
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp hgc] with x hx
    change star (star (U j x) * G x) = U j x * g x
    rw [hx,star_mul,star_star,star_star]
    exact mul_comm _ _
  have hresult : star (inner ℂ u G) =
      c * ∫ x, amplitudePlaneWave k x ∂physicalAmplitudeTestCubeLaw d δ := by
    rw [L2.inner_def]
    change (starRingEnd ℂ) (∫ x, inner ℂ (u x) (G x) ∂ν) = _
    rw [← integral_conj,← integral_const_mul,hg]
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp hgc,he] with x hx hx'
    change star (G x * star (u x)) = (c * amplitudePlaneWave k x)*g x
    rw [star_mul,star_star,hx,hx',star_star]
  change Tendsto (fun j => star (∫ x, star (U j x)*G x ∂ν)) atTop (𝓝 (star (inner ℂ u G))) at hh
  simp_rw [hseq,hresult] at hh
  exact hh

/-- A simultaneous source subsequence whose actual multiplier field
solves the massive equation supplies the ordinary physical cube tests
used by all-port concentration. -/
theorem physicalAnchorCubeTest_mean_tendsto_of_commonWavePDE {d b B : ℕ} [NeZero b] [NeZero B]
    (L M K h p : ℝ) (rank : State d → ℕ) (rate : ℕ → I) (ε : ℕ → ℝ)
    (ref : Port d) (k : Space d) (m D : ℝ) (hm : 0 < m) (hD : 0 ≤ D)
    (hSub : ∀ (Z : ℕ → RootedSignedSample b d → ℂ), (∀ j, Measurable (Z j)) →
      (∀ j z, ‖Z j z‖ ≤ 1) → ∀ s : ℕ → ℕ, Tendsto s atTop atTop →
      ∃ (r : ℕ → ℕ) (z₀ : ℂ) (u : Lp ℂ 2 (physicalCommonWaveMeasure d))
        (hu : MemLp (u : Space d → ℂ) ∞ volume), StrictMono r ∧
        Tendsto (fun m => ∫ z, Z (s (r m)) z ∂rootedSignedLaw b d p (rate (s (r m)))) atTop (𝓝 z₀) ∧
        (let W : 𝓢'(Space d, ℂ) := MeasureTheory.Lp.toTemperedDistribution (p := ∞)
            (hu.toLp (u : Space d → ℂ))
         (m : ℂ) • W - (D : ℂ) • Δ W = ((m : ℂ)*z₀) • physicalPlaneWave ((2*Real.pi)⁻¹ • k)) ∧
        ∀ g : Lp ℂ 2 (physicalCommonWaveMeasure d), Tendsto (fun j => ∫ x,
          star (spatialAnchorExpectation (B := B) L M K h rank
            (rootedSignedLaw b d p (rate (s (r j)))) (midpointFourierPayoff k (ε (s (r j))))
            ref (ε (s (r j))*B) (Z (s (r j))) x) * g x ∂physicalCommonWaveMeasure d)
          atTop (𝓝 (inner ℂ u g)))
    (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun j => ∫ z,
      ‖physicalAnchorTestError (B := B) L M K h rank (midpointFourierPayoff k (ε j)) ref
        (ε j*B) (physicalAmplitudeTestCubeLaw d δ) (fun _ => 1) k
          ((m : ℂ)/(m+D*‖k‖^2 : ℝ)) z‖ ∂rootedSignedLaw b d p (rate j)) atTop (𝓝 0) := by
  let ν := physicalAmplitudeTestCubeLaw d δ
  let : IsProbabilityMeasure ν := physicalAmplitudeTestCubeLaw_probability d hδ
  apply physicalAnchorTest_mean_tendsto_of_commonWeakLimit (B := B) L M K h p rank rate ε ref ν
    (fun _ => 1) measurable_const (integrable_const 1) k _
  intro Z hZ hb s hs
  obtain ⟨r,z₀,u,hu,hr,hmean,hPDE,hWeak⟩ := hSub Z hZ hb s hs
  refine ⟨r,z₀,hr,hmean,?_⟩
  simpa only [one_mul] using physicalCube_pairing_tendsto_of_commonWavePDE m D hm hD k z₀
    (fun j => spatialAnchorExpectation (B := B) L M K h rank (rootedSignedLaw b d p (rate (s (r j))))
      (midpointFourierPayoff k (ε (s (r j)))) ref (ε (s (r j))*B) (Z (s (r j))))
    u hu hPDE hWeak δ hδ

end LorentzMirror.Homogenization
