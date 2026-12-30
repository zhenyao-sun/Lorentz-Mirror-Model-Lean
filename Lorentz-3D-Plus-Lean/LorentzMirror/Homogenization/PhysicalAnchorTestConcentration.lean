import LorentzMirror.Homogenization.SpatialAnchorValue
import LorentzMirror.Homogenization.SpatialSlotEnergyTransport
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Sequences
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

open Filter MeasureTheory Set
open scoped Classical Topology unitInterval InnerProductSpace

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b B d : ℕ} [NeZero b] [NeZero B]

/-- A measurable unit multiplier whose product with the physical test
error is its nonnegative modulus, including at a zero readout. -/
noncomputable def anchorConjugatePhase (v : ℂ) : ℂ :=
  if v = 0 then 0 else star v / (‖v‖ : ℂ)

theorem measurable_anchorConjugatePhase : Measurable anchorConjugatePhase :=
  (measurable_const : Measurable (fun _ : ℂ => (0 : ℂ))).ite (measurableSet_singleton 0)
    ((continuous_star.measurable).div (Complex.continuous_ofReal.measurable.comp continuous_norm.measurable))

theorem norm_anchorConjugatePhase_le (v : ℂ) : ‖anchorConjugatePhase v‖ ≤ 1 := by
  by_cases hv : v = 0
  · simp [hv,anchorConjugatePhase]
  · rw [anchorConjugatePhase,ite_eq_right hv,norm_div,norm_star,Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr hv)]

theorem anchorConjugatePhase_mul (v : ℂ) : anchorConjugatePhase v * v = (‖v‖ : ℂ) := by
  by_cases hv : v = 0
  · simp [hv]
  · rw [anchorConjugatePhase,ite_eq_right hv,div_mul_eq_mul_div,Complex.star_def,mul_comm (starRingEnd ℂ v) v,Complex.mul_conj,
      ← Complex.sq_norm,Complex.ofReal_pow,pow_two,mul_div_cancel_right₀ _
        (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv))]

/-- The original physical harmonic anchor field read at its containing
cell of mesh mesh. -/
noncomputable def physicalCellAnchor (L M K h : ℝ) (rank : State d → ℕ)
    (f : State d → ℂ) (ref : Port d) (mesh : ℝ) (z : RootedSignedSample b d) (x : Space d) : ℂ :=
  spatialAnchorValue (B := B) L M K h rank f ref (fun i => ⌊x i / mesh⌋) z

set_option maxHeartbeats 600000 in
theorem measurable_physicalCellAnchor (L M K h : ℝ) (rank : State d → ℕ)
    (f : State d → ℂ) (ref : Port d) (mesh : ℝ) :
    Measurable (fun v : RootedSignedSample b d × Space d =>
      physicalCellAnchor (B := B) L M K h rank f ref mesh v.1 v.2) := by
  let idx (x : Space d) : Site d := fun i => ⌊x i / mesh⌋
  have hm (i : Fin d) : Measurable (fun x : Space d => x i) :=
    (measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 (Fin d → ℝ))
  have hi : Measurable idx := measurable_pi_iff.mpr fun i =>
    Int.measurable_floor.comp ((hm i).div_const mesh)
  let G (v : RootedSignedSample b d × Site d) :=
    spatialAnchorValue (B := B) L M K h rank f ref v.2 v.1
  have hG : Measurable G := by
    refine measurable_from_prod_countable_left (f := G) (fun q => ?_)
    exact measurable_spatialAnchorValue (B := B) (b := b) L M K h rank f ref q
  let F (v : RootedSignedSample b d × Space d) : RootedSignedSample b d × Site d := (v.1,idx v.2)
  have hF : Measurable F := measurable_fst.prodMk (hi.comp measurable_snd)
  change Measurable (G ∘ F)
  exact hG.comp hF

/-- The continuum plane wave paired with the exact cell-anchor field. -/
noncomputable def amplitudePlaneWave (k x : Space d) : ℂ :=
  Complex.exp ((⟪k,x⟫_ℝ : ℝ) * Complex.I)

theorem continuous_amplitudePlaneWave (k : Space d) : Continuous (amplitudePlaneWave k) :=
  Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)).mul_const _)

theorem norm_amplitudePlaneWave (k x : Space d) : ‖amplitudePlaneWave k x‖ = 1 := by
  simp [amplitudePlaneWave,Complex.norm_exp]

/-- The integrated physical cell test. A cube indicator can be
implemented exactly by restricting the spatial measure. -/
noncomputable def physicalAnchorTestError (L M K h : ℝ) (rank : State d → ℕ)
    (f : State d → ℂ) (ref : Port d) (mesh : ℝ) (ν : Measure (Space d))
    (ψ : Space d → ℂ) (k : Space d) (c : ℂ) (z : RootedSignedSample b d) : ℂ :=
  ∫ x, ψ x * (physicalCellAnchor (B := B) L M K h rank f ref mesh z x - c * amplitudePlaneWave k x) ∂ν

theorem measurable_physicalAnchorTestError (L M K h : ℝ) (rank : State d → ℕ)
    (f : State d → ℂ) (ref : Port d) (mesh : ℝ) (ν : Measure (Space d)) [SFinite ν]
    (ψ : Space d → ℂ) (hψ : Measurable ψ) (k : Space d) (c : ℂ) :
    Measurable (physicalAnchorTestError (B := B) (b := b) L M K h rank f ref mesh ν ψ k c) := by
  unfold physicalAnchorTestError
  apply StronglyMeasurable.measurable
  refine MeasureTheory.StronglyMeasurable.integral_prod_right' (f :=
    fun zx : RootedSignedSample b d × Space d => ψ zx.2 *
      (physicalCellAnchor (B := B) L M K h rank f ref mesh zx.1 zx.2 - c * amplitudePlaneWave k zx.2)) ?_
  exact ((hψ.comp measurable_snd).mul
    ((measurable_physicalCellAnchor (B := B) (b := b) L M K h rank f ref mesh).sub
      (measurable_const.mul ((continuous_amplitudePlaneWave k).measurable.comp measurable_snd)))).stronglyMeasurable

/-- The multiplier is constant across the spatial pairing, even
though it is selected from the entire physical test on the sample. -/
theorem integral_physicalAnchorTestError_mul (L M K h : ℝ) (rank : State d → ℕ)
    (f : State d → ℂ) (hf : ∀ a, ‖f a‖ ≤ 1) (ref : Port d) (mesh : ℝ)
    (μ : Measure (RootedSignedSample b d)) [IsProbabilityMeasure μ]
    (ν : Measure (Space d)) [SFinite ν] (ψ : Space d → ℂ) (hψ : Measurable ψ) (hiψ : Integrable ψ ν)
    (k : Space d) (c : ℂ) (Z : RootedSignedSample b d → ℂ)
    (hZm : Measurable Z) (hZ : ∀ z, ‖Z z‖ ≤ 1) :
    (∫ z, Z z * physicalAnchorTestError (B := B) L M K h rank f ref mesh ν ψ k c z ∂μ) =
      (∫ x, ψ x * spatialAnchorExpectation (B := B) L M K h rank μ f ref mesh Z x ∂ν) -
        ((∫ z, Z z ∂μ) * c) * (∫ x, ψ x * amplitudePlaneWave k x ∂ν) := by
  let U := physicalCellAnchor (B := B) (b := b) L M K h rank f ref mesh
  let H (zx : RootedSignedSample b d × Space d) :=
    Z zx.1 * (ψ zx.2 * (U zx.1 zx.2 - c * amplitudePlaneWave k zx.2))
  have hM : Measurable H := (hZm.comp measurable_fst).mul ((hψ.comp measurable_snd).mul
    ((measurable_physicalCellAnchor (B := B) (b := b) L M K h rank f ref mesh).sub
      (measurable_const.mul ((continuous_amplitudePlaneWave k).measurable.comp measurable_snd))))
  have hU (z : RootedSignedSample b d) (x : Space d) : ‖U z x‖ ≤ 1 :=
    norm_spatialAnchorValue_le L M K h rank f ref _ hf z
  have hdom : Integrable (fun zx : RootedSignedSample b d × Space d => (1 + ‖c‖) * ‖ψ zx.2‖) (μ.prod ν) := by
    simpa only [Function.comp_apply] using
      (integrable_const (1+‖c‖) (μ := μ)).mul_prod hiψ.norm
  have hHi : Integrable H (μ.prod ν) := hdom.mono' hM.aestronglyMeasurable (Eventually.of_forall fun zx => by
    dsimp only [H]
    rw [norm_mul,norm_mul]
    have hbd : ‖U zx.1 zx.2 - c * amplitudePlaneWave k zx.2‖ ≤ 1 + ‖c‖ :=
      (norm_sub_le _ _).trans (by rw [norm_mul,norm_amplitudePlaneWave,mul_one]; exact add_le_add_left (hU _ _) _)
    calc
      _ ≤ ‖ψ zx.2‖ * (1+‖c‖) :=
        (mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hZ _)).trans
          (mul_le_mul_of_nonneg_left hbd (norm_nonneg _))
      _ = _ := mul_comm _ _)
  have hZmInt : Integrable Z μ :=
    Integrable.of_bound hZm.aestronglyMeasurable 1 (Eventually.of_forall hZ)
  have hinner (x : Space d) :
      (∫ z, H (z,x) ∂μ) = ψ x *
        (spatialAnchorExpectation (B := B) L M K h rank μ f ref mesh Z x -
          (∫ z, Z z ∂μ) * c * amplitudePlaneWave k x) := by
    have hfirst : Integrable (fun z => Z z * U z x) μ :=
      Integrable.of_bound (hZm.mul (measurable_spatialAnchorValue (B := B) L M K h rank f ref
        (fun i => ⌊x i / mesh⌋))).aestronglyMeasurable 1 (Eventually.of_forall fun z => by
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hZ z)).trans (hU z x))
    have he (z : RootedSignedSample b d) : H (z,x) =
        ψ x * (Z z * U z x - Z z * (c * amplitudePlaneWave k x)) := by dsimp [H]; ring
    simp_rw [he]
    rw [integral_const_mul,integral_sub hfirst (hZmInt.mul_const _),integral_mul_const]
    unfold spatialAnchorExpectation
    dsimp only [U,physicalCellAnchor]
    ring
  have ht₁ : Integrable (fun x => ψ x *
      spatialAnchorExpectation (B := B) L M K h rank μ f ref mesh Z x) ν :=
    hiψ.norm.mono' (hψ.mul (measurable_spatialAnchorExpectation (B := B) L M K h rank μ f ref mesh Z)).aestronglyMeasurable (Eventually.of_forall fun x => by
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _)
          (norm_spatialAnchorExpectation_le L M K h rank μ f ref mesh Z hZ hf x))
  have ht₂ : Integrable (fun x => ψ x * amplitudePlaneWave k x) ν :=
    hiψ.norm.mono' (hψ.mul (continuous_amplitudePlaneWave k).measurable).aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [norm_mul,norm_amplitudePlaneWave,mul_one])
  calc
    _ = ∫ z, (∫ x, H (z,x) ∂ν) ∂μ := by simp only [physicalAnchorTestError,H,U,integral_const_mul]
    _ = ∫ x, (∫ z, H (z,x) ∂μ) ∂ν := integral_integral_swap hHi
    _ = _ := by
      simp_rw [hinner,mul_sub]
      have hpush (x : Space d) : ψ x * ((∫ z, Z z ∂μ) * c * amplitudePlaneWave k x) =
          ((∫ z, Z z ∂μ) * c) * (ψ x * amplitudePlaneWave k x) := by ring
      simp_rw [hpush]
      rw [integral_sub ht₁ (ht₂.const_mul _),integral_const_mul]

/-- The same-subsequence identification for all bounded multipliers
forces the mean absolute physical test error to vanish. The conclusion
also applies on a restricted cube measure with the constant test. -/
theorem physicalAnchorTest_mean_tendsto_of_commonWeakLimit (L M K h p : ℝ)
    (rank : State d → ℕ) (rate : ℕ → I) (ε : ℕ → ℝ) (ref : Port d)
    (ν : Measure (Space d)) [SFinite ν]
    (ψ : Space d → ℂ) (hψ : Measurable ψ) (hiψ : Integrable ψ ν)
    (k : Space d) (c : ℂ)
    (hweak : ∀ (Z : ℕ → RootedSignedSample b d → ℂ), (∀ n, Measurable (Z n)) →
      (∀ n z, ‖Z n z‖ ≤ 1) →
      ∀ s : ℕ → ℕ, Tendsto s atTop atTop →
      ∃ (r : ℕ → ℕ) (z₀ : ℂ), StrictMono r ∧
        Tendsto (fun m => ∫ z, Z (s (r m)) z ∂rootedSignedLaw b d p (rate (s (r m)))) atTop (𝓝 z₀) ∧
        Tendsto (fun m => ∫ x, ψ x *
          spatialAnchorExpectation (B := B) L M K h rank
            (rootedSignedLaw b d p (rate (s (r m))))
            (midpointFourierPayoff k (ε (s (r m)))) ref
            (ε (s (r m)) * B) (Z (s (r m))) x ∂ν)
          atTop (𝓝 ((z₀*c) * ∫ x, ψ x * amplitudePlaneWave k x ∂ν))) :
    Tendsto (fun m => ∫ z, ‖physicalAnchorTestError (B := B) L M K h rank
      (midpointFourierPayoff k (ε m)) ref (ε m * B) ν ψ k c z‖
      ∂rootedSignedLaw b d p (rate m)) atTop (𝓝 0) := by
  let U m := physicalAnchorTestError (B := B) (b := b) L M K h rank
    (midpointFourierPayoff k (ε m)) ref (ε m * B) ν ψ k c
  let μ m := rootedSignedLaw b d p (rate m)
  let Z (m : ℕ) (z : RootedSignedSample b d) := anchorConjugatePhase (U m z)
  let A m := ∫ z, ‖U m z‖ ∂μ m
  let V := ∫ x, ψ x * amplitudePlaneWave k x ∂ν
  have hZ (m : ℕ) : Measurable (Z m) := measurable_anchorConjugatePhase.comp
    (measurable_physicalAnchorTestError L M K h rank _ ref _ ν ψ hψ k c)
  have hZn (m : ℕ) (z : RootedSignedSample b d) : ‖Z m z‖ ≤ 1 :=
    norm_anchorConjugatePhase_le _
  let : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  let : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let : ∀ m, IsProbabilityMeasure (μ m) := fun m => by unfold μ rootedSignedLaw markedCutSampleLaw; infer_instance
  have heq (m : ℕ) : (A m : ℂ) =
      (∫ x, ψ x * spatialAnchorExpectation (B := B) L M K h rank (μ m)
        (midpointFourierPayoff k (ε m)) ref (ε m * B) (Z m) x ∂ν) -
      ((∫ z, Z m z ∂μ m) * c) * V := by
    rw [← integral_physicalAnchorTestError_mul (B := B) L M K h rank _
      (fun a => (norm_midpointFourierPayoff k (ε m) a).le)
      ref _ (μ m) ν ψ hψ hiψ k c (Z m) (hZ m) (hZn m)]
    simp only [A, Z, anchorConjugatePhase_mul, U]
    exact (_root_.integral_ofReal (𝕜 := ℂ)).symm
  change Tendsto A atTop (𝓝 0)
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun m =>
    ha.trans_le (integral_nonneg fun _ => norm_nonneg _),?_⟩
  intro a ha
  by_contra hn
  have hfreq : ∃ᶠ m in atTop, a ≤ A m := by simpa only [Filter.Frequently,not_le] using hn
  obtain ⟨s,hs,hsbad⟩ := exists_seq_forall_of_frequently hfreq
  obtain ⟨r,z₀,_,hz,hsp⟩ := hweak Z hZ hZn s hs
  have hzero : Tendsto (fun m => (A (s (r m)) : ℂ)) atTop (𝓝 0) := by
    simpa only [heq,μ,V,sub_self] using hsp.sub ((hz.mul_const c).mul_const V)
  have hreal : Tendsto (fun m => A (s (r m))) atTop (𝓝 0) := by
    change Tendsto (Complex.re ∘ fun m => (A (s (r m)) : ℂ)) atTop (𝓝 ((0 : ℂ).re))
    exact (Complex.continuous_re.tendsto 0).comp hzero
  obtain ⟨m,hm⟩ := (hreal.eventually_lt_const ha).exists
  exact (not_lt_of_ge (hsbad (r m))) hm

end LorentzMirror.Homogenization
