import LorentzMirror.Homogenization.RareRoot.TerminalPredictionCovariance
import LorentzMirror.Homogenization.RareRoot.RootedProjection

open MeasureTheory Set
open scoped Classical ENNReal unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments

variable {d b B : ℕ} [NeZero b] [NeZero B]

/-- The physical root cut keeps its original Bernoulli marginal on
the signed marked experiment. -/
theorem rootedSignedCut_mass_real (p : ℝ) (rate : I) (a : State d) :
    (rootedSignedLaw b d p rate).real {s | sampleCut s.1 (physicalBond a) = true} = (rate : ℝ) := by
  let K : Set (PhysicalBond d → Bool) := {c | c (physicalBond a) = true}
  have hK : MeasurableSet K := (measurable_pi_apply (physicalBond a) :
    Measurable fun c : PhysicalBond d → Bool => c (physicalBond a)) (measurableSet_singleton true)
  let F : Set (DoubleSourceSample d) := (univ ×ˢ K) ×ˢ univ
  have hF : MeasurableSet F := (MeasurableSet.univ.prod hK).prod MeasurableSet.univ
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  have hEq : {s : RootedSignedSample b d | sampleCut s.1 (physicalBond a) = true} =
      rootedDoubleSourceProjection ⁻¹' F := by
    ext s
    simp [F,K,rootedDoubleSourceProjection]
  rw [hEq,Measure.real,(rootedDoubleSourceProjection_preserves (b := b) p rate).measure_preimage
    hF.nullMeasurableSet]
  simp only [F,doubleSourceSampleLaw,Measure.prod_prod,measure_univ,mul_one,cutSampleLaw,one_mul]
  rw [show latticeCutLaw d rate K = ENNReal.ofReal (rate : ℝ) from latticeCutLaw_root a rate]
  exact ENNReal.toReal_ofReal rate.property.1

set_option maxHeartbeats 700000 in
/-- The actual graph-prediction replacement over a finite window has
an original-law second moment proportional to the expected number of
cut terminal slots. Weights are nonnegative, bounded and graph-measurable. -/
theorem actualExitResidual_weighted_sum_sq_le
    (lineCap trailCap incompleteCap expansion : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (W : Finset (State d))
    (f : State d → ℂ) (hf : ∀ q, ‖f q‖ ≤ 1)
    (hb : 1 < b) (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ)) :
    let H := rootedHierarchicalGraphSigma (B := B) (b := b) lineCap trailCap incompleteCap expansion rank
    let u (q : State d) (s : RootedSignedSample b d) := reportedWalkMean q f
      (rootedGraphReport (B := B) lineCap trailCap incompleteCap expansion rank s)
    let Y (q : State d) := rootedAssignedPayoff (b := b) f q
    ∀ weight : State d → RootedSignedSample b d → ℝ,
      (∀ q ∈ W, Measurable[H] (weight q)) →
      (∀ q ∈ W, ∀ s, 0 ≤ weight q s ∧ weight q s ≤ 1) →
      (∀ q ∈ W, ∀ s, ¬ rootedOutgoingCutSource rank q s → weight q s = 0) →
      (∫ s, Complex.normSq (∑ q ∈ W, weight q s • (Y q s-u q s))
        ∂rootedSignedLaw b d p rate) ≤ 4 * (W.card : ℝ) * (rate : ℝ) := by
  intro H u Y weight hw hwB hsupport
  letI : MeasurableSpace (RootedSignedSample b d) := Prod.instMeasurableSpace
  let ν := rootedSignedLaw b d p rate
  let _ : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let _ : IsProbabilityMeasure ν := by unfold ν rootedSignedLaw; infer_instance
  have hH : H ≤ (inferInstance : MeasurableSpace (RootedSignedSample b d)) :=
    rootedHierarchicalGraphSigma_le (B := B) (b := b) lineCap trailCap incompleteCap expansion rank
  let U (q : State d) (s : RootedSignedSample b d) := Y q s - u q s
  let Z (q : State d) (s : RootedSignedSample b d) := weight q s • U q s
  have hU (q : State d) : Measurable (U q) :=
    (measurable_rootedAssignedPayoff f q).sub
      ((measurable_rootedGraphWalkMean (B := B) (b := b) lineCap trailCap incompleteCap expansion
        rank q f).mono (rootedGraphSigma_le _ _ _ _ _) le_rfl)
  have hN (q : State d) (s : RootedSignedSample b d) : ‖U q s‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by
      linarith [rootedAssignedPayoff_norm_le f (by norm_num : (0:ℝ) ≤ 1) hf q s,
        reportedWalkMean_norm_le f (by norm_num : (0:ℝ) ≤ 1) hf q
          (rootedGraphReport (B := B) lineCap trailCap incompleteCap expansion rank s)])
  have hLpU (q : State d) : MemLp (U q) 2 ν :=
    MemLp.of_bound (hU q).aestronglyMeasurable 2 (ae_of_all _ (hN q))
  have hZN (q) (hq : q ∈ W) (s) : ‖Z q s‖ ≤ 2 := by
    rw [show Z q s = weight q s • U q s from rfl,norm_smul,Real.norm_eq_abs,abs_of_nonneg (hwB q hq s).1]
    exact (mul_le_mul (hwB q hq s).2 (hN q s) (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
  have hLp (q) (hq : q ∈ W) : MemLp (Z q) 2 ν :=
    MemLp.of_bound (((hw q hq).mono hH le_rfl).smul (hU q)).aestronglyMeasurable
      2 (ae_of_all _ (hZN q hq))
  have hscale (q r : State d) (s : RootedSignedSample b d) :
      payoffPair (Z q s) (Z r s) = (weight q s * weight r s) * payoffPair (U q s) (U r s) := by
    simp [Z,payoffPair,Complex.real_smul]
    ring
  have hcross (q r : State d) (hq : q ∈ W) (hrW : r ∈ W) (hne : q ≠ r) :
      (∫ s, payoffPair (Z q s) (Z r s) ∂ν) ≤ 0 := by
    let G := {s : RootedSignedSample b d | rootedOutgoingCutSource rank r s ∧ rootedOutgoingCutSource rank q s}
    let μ := ν.restrict G
    let weightPair (s : RootedSignedSample b d) := weight q s * weight r s
    let pair (s : RootedSignedSample b d) := payoffPair (U q s) (U r s)
    have hG : MeasurableSet[H] G := by
      have hle : rootedGraphSigma (B := B) (b := b) lineCap trailCap incompleteCap expansion rank ≤ H := le_sup_right
      exact hle _ ((measurableSet_rootedOutgoingCutSource (B := B) lineCap trailCap incompleteCap expansion rank r).inter
        (measurableSet_rootedOutgoingCutSource (B := B) lineCap trailCap incompleteCap expansion rank q))
    have hG₀ := hH _ hG
    have hPP : (fun s => payoffPair (Z q s) (Z r s)) = G.indicator (fun s => weightPair s * pair s) := by
      funext s
      rw [hscale]
      by_cases h : s ∈ G
      · rw [indicator_of_mem h]
      · rw [indicator_of_notMem h]
        by_cases hr' : rootedOutgoingCutSource rank r s
        · rw [hsupport q hq s (fun hq' => h ⟨hr',hq'⟩),zero_mul,zero_mul]
        · rw [hsupport r hrW s hr',mul_zero,zero_mul]
    have hpair : Integrable pair μ :=
      integrable_payoffPair ((hLpU q).restrict (s := G)) ((hLpU r).restrict (s := G))
    have hprod : Integrable (fun s => weightPair s * pair s) μ := by
      have he : (fun s => weightPair s * pair s) = fun s => payoffPair (Z q s) (Z r s) :=
        funext fun s => (hscale q r s).symm
      rw [he]
      exact (integrable_payoffPair (hLp q hq) (hLp r hrW)).restrict
    have hmul : μ[fun s => weightPair s * pair s | H] =ᵐ[μ] fun s => weightPair s * μ[pair | H] s :=
      condExp_mul_of_stronglyMeasurable_left
        (((hw q hq).mul (hw r hrW)).stronglyMeasurable) hprod hpair
    have hcov : μ[pair | H] ≤ᵐ[μ] 0 := actualExitResidual_conditional_covariance_le
      (B := B) lineCap trailCap incompleteCap expansion rank hr r q hne.symm f
      (by norm_num) hf hb p rate hpos
    have hnonpos : μ[fun s => weightPair s * pair s | H] ≤ᵐ[μ] 0 := by
      filter_upwards [hmul,hcov] with s he hn
      rw [he]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hwB q hq s).1 (hwB r hrW s).1) hn
    rw [hPP,integral_indicator hG₀,← integral_condExp hH]
    exact integral_nonpos_of_ae hnonpos
  have hdiag (q : State d) (hq : q ∈ W) :
      (∫ s, payoffPair (Z q s) (Z q s) ∂ν) ≤ 4 * (rate : ℝ) := by
    let D := {s : RootedSignedSample b d | sampleCut s.1 (physicalBond q) = true}
    have hD : MeasurableSet D :=
      (((measurable_pi_apply (physicalBond q)).comp measurable_sampleCut).comp measurable_fst)
        (measurableSet_singleton true)
    calc
      _ ≤ ∫ s, D.indicator (fun _ => (4 : ℝ)) s ∂ν := by
        apply integral_mono (integrable_payoffPair (hLp q hq) (hLp q hq))
          ((integrable_const _).indicator hD)
        intro s
        by_cases hs : s ∈ D
        · rw [indicator_of_mem hs]
          have hn := hZN q hq s
          change (Z q s).re * (Z q s).re + (Z q s).im * (Z q s).im ≤ 4
          have he : (Z q s).re * (Z q s).re + (Z q s).im * (Z q s).im = ‖Z q s‖^2 := by
            rw [Complex.sq_norm]
            rfl
          rw [he]
          nlinarith [norm_nonneg (Z q s)]
        · have hz : Z q s = 0 := by
            change weight q s • U q s = 0
            rw [hsupport q hq s (fun h => hs h.1),zero_smul]
          simp [indicator_of_notMem hs,hz,payoffPair]
      _ = _ := by
        rw [integral_indicator hD,setIntegral_const]
        change (ν.real D) * 4 = _
        rw [show ν.real D = (rate : ℝ) from rootedSignedCut_mass_real (b := b) p rate q,mul_comm]
  have hexpand (s : RootedSignedSample b d) :
      Complex.normSq (∑ r ∈ W, Z r s) =
        ∑ r ∈ W, ∑ q ∈ W, payoffPair (Z r s) (Z q s) := by
    simp only [Complex.normSq_apply,Complex.re_sum,Complex.im_sum,payoffPair,
      Finset.sum_mul_sum,Finset.sum_add_distrib]
  change (∫ s, Complex.normSq (∑ r ∈ W, Z r s) ∂ν) ≤ _
  simp_rw [hexpand]
  rw [integral_finsetSum _ (fun r hr => integrable_finsetSum _ fun q hq =>
    integrable_payoffPair (hLp r hr) (hLp q hq))]
  calc
    _ = ∑ r ∈ W, ∑ q ∈ W, ∫ s, payoffPair (Z r s) (Z q s) ∂ν :=
      Finset.sum_congr rfl fun r hr => integral_finsetSum _
        (fun q hq => integrable_payoffPair (hLp r hr) (hLp q hq))
    _ ≤ ∑ r ∈ W, ∑ q ∈ W, if r = q then 4 * (rate : ℝ) else 0 :=
      Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun q hq => by
        by_cases h : r = q
        · subst q
          simpa using hdiag r hr
        · simpa [h] using hcross r q hr hq h
    _ = _ := by
      simp [nsmul_eq_mul,mul_left_comm]
      ring

end LorentzMirror.Homogenization
