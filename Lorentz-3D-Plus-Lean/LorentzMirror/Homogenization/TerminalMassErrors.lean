import LorentzMirror.Homogenization.ContinuumTerminalMass
import LorentzMirror.Homogenization.RareRoot.TerminalPredictionSum
import LorentzMirror.Homogenization.RareRoot.SinkSourceSigns

open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical BigOperators Topology unitInterval

namespace LorentzMirror.Homogenization
open Moments Retention

noncomputable section
variable {d : ℕ}

/-- At the physical rate ε², the square-root fluctuation from any
original-law variance bounded by the expected number of sampled cuts
vanishes after the continuum mass normalization. -/
theorem terminalMass_scaled_sqrt_count_tendsto (hd : 2 < d)
    (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k) (hlim : Tendsto ε atTop (𝓝 0))
    (l u : Space d) (hlu : ∀ i, l i ≤ u i) (C : ℝ) (hC : 0 ≤ C) :
    Tendsto (fun k => (ε k)^(d-2) *
      Real.sqrt (C * (((terminalMassSites (ε k) l u).card : ℝ) * (ε k)^2))) atTop (𝓝 0) := by
  let m k := (ε k)^(d-2)
  let count k := ((terminalMassSites (ε k) l u).card : ℝ)
  have hm : Tendsto m atTop (𝓝 0) := by
    simpa [m,zero_pow (show d-2 ≠ 0 by omega)] using hlim.pow (d-2)
  have hvol := terminalMassSites_scaled_card_tendsto ε hε hlim l u hlu
  have h := ((hm.mul hvol).const_mul C).sqrt
  rw [zero_mul,mul_zero,Real.sqrt_zero] at h
  refine h.congr fun k => ?_
  change Real.sqrt (C*(m k*((ε k)^d*count k))) =
    m k * Real.sqrt (C*(count k*(ε k)^2))
  rw [← terminalMassScale_eq (ε k) hd.le]
  have hre : C*(m k*(m k*(ε k)^2*count k)) = (m k)^2*(C*(count k*(ε k)^2)) := by ring
  rw [hre,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (pow_nonneg (hε k).le _)]

/-- Pass the checked second-moment errors to their continuum L¹ scale
on the very same sequence of laws. -/
theorem terminalMass_scaled_error_L1_tendsto {Ω : Type*} [MeasurableSpace Ω]
    (μ : ℕ → Measure Ω) (hμ : ∀ k, IsProbabilityMeasure (μ k))
    (hd : 2 < d) (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k) (hlim : Tendsto ε atTop (𝓝 0))
    (l u : Space d) (hlu : ∀ i, l i ≤ u i)
    (C : ℝ) (hC : 0 ≤ C) (err : ℕ → Ω → ℂ)
    (hLp : ∀ k, MemLp (err k) 2 (μ k))
    (hsq : ∀ k, (∫ z, ‖err k z‖^2 ∂μ k) ≤
      C * (((terminalMassSites (ε k) l u).card : ℝ) * (ε k)^2)) :
    Tendsto (fun k => ∫ z, ‖((ε k)^(d-2) : ℝ) • err k z‖ ∂μ k) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (terminalMass_scaled_sqrt_count_tendsto hd ε hε hlim l u hlu C hC)
    (fun k => integral_nonneg fun _ => norm_nonneg _) ?_
  intro k
  have := hμ k
  have hv := variance_nonneg (fun z => ‖err k z‖) (μ k)
  rw [variance_eq_sub (hLp k).norm] at hv
  have hv' : 0 ≤ (∫ z, ‖err k z‖^2 ∂μ k) - (∫ z, ‖err k z‖ ∂μ k)^2 := by
    simpa only [Pi.pow_apply] using hv
  simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (hε k).le _),integral_const_mul]
  exact mul_le_mul_of_nonneg_left ((Real.le_sqrt (integral_nonneg fun _ => norm_nonneg _)
    (mul_nonneg hC (by positivity))).2 ((sub_nonneg.mp hv').trans (hsq k)))
      (pow_nonneg (hε k).le _)

/-- A common bounded multiplier preserves the vanishing terminal
error. It is allowed to depend on the entire realized signed sample. -/
theorem terminalMass_scaled_error_test_tendsto {Ω : Type*} [MeasurableSpace Ω]
    (μ : ℕ → Measure Ω) (hμ : ∀ k, IsProbabilityMeasure (μ k))
    {ε : ℕ → ℝ} (err : ℕ → Ω → ℂ) (Z : ℕ → Ω → ℂ)
    (hZ : ∀ k z, ‖Z k z‖ ≤ 1)
    (h : Tendsto (fun k => ∫ z, ‖((ε k)^(d-2) : ℝ) • err k z‖ ∂μ k) atTop (𝓝 0))
    (hI : ∀ k, Integrable (fun z => ‖((ε k)^(d-2) : ℝ) • err k z‖) (μ k)) :
    Tendsto (fun k => ∫ z, Z k z * (((ε k)^(d-2) : ℝ) • err k z) ∂μ k) atTop (𝓝 0) := by
  apply squeeze_zero_norm _ h
  intro k
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hI k) ?_)
  exact ae_of_all _ fun z => by
    change ‖Z k z * (((ε k)^(d-2) : ℝ) • err k z)‖ ≤ _
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hZ k z)

/-- The actual graph-conditional prediction error from the rooted
signed experiment vanishes, with its graph-measurable source gate and
the physical box of candidate state slots. -/
theorem rootedTerminalPrediction_embedding_L1_tendsto {b B : ℕ} [NeZero b] [NeZero B]
    (hb : 1 < b) (hd : 2 < d) (p : ℝ)
    (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k) (hle : ∀ k, ε k ≤ 1)
    (hlim : Tendsto ε atTop (𝓝 0)) (l u : Space d) (hlu : ∀ i, l i ≤ u i)
    (lineCap trailCap incompleteCap expansion : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank)
    (name : Site d ↪ State d) (f : ℕ → State d → ℂ) (hf : ∀ k a, ‖f k a‖ ≤ 1)
    (weight : ℕ → State d → RootedSignedSample b d → ℝ)
    (hw : ∀ k q, Measurable[rootedHierarchicalGraphSigma (B := B) (b := b)
      lineCap trailCap incompleteCap expansion rank] (weight k q))
    (hwB : ∀ k q s, 0 ≤ weight k q s ∧ weight k q s ≤ 1)
    (hsupport : ∀ k q s, ¬ rootedOutgoingCutSource rank q s → weight k q s = 0) :
    let rate k := quadraticTerminalCutRate (ε k) (hε k) (hle k)
    let W k := (terminalMassSites (ε k) l u).map name
    let err (k : ℕ) (s : RootedSignedSample b d) :=
      ∑ q ∈ W k, weight k q s •
        (rootedAssignedPayoff (f k) q s -
          reportedWalkMean q (f k) (rootedGraphReport (B := B)
            lineCap trailCap incompleteCap expansion rank s))
    Tendsto (fun k => ∫ z, ‖((ε k)^(d-2) : ℝ) • err k z‖
      ∂rootedSignedLaw b d p (rate k)) atTop (𝓝 0) := by
  intro rate W err
  let μ k := rootedSignedLaw b d p (rate k)
  have hμ (k : ℕ) : IsProbabilityMeasure (μ k) := by
    unfold μ rootedSignedLaw gridDigitLaw markedCutSampleLaw markedEnvironmentLaw latticeCutLaw commonSignLaw
    infer_instance
  have hLp (k : ℕ) : MemLp (err k) 2 (μ k) := by
    have := hμ k
    apply memLp_finsetSum
    intro q _
    have hG : Measurable (weight k q) :=
      (hw k q).mono (rootedHierarchicalGraphSigma_le _ _ _ _ _) le_rfl
    have hMean := (measurable_rootedGraphWalkMean (B := B) (b := b)
      lineCap trailCap incompleteCap expansion rank q (f k)).mono
      (rootedGraphSigma_le _ _ _ _ _) le_rfl
    have hM := hG.smul ((measurable_rootedAssignedPayoff (f k) q).sub hMean)
    refine MemLp.of_bound hM.aestronglyMeasurable 2 (ae_of_all _ fun s => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hwB k q s).1]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hwB k q s).2).trans ((norm_sub_le _ _).trans ?_)
    linarith [rootedAssignedPayoff_norm_le (f k) (by norm_num : (0:ℝ) ≤ 1) (hf k) q s,
      reportedWalkMean_norm_le (f k) (by norm_num : (0:ℝ) ≤ 1) (hf k) q
        (rootedGraphReport (B := B) lineCap trailCap incompleteCap expansion rank s)]
  apply terminalMass_scaled_error_L1_tendsto μ hμ hd ε hε hlim l u hlu 4 (by norm_num) err hLp
  intro k
  have hh := actualExitResidual_weighted_sum_sq_le (B := B) (b := b)
    lineCap trailCap incompleteCap expansion rank hr (W k) (f k) (hf k) hb p (rate k)
    (sq_pos_of_pos (hε k)) (weight k) (fun q _ => hw k q)
    (fun q _ => hwB k q) (fun q _ s => hsupport k q s)
  simpa only [Complex.sq_norm,err,μ,W, Finset.card_map,rate,quadraticTerminalCutRate,mul_assoc] using hh

theorem rootedTerminalPrediction_L1_tendsto {b B : ℕ} [NeZero b] [NeZero B]
    (hb : 1 < b) (hd : 2 < d) (p : ℝ)
    (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k) (hle : ∀ k, ε k ≤ 1)
    (hlim : Tendsto ε atTop (𝓝 0)) (l u : Space d) (hlu : ∀ i, l i ≤ u i)
    (lineCap trailCap incompleteCap expansion : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank)
    (port : Port d) (f : ℕ → State d → ℂ) (hf : ∀ k a, ‖f k a‖ ≤ 1)
    (weight : ℕ → State d → RootedSignedSample b d → ℝ)
    (hw : ∀ k q, Measurable[rootedHierarchicalGraphSigma (B := B) (b := b)
      lineCap trailCap incompleteCap expansion rank] (weight k q))
    (hwB : ∀ k q s, 0 ≤ weight k q s ∧ weight k q s ≤ 1)
    (hsupport : ∀ k q s, ¬ rootedOutgoingCutSource rank q s → weight k q s = 0) :
    let rate k := quadraticTerminalCutRate (ε k) (hε k) (hle k)
    let W k := (terminalMassSites (ε k) l u).map
      (⟨fun x => (x,port), fun _ _ h => congrArg Prod.fst h⟩ : Site d ↪ State d)
    let err (k : ℕ) (s : RootedSignedSample b d) :=
      ∑ q ∈ W k, weight k q s •
        (rootedAssignedPayoff (f k) q s -
          reportedWalkMean q (f k) (rootedGraphReport (B := B)
            lineCap trailCap incompleteCap expansion rank s))
    Tendsto (fun k => ∫ z, ‖((ε k)^(d-2) : ℝ) • err k z‖
      ∂rootedSignedLaw b d p (rate k)) atTop (𝓝 0) :=
  rootedTerminalPrediction_embedding_L1_tendsto hb hd p ε hε hle hlim l u hlu
    lineCap trailCap incompleteCap expansion rank hr
    ⟨fun x => (x,port), fun _ _ h => congrArg Prod.fst h⟩ f hf weight hw hwB hsupport

/-- Both of the physical sign replacements in (33), retaining the
distinct original-law residuals and their complex phase weights. -/
def terminalSignErrorAt {d : ℕ} (sink : Bool) (rank : State d → ℕ) (a : State d)
    (value : ℂ) (payoff : PhysicalBond d → ℂ) (z : DoubleSourceSample d) : ℂ :=
  if sink then sinkSourceSignResidual rank a value z
  else originalTerminalSignResidual rank a payoff z

theorem measurable_terminalSignErrorAt (sink : Bool) (rank : State d → ℕ) (a : State d)
    (value : ℂ) (payoff : PhysicalBond d → ℂ) :
    Measurable (terminalSignErrorAt sink rank a value payoff) := by
  cases sink
  · exact measurable_originalTerminalSignResidual rank a payoff
  · let f (r : PhysicalBond d) := if r = physicalBond a then value else 0
    exact (measurable_originalTerminalSignResidual rank a f).sub
      ((measurable_originalTerminalSignResidual rank a f).comp
        ((flipDoubleSourceBits_preserves (d := d) 0 0).measurable))

theorem norm_terminalSignErrorAt_le (sink : Bool) (rank : State d → ℕ)
    (a : State d) (value : ℂ) (hv : ‖value‖ ≤ 1) (payoff : PhysicalBond d → ℂ)
    (hf : ∀ t, ‖payoff t‖ ≤ 1) (z : DoubleSourceSample d) :
    ‖terminalSignErrorAt sink rank a value payoff z‖ ≤ 24 := by
  have bound (g : PhysicalBond d → ℂ) (hg : ∀ r, ‖g r‖ ≤ 1) (s : DoubleSourceSample d) :
      ‖originalTerminalSignResidual rank a g s‖ ≤ 12 := by
    unfold originalTerminalSignResidual
    split
    · exact trueExitDoubleSourceResidual_norm_le _ _ _ _ _ hg _
    · simp
  cases sink
  · exact (bound payoff hf z).trans (by norm_num)
  · let f (r : PhysicalBond d) := if r = physicalBond a then value else 0
    have hF (r : PhysicalBond d) : ‖f r‖ ≤ 1 := by unfold f; split <;> simp [hv]
    change ‖originalTerminalSignResidual rank a f z -
      originalTerminalSignResidual rank a f (flipDoubleSourceBits z)‖ ≤ 24
    exact (norm_sub_le _ _).trans (by linarith [bound f hF z,bound f hF (flipDoubleSourceBits z)])

/-- The original sink/source and double-source sign errors vanish on
the physical continuum mesh. The bound uses the actual measured
cut and shared-sign law, with no new sign sampling. -/
theorem terminalSignError_direction_L1_tendsto (hd : 2 < d) (p : ℝ) (i : Fin d) (sink : Bool)
    (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k) (hle : ∀ k, ε k ≤ 1)
    (hlim : Tendsto ε atTop (𝓝 0)) (l u : Space d) (hlu : ∀ j, l j ≤ u j)
    (rank : State d → ℕ)
    (value : ℕ → PhysicalBond d → ℂ) (hv : ∀ k r, ‖value k r‖ ≤ 1)
    (payoff : ℕ → PhysicalBond d → PhysicalBond d → ℂ) (hf : ∀ k r s, ‖payoff k r s‖ ≤ 1) :
    let rate k := quadraticTerminalCutRate (ε k) (hε k) (hle k)
    let E := terminalMassBondEmbedding i
    let W k := (terminalMassSites (ε k) l u).map E
    let a (r : PhysicalBond d) : State d := (Function.invFun E r,(i,true))
    Tendsto (fun k => ∫ z, ‖((ε k)^(d-2) : ℝ) • ∑ r ∈ W k,
        terminalSignErrorAt sink rank (a r) (value k r) (payoff k r) z‖
      ∂doubleSourceSampleLaw d p (rate k)) atTop (𝓝 0) := by
  intro rate E W a
  let μ k := doubleSourceSampleLaw d p (rate k)
  let err (k : ℕ) (z : DoubleSourceSample d) :=
    ∑ r ∈ W k, terminalSignErrorAt sink rank (a r) (value k r) (payoff k r) z
  have hμ (k : ℕ) : IsProbabilityMeasure (μ k) := by
    unfold μ doubleSourceSampleLaw cutSampleLaw latticeCutLaw commonSignLaw
    infer_instance
  have hLp (k : ℕ) : MemLp (err k) 2 (μ k) := by
    have := hμ k
    apply memLp_finsetSum
    intro r _
    exact MemLp.of_bound (measurable_terminalSignErrorAt sink rank _ _ _).aestronglyMeasurable
      24 (ae_of_all _ (norm_terminalSignErrorAt_le sink rank _ _ (hv k r) _ (hf k r)))
  apply terminalMass_scaled_error_L1_tendsto μ hμ hd ε hε hlim l u hlu 4608 (by norm_num) err hLp
  intro k
  have hr : 0 < (rate k : ℝ) := sq_pos_of_pos (hε k)
  have ha (r : PhysicalBond d) (h : r ∈ W k) : physicalBond (a r) = r := by
    obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp h
    change E (Function.invFun E (E x)) = E x
    exact congrArg E (Function.leftInverse_invFun E.injective x)
  let N := ((W k).card : ℝ) * (rate k : ℝ)
  have hN : 0 ≤ N := mul_nonneg (Nat.cast_nonneg _) hr.le
  have hproj (ℓ : ℂ →L[ℝ] ℝ) (hℓ : ∀ v, ‖ℓ v‖ ≤ ‖v‖) :
      (∫ z, (ℓ (err k z))^2 ∂μ k) ≤ 2304 * N := by
    cases sink
    · have h := originalTerminalSignResidual_window_sq_le p (rate k) hr rank (W k) a ha
        (payoff k) (hf k) ℓ hℓ
      simp only [err,terminalSignErrorAt,Bool.false_eq_true,if_false,map_sum]
      exact h.trans (mul_le_mul_of_nonneg_right (by norm_num) hN)
    · simpa only [err,terminalSignErrorAt,if_true,map_sum] using
        sinkSourceSignResidual_window_sq_le p (rate k) hr rank (W k) a ha (value k) (hv k) ℓ hℓ
  have hRe := hproj Complex.reCLM (fun z => by simpa [Real.norm_eq_abs] using Complex.abs_re_le_norm z)
  have hIm := hproj Complex.imCLM (fun z => by simpa [Real.norm_eq_abs] using Complex.abs_im_le_norm z)
  have hRe₂ : Integrable (fun z => ((err k z).re)^2) (μ k) := by
    apply (memLp_two_iff_integrable_sq ((Complex.reCLM.continuous.measurable.comp
      (Finset.measurable_sum _ fun r _ => measurable_terminalSignErrorAt sink rank _ _ _)).aestronglyMeasurable)).1
    exact (hLp k).re
  have hIm₂ : Integrable (fun z => ((err k z).im)^2) (μ k) := by
    apply (memLp_two_iff_integrable_sq ((Complex.imCLM.continuous.measurable.comp
      (Finset.measurable_sum _ fun r _ => measurable_terminalSignErrorAt sink rank _ _ _)).aestronglyMeasurable)).1
    exact (hLp k).im
  change (∫ z, ‖err k z‖^2 ∂μ k) ≤ _
  simp_rw [Complex.sq_norm,Complex.normSq_apply,← sq]
  rw [integral_add hRe₂ hIm₂]
  have hh := add_le_add hRe hIm
  change (∫ z, (err k z).re^2 ∂μ k)+(∫ z, (err k z).im^2 ∂μ k) ≤ _ at hh
  have hN' : N = ((terminalMassSites (ε k) l u).card : ℝ) * (ε k)^2 := by
    simp [N,W,rate,quadraticTerminalCutRate]
  rw [← hN',← mul_assoc]
  linarith only [hh]

end
end LorentzMirror.Homogenization
