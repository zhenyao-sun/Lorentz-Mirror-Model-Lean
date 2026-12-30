import LorentzMirror.Homogenization.RareRoot.RootedDyadicGlobal
import LorentzMirror.Homogenization.RareRoot.RootedDecoratedAnchorLimit

open LorentzMirror.Moments LorentzMirror.Retention MeasureTheory Filter
open scoped Classical ENNReal unitInterval Topology

namespace LorentzMirror.Homogenization

variable {n b B : ℕ} [NeZero b] [NeZero B]
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000

/-- On the joint law of any vanishing-rate subsequential limit, the
centered original anchor means tend to zero in (L^1). The scale
used for centering diverges but is small compared to the
inverse square root of the rate. -/
theorem rootedJointDecoration_limit_anchorMeanNorm_tendsto_zero
    (hb : 3 ≤ b) (L K M : ℕ) (h p : ℝ) (hcap : 2*(K:ℝ) < B)
    (hsize : (K:ℝ)+1 < B) (hexp : 0 < h)
    (r : PositiveRootSlot (n+3)) (hrCell : r.1 ∈ CutVolume.cellSites 0 B)
    (hθ : environmentLaw (n+3) p {ω | Nonreturning ω r.state} ≠ 0)
    (s : ℝ≥0∞) (hs : s ≤ 1/2)
    (w : ∀ (anchor : Site (n+3)) (top : ℕ), FullBoxWitnessBound anchor B b top p L K M h s)
    (rank : State (n+3) → ℕ) (hr : Function.Injective rank)
    (k : Fin (n+3) → ℝ) (eps : ℕ → ℝ) (ref : Port (n+3))
    (rates : ℕ → I) (hpos : ∀ i, 0 < (rates i : ℝ))
    (radii : ℕ → ℕ) (hdiv : Tendsto radii atTop atTop)
    (hsmall : Tendsto (fun i => Real.sqrt (rates i : ℝ) * (radii i : ℝ)) atTop (𝓝 0))
    (law : ProbabilityMeasure (RootedDecorationSpace b (n+3)))
    (hlim :
      let f (i : ℕ) := groundedFourierPayoff k (eps i)
      let μ (i : ℕ) : ProbabilityMeasure (RootedSignedSample b (n+3)) :=
        ⟨escapingSignedPalm p (rates i) r.state rank,
          escapingSignedPalm_isProbability p (rates i) (hpos i) r.state rank hθ⟩
      let center (i : ℕ) := rootedAnchorMean (B := B) L M K h rank (f i) ref 0 (radii i)
      Tendsto (fun i => (μ i).map (rootedJointDecoration (B := B) L M K h rank r.state
        (f i) (fun a => (groundedFourierPayoff_norm k (eps i) a).le)
        (center i) (norm_rootedAnchorMean_le L M K h rank (f i)
          (fun a => (groundedFourierPayoff_norm k (eps i) a).le) ref 0 (radii i)))) atTop (𝓝 law)) :
    Tendsto (fun R : ℕ => ∫⁻ z, decoratedAnchorMeanNorm (0 : Site (n+3)) R ref z ∂law.toMeasure)
      atTop (𝓝 0) := by
  let d := n+3
  let P : ℝ := (d:ℝ)*(27*B:ℝ)^d
  let exponent : ℝ := 1-(d:ℝ)/2
  let q := (2:ℝ)^exponent
  have hdim : 2 < d := by dsimp [d]; omega
  have hdim' : (2:ℝ) < d := by exact_mod_cast hdim
  have he : exponent < 0 := by dsimp [exponent]; linarith
  have hq : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) he
  have hqpos : 0 < 1-q := sub_pos.mpr hq
  let f (i : ℕ) := groundedFourierPayoff k (eps i)
  let center (i : ℕ) := rootedAnchorMean (B := B) (b := b) L M K h rank (f i) ref 0 (radii i)
  have hf (i : ℕ) (a : State d) : ‖f i a‖ ≤ 1 := (groundedFourierPayoff_norm k (eps i) a).le
  have hc (i : ℕ) (z : RootedSignedSample b d) : ‖center i z‖ ≤ 1 :=
    norm_rootedAnchorMean_le L M K h rank (f i) (hf i) ref 0 (radii i) z
  have hcm (i : ℕ) : Measurable (center i) :=
    measurable_rootedAnchorMean L M K h rank (f i) (hf i) ref 0 (radii i)
  obtain ⟨C,A,hC,hA,hdyad⟩ := escapingSignedPalm_anchorMean_dyadic_compare hb L K M h p
    hcap hsize hexp r hrCell hθ s hs w 1
  let cutError (J : ℝ) : ℝ := 4*P/J+8*P/J^2
  have htemp (R : ℕ) (hR : 0 < R) (J : ℝ) (hJ : 2 ≤ J) (hJC : 2*P ≤ J) :
      (∫⁻ z, decoratedAnchorMeanNorm (0 : Site d) R ref z ∂law.toMeasure) ≤
        ENNReal.ofReal (C * Real.sqrt J * ((R:ℝ)^exponent/(1-q))) +
          2 * (ENNReal.ofReal (A/(R:ℝ)) + ENNReal.ofReal (cutError J)) := by
    let u : ℝ := C * Real.sqrt J
    let v : ℝ := (R:ℝ)^exponent/(1-q)
    let tail : ℝ≥0∞ := 2 * (ENNReal.ofReal (A/(R:ℝ)) + ENNReal.ofReal (cutError J))
    let bound (i : ℕ) := ENNReal.ofReal (u * (v + 2*(Real.sqrt (rates i:ℝ)*(radii i:ℝ)))) + tail
    have hbound : Tendsto bound atTop (𝓝 (ENNReal.ofReal (u*v) + tail)) := by
      have hcore := ((hsmall.const_mul 2).const_add v).const_mul u
      have hlin := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hcore
      simpa only [Function.comp_apply,mul_zero,add_zero] using hlin.add
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => tail) atTop (𝓝 tail))
    apply rootedJointDecoration_limit_anchorMean_le p rank r.state hθ L M K h rates hpos
      f hf center hc hcm law hlim 0 R ref bound _ hbound
    filter_upwards [((tendsto_atTop.1 hdiv) R)] with i hi
    obtain ⟨N,hupper,hprev,hsize⟩ := exists_dyadic_cover R (radii i) hR hi
    have hh := hdyad (rates i) (hpos i) rank hr k (eps i) ref R (radii i) N hR hi hupper hprev J hJ hJC
    have hcst : Real.sqrt (rates i:ℝ) * ((R*2^N:ℕ):ℝ) ≤
        2*(Real.sqrt (rates i:ℝ)*(radii i:ℝ)) := by
      have hx : ((R*2^N:ℕ):ℝ) ≤ 2*(radii i:ℝ) := by exact_mod_cast hsize
      exact (mul_le_mul_of_nonneg_left hx (Real.sqrt_nonneg _)).trans_eq (by ring)
    simp only [center,f]
    simp_rw [norm_sub_rev (rootedAnchorMean (B := B) L M K h rank
      (groundedFourierPayoff k (eps i)) ref 0 R _) ]
    refine hh.trans (add_le_add ?_ ?_)
    · apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hcst) (by positivity)
    · simp [tail,cutError,P,d]
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  have hcuts : Tendsto cutError atTop (𝓝 0) := by
    have hinv : Tendsto (fun J : ℝ => J⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have h₁ : Tendsto (fun J : ℝ => 4*P/J) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv,mul_zero] using hinv.const_mul (4*P)
    have h₂ : Tendsto (fun J : ℝ => 8*P/J^2) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv,inv_pow,zero_pow (by norm_num : (2:ℕ) ≠ 0),mul_zero]
        using (hinv.pow 2).const_mul (8*P)
    simpa only [cutError,add_zero] using h₁.add h₂
  have hcENN : Tendsto (fun J : ℝ => 2 * ENNReal.ofReal (cutError J)) atTop (𝓝 0) := by
    have hcore := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hcuts
    have he' : Tendsto (fun z : ℝ≥0∞ => 2*z) (𝓝 (ENNReal.ofReal 0)) (𝓝 (2*ENNReal.ofReal 0)) :=
      (ENNReal.continuous_const_mul (a := 2) (by norm_num)).continuousAt.tendsto
    simpa only [Function.comp_def,ENNReal.ofReal_zero,mul_zero] using he'.comp hcore
  obtain ⟨J,hcut,hJ⟩ := ((hcENN.eventually_lt_const hδ).and
    (eventually_ge_atTop (max 2 (2*P)))).exists
  have hJ₂ : 2 ≤ J := (le_max_left _ _).trans hJ
  have hJP : 2*P ≤ J := (le_max_right _ _).trans hJ
  let T (R : ℕ) := ENNReal.ofReal (C*Real.sqrt J*((R:ℝ)^exponent/(1-q))) +
    2*(ENNReal.ofReal (A/(R:ℝ)) + ENNReal.ofReal (cutError J))
  have hcast : Tendsto (fun R : ℕ => (R:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hRdec : Tendsto (fun R : ℕ => (R:ℝ)^exponent) atTop (𝓝 0) := by
    simpa only [neg_neg,Function.comp_def] using (tendsto_rpow_neg_atTop (neg_pos.mpr he)).comp hcast
  have hsmallR : Tendsto (fun R : ℕ => C*Real.sqrt J*((R:ℝ)^exponent/(1-q))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,zero_div,mul_zero] using (hRdec.div_const (1-q)).const_mul (C*Real.sqrt J)
  have hsmallA : Tendsto (fun R : ℕ => A/(R:ℝ)) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat A
  have hd₁ := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsmallR
  have hd₂ := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsmallA
  have hT : Tendsto T atTop (𝓝 (2*ENNReal.ofReal (cutError J))) := by
    have h₃ := (ENNReal.continuous_const_mul (a := 2) (by norm_num)).continuousAt.tendsto.comp
      (hd₂.add (tendsto_const_nhds : Tendsto (fun _ : ℕ => ENNReal.ofReal (cutError J)) atTop
        (𝓝 (ENNReal.ofReal (cutError J)))))
    simpa only [T,Function.comp_apply,ENNReal.ofReal_zero,zero_add] using hd₁.add h₃
  filter_upwards [hT.eventually_lt_const hcut, eventually_ge_atTop (1:ℕ)] with R hR hRp
  exact (htemp R (by omega) J hJ₂ hJP).trans hR.le

end LorentzMirror.Homogenization
