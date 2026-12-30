import LorentzMirror.Homogenization.PhysicalFluxBlockAveraging

open MeasureTheory Filter
open scoped Classical BigOperators ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention LorentzMirror.Moments.CutVolume

variable {n b B : ℕ} [NeZero b] [NeZero B]

/-- A centered bounded physical coefficient gives zero in the
normalized anchor-weighted limit. The block is chosen using actual
signed ergodicity before the positive cut rate tends to zero. -/
theorem physicalFlux_centeredObservedAnchor_tendsto_zero {P : Type*} [Fintype P]
    (hb : 3 ≤ b) (L K M : ℕ) (h p : ℝ)
    (hcap : 2*(K : ℝ) < B) (hsize : (K : ℝ)+1 < B) (hslope : 0 < h)
    (r : ℝ≥0∞) (hr : r ≤ 1/2)
    (hw : ∀ (a : Site (n+3)) (m : ℕ), FullBoxWitnessBound a B b m p L K M h r)
    (rank : State (n+3) → ℕ) (hi : Function.Injective rank)
    (hmiss : ∀ a : State (n+3), ((gridDigitLaw b (n+3)).prod (markedEnvironmentLaw (n+3) p))
      (rootedZeroCutMiss (B := B) L M K h a) = 0)
    (hblock : LatticeBlockMeanConclusions (zeroObservedLaw b (n+3) p rank) (shiftZeroObserved (B := B)))
    (rates : ℕ → I) (ε : ℕ → ℝ) (hε : ∀ j, 0 < ε j)
    (hrate : ∀ j, (rates j : ℝ) = (ε j)^2)
    (hlim : Tendsto ε atTop (𝓝 0)) (k : Space (n+3)) (ref : Port (n+3))
    (Z : ℕ → RootedSignedSample b (n+3) → ℂ) (hZ : ∀ j, Measurable (Z j))
    (hZb : ∀ j z, ‖Z j z‖ ≤ 1)
    (probe : P → State (n+3))
    (test : RootedZeroCutSample b (n+3) → (P → Bool) → ℝ)
    (htest : Measurable (Function.uncurry test)) (C : ℝ) (hC₀ : 0 ≤ C)
    (hC : ∀ z v, ‖test z v‖ ≤ C)
    (hcenter : (∫ z, test z.1 (fun j => zeroObservedOutgoing (B := B) L M K h (probe j) z)
      ∂zeroObservedLaw b (n+3) p rank) = 0)
    (S : ℕ → Finset (Site (n+3))) (ψ : ℕ → Site (n+3) → ℂ)
    (Q V : ℝ) (hQ : 0 ≤ Q) (hV : 0 ≤ V)
    (hS : ∀ j, (ε j)^(n+3) * (S j).card ≤ V)
    (hψ : ∀ j q, q ∉ S j → ψ j q = 0)
    (hψb : ∀ j q, ‖ψ j q‖ ≤ Q)
    (R : Site (n+3) → ℝ) (hR : ∀ v, 0 ≤ R v)
    (hψs : ∀ j v q, ‖ψ j (q-v)-ψ j q‖ ≤ R v*ε j) :
    let μ j := rootedSignedLaw b (n+3) p (rates j)
    let U j := spatialAnchorValue (B := B) L M K h rank (midpointFourierPayoff k (ε j)) ref
    let f (z : RootedSignedSample b (n+3)) := test (forgetRootedCuts z)
      (fun j => positiveObservedOutgoing (B := B) L M K h (probe j) z)
    let obs q := shiftPositiveObserved (B := B) q ∘ observePositiveSigns rank
    Tendsto (fun j => ((ε j)^ (n+3) : ℝ) •
      (∫ z, Z j z * ∑ q ∈ S j, ψ j q * U j q z * (f (obs q z) : ℂ) ∂μ j))
      atTop (𝓝 0) := by
  intro μ U f obs
  let f₀ (z : RootedZeroSignedSample b (n+3)) := test z.1 (fun j => zeroObservedOutgoing (B := B) L M K h (probe j) z)
  let ν j := positiveObservedLaw b (n+3) p (rates j) rank
  have hb' : 1 < b := by omega
  have hp (j : ℕ) : 0 < (rates j : ℝ) := by rw [hrate]; exact pow_pos (hε j) 2
  have hrate' : Tendsto (fun j => (rates j : ℝ)) atTop (𝓝 0) := by
    simpa only [hrate,zero_pow (by decide : (2:ℕ) ≠ 0)] using hlim.pow 2
  have hf : Measurable f := htest.comp (measurable_forgetRootedCuts.prodMk
    (measurable_pi_iff.mpr fun j => measurable_positiveObservedOutgoing (B := B) L M K h (probe j)))
  have hfb (z : RootedSignedSample b (n+3)) : ‖f z‖ ≤ C := hC _ _
  let F (j : ℕ) (z : RootedSignedSample b (n+3)) :=
    Z j z * ∑ q ∈ S j, ψ j q * U j q z * (f (obs q z) : ℂ)
  rw [Metric.tendsto_nhds]
  intro δ hδ
  let η := δ / (2*(V*Q+1))
  have hη : 0 < η := div_pos hδ (by positivity)
  obtain ⟨m,hm⟩ := observedDepartureBlock_eventually_near_mean (B := B) L M K h p rank hi hb' hmiss
    hblock probe rates hp hrate' test htest C hC 0 (fun _ => 0) η hη
  let T : Finset (Site (n+3)) := cellSites 0 (m+1)
  have hT : T.Nonempty := by
    refine ⟨0,mem_cellSites_iff_coordinates.mpr fun i => ?_⟩
    simp only [Pi.zero_apply,le_refl,zero_add,true_and]
    positivity
  let a := latticeMeasureAverage (shiftPositiveObserved (B := B)) T f
  have ha (j : Site (n+3)) : Measurable (obs j) := by
    exact (shiftPositiveObserved_preserves (B := B) p (rates 0) (hp 0) hb' j rank hi).measurable.comp
      (measurable_observePositiveSigns rank)
  have ham : Measurable a :=
    measurable_const.mul (Finset.measurable_sum T fun q _ => hf.comp
      (shiftPositiveObserved_preserves (B := B) p (rates 0) (hp 0) hb' q rank hi).measurable)
  let G (j : ℕ) (z : RootedSignedSample b (n+3)) :=
    Z j z * ∑ q ∈ S j, ψ j q * U j q z * (a (obs q z) : ℂ)
  obtain ⟨D,hD,hd⟩ := physicalFlux_actualAnchor_blockReplacement_le (B := B) hb L K M h p
    hcap hsize hslope r hr hw T hT C Q V hC₀ hQ hV R hR
  have hsmall : Tendsto (fun j => D * ε j) atTop (𝓝 0) := by simpa only [mul_zero] using hlim.const_mul D
  have hh : ∀ᶠ j in atTop, (∫ z, |a z| ∂ν j) < η := by
    simpa only [f,f₀,a,T,sub_zero,hcenter,abs_zero,zero_add,ν] using hm
  filter_upwards [hsmall.eventually (gt_mem_nhds (by positivity : 0 < δ/2)),hh] with j hj hblockj
  have hF (z : RootedSignedSample b (n+3)) : ‖F j z‖ ≤ (S j).card * (Q*C) := by
    have hu (q : Site (n+3)) : ‖U j q z‖ ≤ 1 :=
      norm_spatialAnchorValue_le (B := B) L M K h rank (midpointFourierPayoff k (ε j)) ref q
        (fun a => (norm_midpointFourierPayoff k (ε j) a).le) z
    rw [show F j z = Z j z * ∑ q ∈ S j, ψ j q * U j q z * (f (obs q z) : ℂ) from rfl,norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hZb j z)).trans ((norm_sum_le _ _).trans ?_)
    have hh' (q : Site (n+3)) : ‖ψ j q * U j q z * (f (obs q z) : ℂ)‖ ≤ Q*C := by
      simp only [norm_mul,Complex.norm_real]
      exact mul_le_mul ((mul_le_of_le_one_right (norm_nonneg _) (hu q)).trans (hψb j q))
        (hfb _) (norm_nonneg _) hQ
    simpa [nsmul_eq_mul] using (Finset.sum_le_sum fun q (_ : q ∈ S j) => hh' q)
  have hab (z : RootedSignedSample b (n+3)) : |a z| ≤ C := by
    unfold a latticeMeasureAverage
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ ((T.card : ℝ)⁻¹))]
    have hs : |∑ q ∈ T, f (shiftPositiveObserved (B := B) q z)| ≤
        ∑ q ∈ T, |f (shiftPositiveObserved (B := B) q z)| := by
      simpa only [Real.norm_eq_abs] using
        (norm_sum_le T (fun q => f (shiftPositiveObserved (B := B) q z)))
    refine le_trans (mul_le_mul_of_nonneg_left hs (by positivity)) ?_
    calc
      _ ≤ ((T.card : ℝ)⁻¹) * ∑ _q ∈ T, C := by
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => hfb _) (by positivity)
      _ = _ := by
        rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc,inv_mul_cancel₀
          (Nat.cast_pos.mpr (Finset.card_pos.mpr hT)).ne',one_mul]
  have hG (z : RootedSignedSample b (n+3)) : ‖G j z‖ ≤ (S j).card * (Q*C) := by
    have hu (q : Site (n+3)) : ‖U j q z‖ ≤ 1 :=
      norm_spatialAnchorValue_le (B := B) L M K h rank (midpointFourierPayoff k (ε j)) ref q
        (fun t => (norm_midpointFourierPayoff k (ε j) t).le) z
    rw [show G j z = Z j z * ∑ q ∈ S j, ψ j q * U j q z * (a (obs q z) : ℂ) from rfl,norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hZb j z)).trans ((norm_sum_le _ _).trans ?_)
    have hh' (q : Site (n+3)) : ‖ψ j q * U j q z * (a (obs q z) : ℂ)‖ ≤ Q*C := by
      simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul ((mul_le_of_le_one_right (norm_nonneg _) (hu q)).trans (hψb j q))
        (hab _) (abs_nonneg _) hQ
    simpa [nsmul_eq_mul] using (Finset.sum_le_sum fun q (_ : q ∈ S j) => hh' q)
  let _ : IsProbabilityMeasure (gridDigitLaw b (n+3)) := by unfold gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (commonSignLaw (n+3)) := by unfold commonSignLaw; infer_instance
  let _ : IsProbabilityMeasure (μ j) := by unfold μ rootedSignedLaw; infer_instance
  have hUm (q : Site (n+3)) : Measurable (U j q) :=
    measurable_spatialAnchorValue (B := B) L M K h rank (midpointFourierPayoff k (ε j)) ref q
  have hFm : Measurable (F j) := (hZ j).mul (Finset.measurable_sum (S j) fun q _ =>
    (measurable_const.mul (hUm q)).mul (Complex.continuous_ofReal.measurable.comp (hf.comp (ha q))))
  have hGm : Measurable (G j) := (hZ j).mul (Finset.measurable_sum (S j) fun q _ =>
    (measurable_const.mul (hUm q)).mul (Complex.continuous_ofReal.measurable.comp (ham.comp (ha q))))
  have hFi : Integrable (F j) (μ j) := Integrable.of_bound hFm.aestronglyMeasurable _ (Eventually.of_forall hF)
  have hGi : Integrable (G j) (μ j) := Integrable.of_bound hGm.aestronglyMeasurable _ (Eventually.of_forall hG)
  have hdiff := hd rank hi (rates j) (ε j) (hε j) (hrate j) k ref (S j) (hS j)
    (Z j) (hZ j) (hZb j) f hf hfb (ψ j) (hψ j) (hψb j) (fun v _ q => hψs j v q)
  have he : (fun z => Z j z * ((∑ q ∈ S j, ψ j q * U j q z * (a (obs q z) : ℂ)) -
      ∑ q ∈ S j, ψ j q * U j q z * (f (obs q z) : ℂ))) = G j - F j := by
    ext z
    exact mul_sub _ _ _
  simp only [he,U,obs,F,G,a,μ] at hdiff
  change (ε j)^(n+3) * ‖∫ z, G j z - F j z ∂μ j‖ ≤ D*ε j at hdiff
  rw [integral_sub hGi hFi] at hdiff
  have hg := physicalFlux_actualAnchor_block_discrepancy_le (B := B) L M K h p rank hi hb'
    (rates j) (hp j) (ε j) (hε j).le k ref (S j) T (Z j) (hZ j) (hZb j) f hf C hfb
    (ψ j) Q hQ (fun q _ => hψb j q)
  have hGsmall : (ε j)^(n+3) * ‖∫ z, G j z ∂μ j‖ ≤ (V*Q)*η :=
    hg.trans (mul_le_mul (mul_le_mul_of_nonneg_right (hS j) hQ) hblockj.le
      (integral_nonneg fun _ => abs_nonneg _) (mul_nonneg hV hQ))
  change dist (((ε j)^(n+3) : ℝ) • (∫ z, F j z ∂μ j)) 0 < δ
  rw [dist_zero_right,norm_smul,Real.norm_of_nonneg (pow_nonneg (hε j).le _)]
  have hη' : (V*Q)*η ≤ δ/2 := by
    unfold η
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (show 0 < 2*(V*Q+1) by positivity)).mpr
    nlinarith only [hδ]
  calc
    _ ≤ (ε j)^(n+3) * (‖(∫ z, G j z ∂μ j) - (∫ z, F j z ∂μ j)‖ +
        ‖∫ z, G j z ∂μ j‖) := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg (hε j).le _)
      have ht := norm_sub_le_norm_sub_add_norm_sub (∫ z, F j z ∂μ j) (∫ z, G j z ∂μ j) 0
      simp only [sub_zero] at ht
      rw [norm_sub_rev (∫ z, F j z ∂μ j) (∫ z, G j z ∂μ j)] at ht
      exact ht
    _ ≤ D*ε j + (V*Q)*η := by rw [mul_add]; exact add_le_add hdiff hGsmall
    _ < δ := by linarith

end LorentzMirror.Homogenization
