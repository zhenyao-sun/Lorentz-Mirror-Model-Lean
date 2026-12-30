import LorentzMirror.Homogenization.SpatialCappedAnchorErrorTest
import LorentzMirror.Homogenization.SpatialCappedLimit
import LorentzMirror.Homogenization.SpatialUncappedZeroSlope
import LorentzMirror.Homogenization.SpatialWeakBackwardSlope

open Filter MeasureTheory Set
open scoped Classical ENNReal NNReal Topology unitInterval BigOperators

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b B : ℕ} [NeZero b] [NeZero B]

set_option maxHeartbeats 1000000 in
/-- The physical normalized slope identity on the common weak
subsequence. The left side uses the genuine zero-law anchor difference
divided by the elementary width. The right side is the spatial
distributional derivative of the scalar limit in the same mode. -/
theorem spatial_normalizedAnchorSlope_eq {n : ℕ} (hb : 3 ≤ b)
    (L K M : ℕ) (h p : ℝ) (hcap : 2*(K : ℝ) < B) (hsize : (K : ℝ)+1 < B) (hpos : 0 < h)
    (rank : State (n+3) → ℕ) (hr : Function.Injective rank)
    (hmiss : ∀ a : State (n+3), ((gridDigitLaw b (n+3)).prod (markedEnvironmentLaw (n+3) p))
      (rootedZeroCutMiss (B := B) L M K h a) = 0)
    (ρ : ℝ≥0∞) (hρ : ρ ≤ 1/2)
    (witness : ∀ (anchor : Site (n+3)) (top : ℕ), FullBoxWitnessBound anchor B b top p L K M h ρ)
    (E : ℕ → Set (RootedZeroSignedSample b (n+3))) (S : ℕ → Finset (State (n+3)))
    (D : ∀ j, DeparturePartition b (n+3) (S j) (Fin j → Bool))
    (hinclude : cappedAnchorWordCylinders (B := B) L M K h ⊆ Set.range E)
    (hflag : ∀ a : State (n+3), ∃ j : ℕ, E j = {z : RootedZeroSignedSample b (n+3) | z.2 a = true})
    (hzero : ∀ j (z : RootedZeroSignedSample b (n+3)) (l : Fin j),
      (D j).zero (B := B) L M K h z l = decide (zeroDepartureView (B := B) L M K h z ∈ E l))
    (hplus : ∀ j (z : RootedSignedSample b (n+3)) (l : Fin j),
      (D j).positive (B := B) L M K h z l =
        decide ((forgetRootedCuts z, fun a => positiveObservedOutgoing (B := B) L M K h a z) ∈ E l))
    (rates : ℕ → I) (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (hrate : ∀ n, (rates n : ℝ) = (ε n)^2) (hlim : Tendsto ε atTop (𝓝 0))
    (r m : ℕ → ℕ) (hr' : StrictMono r) (hm : StrictMono m)
    (hnull : Tendsto (fun n => (D (m n)).discardedMass (B := B) L M K h rank p (rates (r n)))
      atTop (𝓝 0))
    (V : Set (Space (n+3))) (hV : MeasurableSet V) (hVfin : volume V ≠ ⊤)
    (k : Space (n+3)) (ref : Port (n+3)) (i : Fin (n+3))
    (Z : ℕ → RootedSignedSample b (n+3) → ℂ) (hZ : ∀ n, Measurable (Z n)) (hZb : ∀ n z, ‖Z n z‖ ≤ 1)
    (ψ Dψ : Space (n+3) → ℂ) {C : ℝ≥0} (hψ : LipschitzWith C ψ)
    (Mψ MD : ℝ) (hψb : ∀ x, ‖ψ x‖ ≤ Mψ) (hDψ : Measurable Dψ) (hDψb : ∀ x, ‖Dψ x‖ ≤ MD)
    (hderiv : ∀ x, HasDerivAt (fun t : ℝ => ψ (x - t • realSite (Port.displacement (i,true)))) (Dψ x) 0)
    (hs : ∀ x ∉ V, ψ x = 0)
    (hss : ∀ n x, x ∉ V → ψ (x - (ε (r n) * (B : ℝ)) • realSite (Port.displacement (i,true))) = 0) :
    let τ := (volume : Measure (Space (n+3))).restrict V
    let μ₀ := zeroObservedLaw b (n+3) p rank
    let μ := τ.prod μ₀
    let U j := spatialAnchorExpectation (B := B) L M K h rank (rootedSignedLaw b (n+3) p (rates (r j)))
      (midpointFourierPayoff k (ε (r j))) ref (ε (r j) * B) (Z (r j))
    let W a j := normalizedDepartureSlotField (B := B) (D (m j)) L M K h rank p
      (rates (r j)) (ε (r j)) k a (Z (r j))
    ∀ (u : Lp ℂ 2 τ) (w : PhysicalDart (n+3) → Lp ℂ 2 μ)
      (F : (Space (n+3) × RootedZeroSignedSample b (n+3)) → Site (n+3) → ℂ),
      (∀ g : Lp ℂ 2 τ, Tendsto (fun j => ∫ x, star (U j x) * g x ∂τ) atTop (𝓝 (inner ℂ u g))) →
      (∀ a (g : Lp ℂ 2 μ), Tendsto (fun j => ∫ v, star (W a j v) * g v ∂μ) atTop (𝓝 (inner ℂ (w a) g))) →
      (∀ᵐ v ∂μ, ∀ s t, zeroOutgoing (B := B) L M K h s v.2 →
        observedZeroEndpoint (B := B) L M K h s v.2 = some (.inl t) →
        w (.inl s) v = F v t.1 - F v s.1) →
      let Δ v := F v (zeroObservedAnchorSite (B := B) L M K h (Port.displacement (i,true)) v.2) -
        F v (zeroObservedAnchorSite (B := B) L M K h 0 v.2)
      Integrable Δ μ →
        (∫ v, ψ v.1 * star (Δ v / (B : ℂ)) ∂μ) = ∫ x, Dψ x * star (u x) ∂τ := by
  intro τ μ₀ μ U W u w F hu hw hF Δ hΔ
  let _ : IsFiniteMeasure τ := isFiniteMeasure_restrict.mpr hVfin
  let _ (j : ℕ) : IsProbabilityMeasure (rootedSignedLaw b (n+3) p (rates (r j))) := by
    unfold rootedSignedLaw gridDigitLaw commonSignLaw
    infer_instance
  have hb' : 1 < b := by omega
  let dir := realSite (Port.displacement (i,true))
  let e (j : ℕ) := ε (r j)
  have he (j : ℕ) : 0 < e j := hε _
  have he' : Tendsto e atTop (𝓝 0) := hlim.comp hr'.tendsto_atTop
  have hU (j : ℕ) : Measurable (U j) :=
    measurable_spatialAnchorExpectation (B := B) L M K h rank _ _ ref _ _
  have hUb (j : ℕ) (x : Space (n+3)) : ‖U j x‖ ≤ 1 :=
    norm_spatialAnchorExpectation_le (B := B) L M K h rank _ _ ref _ _ (hZb _) (fun a => (norm_midpointFourierPayoff _ _ a).le) _
  let N (j : ℕ) (x : Space (n+3)) := (U j (x + (e j * (B : ℝ)) • dir) - U j x) / (e j : ℂ)
  let A (J j : ℕ) (x : Space (n+3)) := ∫ z, Z (r j) z * exposedCappedAnchorIntegral (B := B) L M K h rank
    (midpointFourierPayoff k (e j)) (e j) (fun l => ⌊x l / (e j * B)⌋) i J z ∂rootedSignedLaw b (n+3) p (rates (r j))
  let L₀ (j : ℕ) := ∫ x, ψ x * star (N j x) ∂τ
  let Lcap (J j : ℕ) := ∫ x, ψ x * star (A J j x) ∂τ
  let Lzero (J : ℕ) := ∫ v, ψ v.1 * star (cappedZeroAnchorIntegral (B := B) L M K h i J (fun a => w (.inl a) v) v.2) ∂μ
  have hcaplim (J : ℕ) : Tendsto (Lcap J) atTop (𝓝 (Lzero J)) := by
    have hstep := exposedCappedAnchorIntegral_tested_limit (B := B) L M K h E S D hinclude hflag hzero hplus rank hr hb'
      p rates ε hε hrate r m hm hnull τ k Z hZ hZb i J w hw ψ hψ.continuous.measurable Mψ hψb
    have hz := cappedZeroAnchorIntegral_tested_eq_finite_sum (B := B) L M K h p rank i J τ ψ hψ.continuous.measurable Mψ hψb w
    dsimp only at hstep hz
    unfold Lzero
    rw [hz]
    exact hstep
  have hzeroLim : Tendsto Lzero atTop (𝓝 (∫ v, ψ v.1 * star (Δ v) ∂μ)) :=
    spatialZeroObserved_cappedAnchorIntegral_tendsto (B := B) hb L K M h p hcap hsize hpos rank hr hmiss ρ hρ
      witness i τ ψ hψ.continuous.measurable Mψ hψb F w hF hΔ
  let tail (J : ℕ) := ∑' l, neighborAnchorHeightBudget (B := B) (b := b) (0 : Site (n+3)) ρ (J+l)
  let T (J : ℕ) := ((anchorWindowSites B (0 : Site (n+3)) (2*b^J)).card : ℝ≥0∞)
  let cost (J : ℕ) := 2*T J*(n+3 : ℕ) + 4*(T J)^2*(n+3 : ℕ)
  have htlim : Tendsto tail atTop (𝓝 0) := neighborAnchorHeightBudget_tail_tendsto_zero (B := B) (b := b) _ _ hρ
  have htailfin (J : ℕ) : tail J ≠ ⊤ := ne_top_of_le_ne_top
    (neighborAnchorHeightBudget_tsum_lt_top (B := B) (b := b) (0 : Site (n+3)) ρ hρ).ne
    (ENNReal.tsum_comp_le_tsum_of_injective (fun _ _ hh => Nat.add_left_cancel hh) _)
  have hcostfin (J : ℕ) : cost J ≠ ⊤ := by unfold cost T; finiteness
  have herr (J j : ℕ) (x : Space (n+3)) : ‖N j x - A J j x‖ ≤ (tail J).toReal + (cost J).toReal * e j := by
    have hh := spatialAnchorExpectation_capped_error_le (B := B) hb L K M h p hcap hsize hpos
      rank hr (rates (r j)) (e j) (he j) (hrate (r j)) k ref i J ρ hρ witness (Z (r j)) (hZ _) (hZb _) x
    change ENNReal.ofReal ‖N j x - A J j x‖ ≤ tail J + cost J * ENNReal.ofReal (e j) at hh
    have ht : tail J + cost J * ENNReal.ofReal (e j) ≠ ⊤ := ENNReal.add_ne_top.mpr
      ⟨htailfin J,ENNReal.mul_ne_top (hcostfin J) ENNReal.ofReal_ne_top⟩
    have hreal := ENNReal.toReal_mono ht hh
    rwa [ENNReal.toReal_ofReal (norm_nonneg _),ENNReal.toReal_add (htailfin J)
      (ENNReal.mul_ne_top (hcostfin J) ENNReal.ofReal_ne_top),ENNReal.toReal_mul,ENNReal.toReal_ofReal (he j).le] at hreal
  have hNmeas (j : ℕ) : Measurable (N j) :=
    (((hU j).comp (measurable_id.add_const _)).sub (hU j)).div_const _
  have hAmeas (J j : ℕ) : Measurable (A J j) := by
    let G (q : Site (n+3)) := ∫ z, Z (r j) z * exposedCappedAnchorIntegral (B := B) L M K h rank
      (midpointFourierPayoff k (e j)) (e j) q i J z ∂rootedSignedLaw b (n+3) p (rates (r j))
    exact (measurable_of_countable G).comp (measurable_pi_iff.mpr fun l => Int.measurable_floor.comp
      (((measurable_pi_apply l).comp (WithLp.measurable_ofLp 2 (Fin (n+3) → ℝ))).div_const _))
  have hNb (j : ℕ) (x : Space (n+3)) : ‖N j x‖ ≤ 2 / e j := by
    unfold N
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (he j).le]
    exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (by linarith [hUb j x,hUb j (x + (e j * ↑B) • dir)])) (he j).le
  have hI (g : Space (n+3) → ℂ) (hg : Measurable g) (M : ℝ) (hbnd : ∀ x, ‖g x‖ ≤ M) :
      Integrable (fun x => ψ x * star (g x)) τ := by
    apply Integrable.of_bound (hψ.continuous.measurable.mul (Complex.continuous_conj.measurable.comp hg)).aestronglyMeasurable (Mψ*M)
    exact Eventually.of_forall fun x => by
      change ‖ψ x * star (g x)‖ ≤ _
      rw [norm_mul,norm_star]
      exact mul_le_mul (hψb x) (hbnd x) (norm_nonneg _) ((norm_nonneg _).trans (hψb x))
  let fac := Mψ * τ.real univ
  have hbound (J j : ℕ) : ‖L₀ j - Lcap J j‖ ≤ fac * (tail J).toReal + (fac * (cost J).toReal) * e j := by
    have hAb (x : Space (n+3)) : ‖A J j x‖ ≤ (tail J).toReal + (cost J).toReal * e j + 2/e j := by
      have hh := norm_add_le (A J j x - N j x) (N j x)
      rw [sub_add_cancel,norm_sub_rev] at hh
      exact hh.trans (add_le_add (herr J j x) (hNb j x))
    unfold L₀ Lcap
    rw [← integral_sub (hI _ (hNmeas j) _ (hNb j)) (hI _ (hAmeas J j) _ hAb)]
    refine (norm_integral_le_of_norm_le_const (C := Mψ * ((tail J).toReal + (cost J).toReal * e j)) ?_).trans_eq ?_
    · exact Eventually.of_forall fun x => by
        rw [← mul_sub,← star_sub,norm_mul,norm_star]
        exact mul_le_mul (hψb x) (herr J j x) (norm_nonneg _) ((norm_nonneg _).trans (hψb x))
    · unfold fac
      ring
  have htailReal : Tendsto (fun J => fac * (tail J).toReal) atTop (𝓝 0) := by
    simpa only [ENNReal.toReal_zero,mul_zero,Function.comp_apply] using
      ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htlim).const_mul fac
  have hL := spatial_tendsto_of_cappedLimits L₀ Lcap Lzero _ _ _ e htailReal he'
    (fun J => Eventually.of_forall (hbound J)) hcaplim hzeroLim
  let eB (j : ℕ) := e j * (B : ℝ)
  have heB (j : ℕ) : 0 < eB j := mul_pos (he j) (by exact_mod_cast NeZero.pos B)
  have heBlim : Tendsto eB atTop (𝓝 0) := by simpa only [zero_mul] using he'.mul_const (B : ℝ)
  have hDiff := spatialWeakBackwardSlope_tendsto V hV hVfin U hU hUb ψ Dψ hψ Mψ MD hψb hDψ hDψb
    dir eB heB heBlim hderiv hs hss u hu
  have hscaled : Tendsto (fun j => L₀ j / (B : ℂ)) atTop (𝓝 (∫ x, Dψ x * star (u x) ∂τ)) := by
    refine hDiff.congr fun j => ?_
    unfold L₀
    rw [← integral_div]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      symm
      change ψ x * star (N j x) / (B : ℂ) = ψ x *
        ((star (U j (x + eB j • dir)) - star (U j x)) / (eB j : ℂ))
      have hstar : star (e j : ℂ) = (e j : ℂ) := by simp
      simp only [N,eB,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.star_def,map_div₀,map_sub,Complex.conj_ofReal]
      ring
  have hh := tendsto_nhds_unique (hL.div_const (B : ℂ)) hscaled
  rw [← integral_div] at hh
  refine Eq.trans ?_ hh
  apply integral_congr_ae
  exact Eventually.of_forall fun v => by
    change ψ v.1 * star (Δ v / (B : ℂ)) = ψ v.1 * star (Δ v) / (B : ℂ)
    simp only [Complex.star_def,map_div₀,map_natCast]
    ring

end LorentzMirror.Homogenization
