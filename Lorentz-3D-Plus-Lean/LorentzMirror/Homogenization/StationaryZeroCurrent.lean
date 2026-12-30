import LorentzMirror.Homogenization.SourceRootedCurrent
import LorentzMirror.Homogenization.ZeroObservedStationarity
import LorentzMirror.Homogenization.ZeroCurrentTranslation

open Filter MeasureTheory
open scoped Classical BigOperators ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b d B : ℕ} [NeZero b] [NeZero B]

noncomputable def observedZeroPolynomial (L M K slope : ℝ) (a : State d) (i : Fin d)
    (N : ℕ) (coeff : ℕ → ℝ) : RootedZeroSignedSample b d → ℝ :=
  rootedZeroReadWindow (B := B) L M K slope Prod.snd false a i N coeff

theorem measurable_observedZeroPolynomial (L M K slope : ℝ) (a : State d) (i : Fin d)
    (N : ℕ) (coeff : ℕ → ℝ) :
    Measurable (observedZeroPolynomial (B := B) (b := b) L M K slope a i N coeff) :=
  measurable_rootedZeroReadWindow (B := B) L M K slope Prod.snd
    (fun q => (measurable_pi_apply q).comp measurable_snd) false a i N coeff

theorem ae_observedZeroPolynomial_translate (L M K slope : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (p : ℝ) (hb : 1 < b)
    (q : Site d) (a : State d) (i : Fin d) (N : ℕ) (coeff : ℕ → ℝ) :
    ∀ᵐ z ∂zeroObservedLaw b d p rank,
      observedZeroPolynomial (B := B) L M K slope a i N coeff (shiftZeroObserved (B := B) q z) =
      observedZeroPolynomial (B := B) L M K slope (shiftState (cellOffset B q) a) i N coeff z := by
  let μ := (gridDigitLaw b d).prod (markedEnvironmentLaw d p)
  let ν := zeroObservedLaw b d p rank
  have hfst : MeasurePreserving (Prod.fst : RootedZeroSignedSample b d → RootedZeroCutSample b d) ν μ := by
    let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
    change MeasurePreserving _ ((rootedZeroSignedLaw b d p).map (observeZeroSigns rank)) μ
    refine ⟨measurable_fst,?_⟩
    rw [Measure.map_map measurable_fst (measurable_observeZeroSigns rank hr)]
    exact (measurePreserving_fst (μ := μ) (ν := commonSignLaw d)).map_eq
  filter_upwards [hfst.quasiMeasurePreserving.ae
    (ae_zeroSampleCore_translate (B := B) L M K slope p hb)] with z hz
  let x := cellOffset B q
  let ω : Environment d := fun y => (z.1.2 y).2
  let K₀ := zeroSampleCore (B := B) L M K slope z.1
  have hcore : zeroSampleCore (B := B) L M K slope (translateZeroGeometry (B := B) q z.1) =
      (x + ·) ⁻¹' K₀ := Set.ext (hz q)
  change zeroPolynomialCurrent (translate x ω)
      (zeroSampleCore (B := B) L M K slope (translateZeroGeometry (B := B) q z.1))
      (z.2 ∘ shiftState x) a i N coeff =
    zeroPolynomialCurrent ω K₀ z.2 (shiftState x a) i N coeff
  rw [hcore]
  exact zeroPolynomialCurrent_cellTranslate ω K₀ x z.2 a i N coeff

/-- On the stationary law of realized physical directions, the
source-scale current has the whole-cell translation covariance in
(L²), and its pullback is the same current on the original sign
tape. One window sequence is used at all sites and coordinates. -/
theorem stationaryZeroCurrent_of_rooted_limit (L M K slope : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (p : ℝ) (hb : 1 < b)
    (order : ℕ → ℕ) (coeff : ℕ → ℕ → ℝ) (clip : ℕ → ℝ) (hclip : ∀ n, 0 ≤ clip n)
    (J : State d → Fin d → Lp ℝ 2 (rootedZeroSignedLaw b d p))
    (hJ : ∀ a i, Tendsto (fun n => eLpNorm ((clipIncidenceCurrent (clip n) ∘
      rootedZeroPolynomialAt (B := B) L M K slope rank a i (order n) (coeff n)) -
      (J a i : _ → ℝ)) 2 (rootedZeroSignedLaw b d p)) atTop (𝓝 0)) :
    ∃ H : State d → Fin d → Lp ℝ 2 (zeroObservedLaw b d p rank),
      (∀ a i, Lp.compMeasurePreserving (observeZeroSigns rank)
        (observeZeroSigns_preserves p rank hr) (H a i) = J a i) ∧
      (∀ q a i, Lp.compMeasurePreserving (shiftZeroObserved (B := B) q)
        (shiftZeroObserved_preserves p q rank hr) (H a i) = H (shiftState (cellOffset B q) a) i) ∧
      ∀ a i, Tendsto (fun n => eLpNorm ((clipIncidenceCurrent (clip n) ∘
        observedZeroPolynomial (B := B) L M K slope a i (order n) (coeff n)) -
        (H a i : _ → ℝ)) 2 (zeroObservedLaw b d p rank)) atTop (𝓝 0) := by
  let ν := zeroObservedLaw b d p rank
  let μ := rootedZeroSignedLaw b d p
  let _ : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let _ : IsProbabilityMeasure μ := by unfold μ rootedZeroSignedLaw; infer_instance
  let obs := observeZeroSigns (b := b) rank
  have hobs := observeZeroSigns_preserves (b := b) p rank hr
  let _ : IsProbabilityMeasure ν := ⟨by
    change (μ.map obs) Set.univ = 1
    rw [Measure.map_apply hobs.measurable MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  let _ : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let pull : Lp ℝ 2 ν →+ Lp ℝ 2 μ := Lp.compMeasurePreserving obs hobs
  have hIso : Isometry pull := Lp.isometry_compMeasurePreserving hobs
  let F (n : ℕ) (a : State d) (i : Fin d) : RootedZeroSignedSample b d → ℝ := clipIncidenceCurrent (clip n) ∘
    observedZeroPolynomial (B := B) (b := b) L M K slope a i (order n) (coeff n)
  have hF n a i : MemLp (F n a i) 2 ν := by
    apply MemLp.of_bound ((lipschitz_clipIncidenceCurrent (clip n)).continuous.measurable.comp
      (measurable_observedZeroPolynomial (B := B) L M K slope a i (order n) (coeff n))).aestronglyMeasurable
      (clip n)
    exact Eventually.of_forall fun z => by
      simpa only [F,Function.comp_apply,Real.norm_eq_abs] using abs_clipIncidenceCurrent_le (hclip n)
        (observedZeroPolynomial (B := B) L M K slope a i (order n) (coeff n) z)
  let P n a i : Lp ℝ 2 ν := (hF n a i).toLp _
  have hp (n : ℕ) (a : State d) (i : Fin d) :
      (pull (P n a i) : _ → ℝ) =ᵐ[μ] F n a i ∘ obs :=
    (Lp.coeFn_compMeasurePreserving (P n a i) hobs).trans
      (hobs.quasiMeasurePreserving.ae (MemLp.coeFn_toLp (hF n a i)))
  have hlim a i : Tendsto (fun n => pull (P n a i)) atTop (𝓝 (J a i)) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mpr
    refine (hJ a i).congr fun n => ?_
    exact (eLpNorm_congr_ae ((hp n a i).sub Filter.EventuallyEq.rfl)).symm
  have hC a i : CauchySeq (fun n => P n a i) := by
    apply hIso.isUniformInducing.cauchy_map_iff.mp
    rw [Filter.map_map]
    exact (hlim a i).cauchySeq
  choose H hH using fun a i => cauchySeq_tendsto_of_complete (hC a i)
  refine ⟨H,fun a i => tendsto_nhds_unique (hIso.continuous.continuousAt.tendsto.comp (hH a i)) (hlim a i),?_,?_⟩
  swap
  · intro a i
    refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp (hH a i)).congr fun n => ?_
    exact eLpNorm_congr_ae ((MemLp.coeFn_toLp (hF n a i)).sub Filter.EventuallyEq.rfl)
  intro q a i
  let sh := shiftZeroObserved (B := B) (b := b) q
  have hsh := shiftZeroObserved_preserves (B := B) (b := b) p q rank hr
  let T : Lp ℝ 2 ν →+ Lp ℝ 2 ν := Lp.compMeasurePreserving sh hsh
  have hiso : Isometry T := Lp.isometry_compMeasurePreserving hsh
  have hP (n : ℕ) : T (P n a i) = P n (shiftState (cellOffset B q) a) i := by
    apply Lp.ext
    have hcov := ae_observedZeroPolynomial_translate (B := B) L M K slope rank hr p hb
      q a i (order n) (coeff n)
    filter_upwards [Lp.coeFn_compMeasurePreserving (P n a i) hsh,
      hsh.quasiMeasurePreserving.ae (MemLp.coeFn_toLp (hF n a i)),
      MemLp.coeFn_toLp (hF n (shiftState (cellOffset B q) a) i),hcov] with z hz h1 h2 hc
    exact hz.trans (h1.trans ((congrArg (clipIncidenceCurrent (clip n)) hc).trans h2.symm))
  exact tendsto_nhds_unique (hiso.continuous.continuousAt.tendsto.comp (hH a i))
    ((hH (shiftState (cellOffset B q) a) i).congr fun n => (hP n).symm)

open LorentzMirror.Retention.ClippedProbeScale

/-- On the original sufficiently dilute source scale, the actual
uncut physical field has a stationary representative on the
realized orientation law, with the exact divergence at every site. -/
theorem exists_odd_stationaryZeroCurrent (n : ℕ) :
    ∃ b : ℕ, Odd b ∧ 1 < b ∧ ∃ s : ℝ, 0 < s ∧
      ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ [NeZero (box p)] [NeZero b],
        ∀ (rank : State (n+3) → ℕ) (hr : Function.Injective rank),
          ∃ (order : ℕ → ℕ) (coeff : ℕ → ℕ → ℝ) (clip : ℕ → ℝ)
            (H : State (n+3) → Fin (n+3) → Lp ℝ 2 (zeroObservedLaw b (n+3) p rank)),
            (∀ a i, Tendsto (fun j => eLpNorm ((clipIncidenceCurrent (clip j) ∘
              observedZeroPolynomial (B := box p) (lineMarkQuota p) (sourceTrailMarkQuota (n+3) p)
                (expansionSliceQuota p) (s*p*(box p:ℝ)) a i (order j) (coeff j)) -
                  (H a i : _ → ℝ)) 2 (zeroObservedLaw b (n+3) p rank)) atTop (𝓝 0)) ∧
            (∀ q a i, Lp.compMeasurePreserving (shiftZeroObserved (B := box p) q)
              (shiftZeroObserved_preserves p q rank hr) (H a i) =
                H (shiftState (cellOffset (box p) q) a) i) ∧
            ∀ a i, ∀ᵐ z ∂zeroObservedLaw b (n+3) p rank, -(∑ q, H (a.1,q) i z) =
              rootedZeroReadWindow (B := box p) (lineMarkQuota p) (sourceTrailMarkQuota (n+3) p)
                (expansionSliceQuota p) (s*p*(box p:ℝ)) Prod.snd true a i 1 (fun _ => 1) z := by
  obtain ⟨b,ho,hb,s,hs,hsource⟩ := exists_odd_sourceRootedCurrents n
  refine ⟨b,ho,hb,s,hs,?_⟩
  filter_upwards [hsource] with p hp
  intro hB hBase rank hr
  obtain ⟨order,coeff,clip,J,hclip,hJ,hdiv,_⟩ := (@hp hB hBase).2.1 rank hr
  let L := (lineMarkQuota p : ℝ)
  let M := (sourceTrailMarkQuota (n+3) p : ℝ)
  let K := (expansionSliceQuota p : ℝ)
  let slope := s*p*(box p:ℝ)
  obtain ⟨H,hPull,hCov,hWin⟩ := stationaryZeroCurrent_of_rooted_limit (B := box p)
    L M K slope rank hr p hb order coeff clip hclip J hJ
  refine ⟨order,coeff,clip,H,hWin,hCov,?_⟩
  intro a i
  let ν := zeroObservedLaw b (n+3) p rank
  let obs := observeZeroSigns (b := b) rank
  let F := rootedZeroReadWindow (B := box p) (b := b) L M K slope Prod.snd true a i 1 (fun _ => 1)
  have hF : Measurable F := measurable_rootedZeroReadWindow (B := box p)
    L M K slope Prod.snd (fun q => (measurable_pi_apply q).comp measurable_snd)
    true a i 1 (fun _ => 1)
  have hsum : Measurable (fun z => -(∑ q, H (a.1,q) i z)) :=
    (Finset.measurable_sum _ fun q _ => (Lp.stronglyMeasurable (H (a.1,q) i)).measurable).neg
  change ∀ᵐ z ∂ν, -(∑ q, H (a.1,q) i z) = F z
  have hobs := observeZeroSigns_preserves (b := b) p rank hr
  change ∀ᵐ z ∂(rootedZeroSignedLaw b (n+3) p).map obs, -(∑ q, H (a.1,q) i z) = F z
  apply (ae_map_iff hobs.measurable.aemeasurable (measurableSet_eq_fun hsum hF)).mpr
  have hEq (q : Port (n+3)) : (J (a.1,q) i : _ → ℝ) =ᵐ[rootedZeroSignedLaw b (n+3) p]
      (H (a.1,q) i : _ → ℝ) ∘ obs := by
    rw [← hPull (a.1,q) i]
    exact Lp.coeFn_compMeasurePreserving _ hobs
  filter_upwards [hdiv a i,ae_all_iff.mpr hEq] with z hz heq
  change -(∑ q, H (a.1,q) i (obs z)) = F (obs z)
  rw [← Finset.sum_congr rfl (fun q _ => (heq q).trans (by rfl))]
  exact hz

end LorentzMirror.Homogenization
