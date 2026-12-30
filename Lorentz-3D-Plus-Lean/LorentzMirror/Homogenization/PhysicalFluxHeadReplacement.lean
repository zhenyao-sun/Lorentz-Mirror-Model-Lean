import LorentzMirror.Homogenization.PhysicalFluxHeadAnchor
import LorentzMirror.Homogenization.PositiveObservedCore
import LorentzMirror.Homogenization.PositiveCoreVanishingCut
import LorentzMirror.Homogenization.RootedVanishingCutWindows

open Filter MeasureTheory Set
open scoped Classical ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention LorentzMirror.Moments.CutVolume

variable {b d B : ℕ} [NeZero b] [NeZero B]

/-- The error of using a frozen core flag at a fixed physical
candidate head belongs to this original-law event. -/
def physicalFluxCoreDisagreement (L M K h : ℝ) (x : Site d) : Set (RootedSignedSample b d) :=
  {z | x ∈ rootedInfiniteCore (B := B) L M K h z ∧
    x ∉ zeroSampleCore (B := B) L M K h (forgetRootedCuts z)}

theorem measurableSet_physicalFluxCoreDisagreement (L M K h : ℝ) (x : Site d) :
    MeasurableSet (physicalFluxCoreDisagreement (B := B) (b := b) L M K h x) :=
  (measurable_fst (measurableSet_infiniteMarkedGridCore (B := B) L M K h x)).inter
    (measurable_forgetRootedCuts (measurableSet_zeroSampleCore (B := B) L M K h x)).compl

/-- A fixed candidate physical head is in the same retained core
eventually under the original threshold and common phase coupling. -/
theorem physicalFluxCoreDisagreement_real_tendsto_zero
    (L M K h p : ℝ) (hb : 1 < b) (rates : ℕ → I) (hpos : ∀ n, 0 < (rates n : ℝ))
    (hlim : Tendsto (fun n => (rates n : ℝ)) atTop (𝓝 0)) (x : Site d) :
    Tendsto (fun n => (rootedSignedLaw b d p (rates n)).real
      (physicalFluxCoreDisagreement (B := B) L M K h x)) atTop (𝓝 0) := by
  let γ := (gridDigitLaw b d).prod ((markedEnvironmentLaw d p).prod (latticeThresholdLaw d))
  let μ := γ.prod (commonSignLaw d)
  let T n := rootedThresholdApply (b := b) (d := d) (rates n)
  let E := physicalFluxCoreDisagreement (B := B) (b := b) L M K h x
  let F := E.indicator (fun _ : RootedSignedSample b d => (1 : ℝ))
  have hE : MeasurableSet E := measurableSet_physicalFluxCoreDisagreement L M K h x
  have hF : Measurable F := measurable_const.indicator hE
  have hp (n : ℕ) : MeasurePreserving (T n) μ (rootedSignedLaw b d p (rates n)) :=
    rootedThresholdApply_preserves p (rates n)
  have he (n : ℕ) : (rootedSignedLaw b d p (rates n)).real E = ∫ z, F (T n z) ∂μ := by
    calc
      _ = ∫ z, F z ∂rootedSignedLaw b d p (rates n) := (integral_indicator_one hE).symm
      _ = _ := by
        rw [← (hp n).map_eq]
        exact integral_map (hp n).measurable.aemeasurable hF.aestronglyMeasurable
  let _ : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  let _ : IsProbabilityMeasure (latticeThresholdLaw d) := by unfold latticeThresholdLaw; infer_instance
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let _ : IsProbabilityMeasure μ := by unfold μ γ; infer_instance
  change Tendsto (fun n => (rootedSignedLaw b d p (rates n)).real E) atTop (𝓝 0)
  simp_rw [he]
  rw [← integral_zero (μ := μ) (G := ℝ)]
  apply tendsto_integral_of_dominated_convergence (fun _ => 1)
  · exact fun n => (hF.comp (hp n).measurable).aestronglyMeasurable
  · exact integrable_const _
  · exact fun n => Eventually.of_forall fun z => by by_cases hz : T n z ∈ E <;> simp [F,hz]
  · have hbox := ((Measure.quasiMeasurePreserving_fst (μ := gridDigitLaw b d)
        (ν := (markedEnvironmentLaw d p).prod (latticeThresholdLaw d))).comp
      (Measure.quasiMeasurePreserving_fst (μ := γ) (ν := commonSignLaw d))).ae
        (digitRootBox_exhausts_ae (B := B) (d := d) hb (NeZero.pos B))
    have hcut := ((Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd).comp
        (Measure.quasiMeasurePreserving_fst (μ := γ) (ν := commonSignLaw d))).ae
      (ae_thresholdCuts_eventually_false d rates hlim)
    have hcore (n : ℕ) := ((Measure.quasiMeasurePreserving_fst
        (μ := (gridDigitLaw b d).prod (markedCutSampleLaw d p (rates n))) (ν := commonSignLaw d)).comp
      (hp n).quasiMeasurePreserving).ae (ae_positiveSampleCore_eq (B := B) L M K h p (rates n) hb (hpos n))
    filter_upwards [hbox,hcut,ae_all_iff.mpr hcore] with z hz hc hcore
    let y : RootedZeroCutSample b d := (z.1.1,z.1.2.1)
    let ω (v : Site d) := (y.2 v).2
    let mark (v : Site d) := (y.2 v).1
    let digits (j : Fin d) (k : ℕ) := y.1 (j,k)
    have hstable := positiveCore_eventually_eq_zeroCore (B := B) L M K h mark ω digits
      (fun n => thresholdCuts (rates n) z.1.2.2) hz hc x
    have hy : zeroSampleCore (B := B) L M K h y = zeroCutMarkedGridCore (B := B) L M K h mark ω digits :=
      zeroSampleCore_eq_of_exhaustion (B := B) L M K h y hz
    apply tendsto_const_nhds.congr'
    filter_upwards [hstable] with n hn
    have hn' : x ∈ rootedInfiniteCore (B := B) L M K h (T n z) ↔
        x ∈ zeroSampleCore (B := B) L M K h (forgetRootedCuts (T n z)) := by
      change x ∈ rootedInfiniteCore (B := B) L M K h (T n z) ↔ x ∈ zeroSampleCore (B := B) L M K h y
      have he : positiveSampleCore (B := B) L M K h (T n z).1 =
          rootedInfiniteCore (B := B) L M K h (T n z) := hcore n
      rw [hy,← he]
      exact hn
    symm
    apply Set.indicator_of_notMem
    intro hz'
    exact hz'.2 (hn'.mp hz'.1)

/-- A genuinely occupied positive-rate head can be compared to
the original anchor of its own cell. The extra term over the
frozen-core estimate is exactly the physical core disagreement
probability at this fixed candidate. -/
theorem physicalFlux_actualHead_anchor_lintegral_le {n : ℕ}
    (hb : 3 ≤ b) (L M K h p : ℝ) (hcap : 2*K < B) (hsize : K+1 < B) (hpos : 0 < h)
    (rank : State (n+3) → ℕ) (hr : Function.Injective rank) (rate : I)
    (ε : ℝ) (hε : 0 < ε) (hrate : (rate : ℝ) = ε^2) (k : Space (n+3))
    (ref : Port (n+3)) (q x : Site (n+3)) (hx : gridCellIndex B x = q)
    (hcell : x ∈ cellSites (gridCellCorner B q) B) :
    let μ := rootedSignedLaw b (n+3) p rate
    let E := {z : RootedSignedSample b (n+3) | x ∈ rootedInfiniteCore (B := B) L M K h z}
    let F := {z : RootedSignedSample b (n+3) | x ∈ zeroSampleCore (B := B) L M K h (forgetRootedCuts z)}
    let u (z : RootedSignedSample b (n+3)) := chartGroundedWalkMean
      (rootedInfiniteChart (B := B) L M K h rank z) (midpointFourierPayoff k ε) (.inl (x,ref))
    let U := spatialAnchorValue (B := B) L M K h rank (midpointFourierPayoff k ε) ref q
    (∫⁻ z in E, ENNReal.ofReal ‖u z-U z‖ ∂μ) ≤
      2 * ENNReal.ofReal ε * ((((3^(n+3) * B^(n+3) : ℕ) : ℝ≥0∞)^2 *
        (Fintype.card (Port (n+3)) : ℝ≥0∞) *
          (ENNReal.ofReal ((B : ℝ)^(n+3) * (4 * ((n+3 : ℕ) : ℝ)) + 1)) ^ (1/2 : ℝ) *
          (μ F)^(1/2 : ℝ))) +
      2 * ((anchorWindowSites B q 1).card : ℝ≥0∞) * (n+3 : ℕ) * ENNReal.ofReal (ε^2) +
      2 * μ (physicalFluxCoreDisagreement (B := B) L M K h x) := by
  intro μ E F u U
  let G := physicalFluxCoreDisagreement (B := B) (b := b) L M K h x
  have hEG : E ⊆ F ∪ G := fun z hz => by
    by_cases hz' : z ∈ F
    · exact Or.inl hz'
    · exact Or.inr ⟨hz,hz'⟩
  have hG : MeasurableSet G := measurableSet_physicalFluxCoreDisagreement L M K h x
  let g z := ENNReal.ofReal ‖u z - U z‖
  have hunit (z : RootedSignedSample b (n+3)) : g z ≤ 2 := by
    have hu : ‖u z‖ ≤ 1 := norm_chartWalkMean_le _ _ _ zero_le_one
      (fun a => (norm_midpointFourierPayoff k ε a).le)
    have hU : ‖U z‖ ≤ 1 :=
      norm_spatialAnchorValue_le (B := B) L M K h rank (midpointFourierPayoff k ε) ref q
        (fun a => (norm_midpointFourierPayoff k ε a).le) z
    have hh := (norm_sub_le _ _).trans (add_le_add hu hU)
    exact (ENNReal.ofReal_le_ofReal hh).trans_eq (by norm_num)
  have hF := physicalFlux_occupiedHead_anchor_lintegral_le (B := B) hb L M K h p hcap hsize hpos
    rank hr rate ε hε hrate k ref q x hx hcell
  calc
    _ ≤ ∫⁻ z in F ∪ G, g z ∂μ := lintegral_mono_set hEG
    _ ≤ (∫⁻ z in F, g z ∂μ) + ∫⁻ z in G, g z ∂μ := by
      rw [← lintegral_add_measure]
      exact lintegral_mono' (Measure.restrict_union_le F G) le_rfl
    _ ≤ _ := by
      refine add_le_add hF ((lintegral_mono hunit).trans_eq ?_)
      rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter]

/-- At a fixed candidate actual head, compare the positive harmonic
value with the physical anchor of its original cell. The expected
error on the genuine occupied-head event vanishes. -/
theorem physicalFlux_actualHead_anchor_lintegral_tendsto_zero {n : ℕ}
    (hb : 3 ≤ b) (L M K h p : ℝ) (hcap : 2*K < B) (hsize : K+1 < B) (hpos : 0 < h)
    (rank : State (n+3) → ℕ) (hr : Function.Injective rank) (rates : ℕ → I)
    (ε : ℕ → ℝ) (hε : ∀ j, 0 < ε j) (hrate : ∀ j, (rates j : ℝ) = (ε j)^2)
    (hlim : Tendsto ε atTop (𝓝 0)) (k : Space (n+3)) (ref : Port (n+3)) (q x : Site (n+3))
    (hx : gridCellIndex B x = q) (hcell : x ∈ cellSites (gridCellCorner B q) B) :
    let E := {z : RootedSignedSample b (n+3) | x ∈ rootedInfiniteCore (B := B) L M K h z}
    let u (j : ℕ) (z : RootedSignedSample b (n+3)) := chartGroundedWalkMean
      (rootedInfiniteChart (B := B) L M K h rank z) (midpointFourierPayoff k (ε j)) (.inl (x,ref))
    let U (j : ℕ) := spatialAnchorValue (B := B) L M K h rank (midpointFourierPayoff k (ε j)) ref q
    Tendsto (fun j => ∫⁻ z in E, ENNReal.ofReal ‖u j z-U j z‖
      ∂rootedSignedLaw b (n+3) p (rates j)) atTop (𝓝 0) := by
  intro E u U
  let G := physicalFluxCoreDisagreement (B := B) (b := b) L M K h x
  let μ (j : ℕ) := rootedSignedLaw b (n+3) p (rates j)
  let F := {z : RootedSignedSample b (n+3) | x ∈ zeroSampleCore (B := B) L M K h (forgetRootedCuts z)}
  let _ : IsProbabilityMeasure (gridDigitLaw b (n+3)) := by unfold gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (commonSignLaw (n+3)) := by unfold commonSignLaw; infer_instance
  let _ (j : ℕ) : IsProbabilityMeasure (μ j) := by unfold μ rootedSignedLaw; infer_instance
  let C : ℝ≥0∞ := ((3^(n+3) * B^(n+3) : ℕ) : ℝ≥0∞)^2 *
    (Fintype.card (Port (n+3)) : ℝ≥0∞) *
    (ENNReal.ofReal ((B : ℝ)^(n+3) * (4 * ((n+3 : ℕ) : ℝ)) + 1)) ^ (1/2 : ℝ)
  let D : ℝ≥0∞ := 2 * ((anchorWindowSites B q 1).card : ℝ≥0∞) * (n+3 : ℕ)
  have hC : C ≠ ∞ := ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)) (ENNReal.natCast_ne_top _))
    (ne_of_lt (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top))
  have hD : D ≠ ∞ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (by norm_num) (ENNReal.natCast_ne_top _)) (ENNReal.natCast_ne_top _)
  have hF j : μ j F ≤ 1 := (measure_mono (Set.subset_univ F)).trans_eq measure_univ
  have hle (j : ℕ) : (∫⁻ z in E, ENNReal.ofReal ‖u j z-U j z‖ ∂μ j) ≤
      (2*C) * ENNReal.ofReal (ε j) + D * ENNReal.ofReal ((ε j)^2) + 2 * μ j G := by
    have hh := physicalFlux_actualHead_anchor_lintegral_le (B := B) hb L M K h p hcap hsize hpos
      rank hr (rates j) (ε j) (hε j) (hrate j) k ref q x hx hcell
    refine hh.trans (add_le_add (add_le_add ?_ le_rfl) le_rfl)
    rw [show 2*C*ENNReal.ofReal (ε j) = 2*ENNReal.ofReal (ε j)*C by ac_rfl]
    apply mul_le_mul' le_rfl
    have hh := ENNReal.rpow_le_rpow (hF j) (by norm_num : (0:ℝ) ≤ 1/2)
    rw [ENNReal.one_rpow] at hh
    refine (mul_le_mul' le_rfl hh).trans_eq ?_
    rw [mul_one]
  have hp : ∀ j, 0 < (rates j : ℝ) := fun j => by
    rw [hrate j]
    exact pow_pos (hε j) 2
  have hr' : Tendsto (fun j => (rates j : ℝ)) atTop (𝓝 0) := by
    simpa only [hrate,zero_pow (by decide : (2:ℕ) ≠ 0)] using hlim.pow 2
  have hG := physicalFluxCoreDisagreement_real_tendsto_zero (B := B) (b := b) L M K h p
    (by omega : 1 < b) rates hp hr' x
  have hG' : Tendsto (fun j => μ j G) atTop (𝓝 0) := by
    have hh := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hG
    simp only [Function.comp_def,Measure.real,ENNReal.ofReal_zero] at hh
    refine hh.congr fun j => ?_
    exact ENNReal.ofReal_toReal (measure_ne_top _ _)
  have h₁ : Tendsto (fun j => (2*C)*ENNReal.ofReal (ε j)) atTop (𝓝 0) := by
    have hc : 2*C ≠ ∞ := ENNReal.mul_ne_top (by norm_num) hC
    have hh : Tendsto (ENNReal.ofReal ∘ ε) atTop (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim
    simpa only [Function.comp_def,mul_zero] using ((ENNReal.continuous_const_mul hc).tendsto 0).comp hh
  have h₂ : Tendsto (fun j => D*ENNReal.ofReal ((ε j)^2)) atTop (𝓝 0) := by
    have hh : Tendsto (ENNReal.ofReal ∘ fun j => (ε j)^2) atTop (𝓝 0) := by
      have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hlim.pow 2)
      simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),ENNReal.ofReal_zero] using h
    simpa only [Function.comp_def,mul_zero] using ((ENNReal.continuous_const_mul hD).tendsto 0).comp hh
  have h₃ : Tendsto (fun j => 2*μ j G) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using
      ((ENNReal.continuous_const_mul (by norm_num : (2:ℝ≥0∞) ≠ ∞)).tendsto 0).comp hG'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using (h₁.add h₂).add h₃)
    (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall hle)

end LorentzMirror.Homogenization
