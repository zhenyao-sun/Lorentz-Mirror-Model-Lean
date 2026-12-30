import LorentzMirror.Homogenization.PhysicalFluxGradientReadout
import LorentzMirror.Homogenization.SpatialCycleHeadCoupling
import LorentzMirror.Homogenization.ActivityLimit
import LorentzMirror.Homogenization.SpatialOutgoingExhaustion

open Filter MeasureTheory
open scoped Classical ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b B d : ℕ} [NeZero b] [NeZero B]
set_option maxHeartbeats 550000 in

/-- In the original threshold coupling, an eventually outgoing
physical core label has the same named head as the uncut geometry.
A returning circuit is inactive once all its finitely many bonds
are uncut. -/
theorem ae_rootedThreshold_departureHead_matches
    (L M K h p : ℝ) (rank : State d → ℕ) (hb : 1 < b)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K h a) = 0)
    (rates : ℕ → I) (hpos : ∀ n, 0 < (rates n : ℝ))
    (hlim : Tendsto (fun n => (rates n : ℝ)) atTop (𝓝 0)) (a : State d) :
    let μ := (((gridDigitLaw b d).prod ((markedEnvironmentLaw d p).prod
      (latticeThresholdLaw d))).prod (commonSignLaw d))
    ∀ᵐ z ∂μ, ∀ᶠ n in atTop,
      rootedInfiniteArrowName (B := B) L M K h rank (rootedThresholdApply (rates n) z) (.inl a) →
      some (rootedInfiniteArrowEnd (B := B) L M K h (rootedThresholdApply (rates n) z) (.inl a)) =
        observedZeroEndpoint (B := B) L M K h a ((z.1.1,z.1.2.1),z.2) := by
  intro μ
  let γ := (gridDigitLaw b d).prod ((markedEnvironmentLaw d p).prod (latticeThresholdLaw d))
  let T n := rootedThresholdApply (b := b) (d := d) (rates n)
  have hp (n : ℕ) : MeasurePreserving (T n) μ (rootedSignedLaw b d p (rates n)) :=
    rootedThresholdApply_preserves p (rates n)
  have hobs (n : ℕ) := observePositiveSigns_preserves (b := b) p (rates n) rank
  have hreport (n : ℕ) := ((hobs n).comp (hp n)).quasiMeasurePreserving.ae
    (ae_positiveObservedReport_chart (B := B) L M K h p (rates n) (hpos n) rank hb a.2)
  have hchart (n : ℕ) := (hp n).quasiMeasurePreserving.ae
    (ae_positiveObservedChart_eq_rooted (B := B) L M K h p (rates n) hb (hpos n) rank)
  have hbox := ((Measure.quasiMeasurePreserving_fst (μ := gridDigitLaw b d)
      (ν := (markedEnvironmentLaw d p).prod (latticeThresholdLaw d))).comp
    (Measure.quasiMeasurePreserving_fst (μ := γ) (ν := commonSignLaw d))).ae
      (digitRootBox_exhausts_ae (B := B) (d := d) hb (NeZero.pos B))
  have hcut := ((Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd).comp
      (Measure.quasiMeasurePreserving_fst (μ := γ) (ν := commonSignLaw d))).ae
    (ae_thresholdCuts_eventually_false d rates hlim)
  filter_upwards [hbox,hcut,ae_all_iff.mpr hreport,ae_all_iff.mpr hchart,
    ae_threshold_observedHead_eventually_eq_zero (B := B) L M K h p rank hb hmiss
      rates hpos hlim a.2] with z hz hc hreport hchart hh
  let ω (x : Site d) := (z.1.2.1 x).2
  by_cases hact : Nonreturning ω a
  · filter_upwards [hh a hact] with n hn _
    have he := hreport n
    have hA := hchart n
    dsimp only [Function.comp_apply] at he
    rw [he,hA] at hn
    exact hn
  · have hex := eventually_boxActivity_iff_nonreturning ω a
      (digitRootBox B (fun j k => z.1.1 (j,k))) (fun n => thresholdCuts (rates n) z.1.2.2) hz hc
    filter_upwards [hex] with n hn ha
    have hactive := ((mem_infinitePhysicalOutgoingPorts_iff (sampleMatching (T n z).1)
      (sampleCut (T n z).1) (rootedInfiniteCore (B := B) L M K h (T n z)) _ a.1 a.2).mp ha).2.1
    have hsmall : Active ω (keptBonds (digitRootBox B (fun j k => z.1.1 (j,k)) n)
        (cutSet (thresholdCuts (rates n) z.1.2.2))) a := by
      exact active_of_fewer_kept (boxKept_subset_infinite (thresholdCuts (rates n) z.1.2.2)
        (digitRootBox B (fun j k => z.1.1 (j,k)) n)) hactive
    exact (hact (hn.mp hsmall)).elim

/-- The finite observation reads precisely the original physical
outgoing flag used by the tested graph. -/
theorem rootedInfiniteOutgoing_eq_arrowName (L M K h : ℝ) (rank : State d → ℕ)
    (a : State d) (z : RootedSignedSample b d) :
    rootedInfiniteOutgoing (B := B) L M K h rank a z =
      decide (rootedInfiniteArrowName (B := B) L M K h rank z (.inl a)) := by
  unfold rootedInfiniteArrowName
  rw [← reportedWalkChart_eq_rootedInfiniteChart L M K h rank z a.2]
  simp [rootedInfiniteOutgoing,reportedWalkChart,reportedActiveCorePorts,Bool.and_assoc]

/-- Original outgoing core-slot displacement, with all vacancies
charged zero. -/
noncomputable def rootedCoreDepartureDisplacement (L M K h : ℝ) (rank : State d → ℕ)
    (a : State d) (i : Fin d) (z : RootedSignedSample b d) : ℝ :=
  if rootedInfiniteArrowName (B := B) L M K h rank z (.inl a) then
    rootedDartPosition (rootedInfiniteArrowEnd (B := B) L M K h z (.inl a)) i - realSite a.1 i
  else 0

/-- Displacement read from the frozen geometry with its observed
departure flag. This uses one finite physical label. -/
noncomputable def zeroCoreDepartureDisplacement (L M K h : ℝ)
    (a : State d) (i : Fin d) (y : RootedZeroCutSample b d) (outgoing : Bool) : ℝ :=
  if outgoing then
    ((observedZeroEndpoint (B := B) L M K h a (y,fun _ => false)).map
      (fun t => rootedDartPosition t i - realSite a.1 i)).getD 0
  else 0

local instance fluxDisplacementEndpointMeasurableSpace : MeasurableSpace (Option (PhysicalDart d)) := ⊤
local instance fluxDisplacementEndpointSingletonClass : MeasurableSingletonClass (Option (PhysicalDart d)) := ⟨fun _ => trivial⟩
local instance fluxDisplacementReturnMeasurableSpace : MeasurableSpace (Option (ℕ × PhysicalDart d)) := ⊤

theorem measurable_zeroCoreDepartureDisplacement (L M K h : ℝ) (a : State d) (i : Fin d) :
    Measurable (Function.uncurry (zeroCoreDepartureDisplacement (B := B) (b := b) L M K h a i)) := by
  let F (r : Option (PhysicalDart d)) := (r.map (fun t => rootedDartPosition t i - realSite a.1 i)).getD 0
  exact ((measurable_of_countable F).comp
    ((measurable_observedZeroEndpoint (B := B) L M K h a).comp
      (measurable_fst.prodMk measurable_const))).ite (measurable_snd (measurableSet_singleton true))
      measurable_const

theorem measurable_rootedCoreDepartureDisplacement (L M K h : ℝ) (rank : State d → ℕ)
    (a : State d) (i : Fin d) :
    Measurable (rootedCoreDepartureDisplacement (B := B) (b := b) L M K h rank a i) := by
  let F (r : Option (ℕ × PhysicalDart d)) :=
    rootedDartPosition ((r.map Prod.snd).getD (.inl a)) i - realSite a.1 i
  exact ((measurable_of_countable F).comp
    ((measurable_rootedInfiniteNamedReturn (B := B) L M K h (.inl a)).comp measurable_fst)).ite
      (measurableSet_rootedFluxArrowName (B := B) L M K h rank (.inl a)) measurable_const

/-- The true outgoing flag and the frozen single-flag displacement
readout agree eventually on the original threshold coupling. -/
theorem ae_rootedThreshold_departureDisplacement_matches
    (L M K h p : ℝ) (rank : State d → ℕ) (hb : 1 < b)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K h a) = 0)
    (rates : ℕ → I) (hpos : ∀ n, 0 < (rates n : ℝ))
    (hlim : Tendsto (fun n => (rates n : ℝ)) atTop (𝓝 0)) (a : State d) (i : Fin d) :
    let μ := (((gridDigitLaw b d).prod ((markedEnvironmentLaw d p).prod
      (latticeThresholdLaw d))).prod (commonSignLaw d))
    ∀ᵐ z ∂μ, ∀ᶠ n in atTop,
      rootedCoreDepartureDisplacement (B := B) L M K h rank a i (rootedThresholdApply (rates n) z) =
        zeroCoreDepartureDisplacement (B := B) L M K h a i (z.1.1,z.1.2.1)
          (decide (rootedInfiniteArrowName (B := B) L M K h rank (rootedThresholdApply (rates n) z) (.inl a))) := by
  intro μ
  filter_upwards [ae_rootedThreshold_departureHead_matches (B := B) L M K h p rank hb hmiss
    rates hpos hlim a] with z hz
  filter_upwards [hz] with n hn
  let T := rootedThresholdApply (b := b) (d := d) (rates n) z
  by_cases ha : rootedInfiniteArrowName (B := B) L M K h rank T (.inl a)
  · have ht := hn ha
    change some (rootedInfiniteArrowEnd (B := B) L M K h T (.inl a)) =
      observedZeroEndpoint (B := B) L M K h a ((z.1.1,z.1.2.1),fun _ => false) at ht
    simp only [rootedCoreDepartureDisplacement,zeroCoreDepartureDisplacement,decide_eq_true_eq,
      ← ht,Option.map_some,Option.getD_some]
    rfl
  · simp [rootedCoreDepartureDisplacement,zeroCoreDepartureDisplacement,T,ha]

/-- The clipped physical displacement is approximated in positive
mean square by one observed departure flag and the original
uncut geometry. No assumption on the convergence of raw path signs
in the threshold tape is needed. -/
theorem clippedCoreDepartureDisplacement_cylinderSqError_tendsto
    (L M K h p : ℝ) (rank : State d → ℕ) (hb : 1 < b)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K h a) = 0)
    (rates : ℕ → I) (hpos : ∀ n, 0 < (rates n : ℝ))
    (hlim : Tendsto (fun n => (rates n : ℝ)) atTop (𝓝 0))
    (a : State d) (i : Fin d) (M₀ : ℝ) (hM : 0 ≤ M₀) :
    Tendsto (fun n => ∫ z, (clipIncidenceCurrent M₀ (rootedCoreDepartureDisplacement (B := B)
      L M K h rank a i z) - clipIncidenceCurrent M₀
        (zeroCoreDepartureDisplacement (B := B) L M K h a i (forgetRootedCuts z)
          (decide (rootedInfiniteArrowName (B := B) L M K h rank z (.inl a)))))^2
      ∂rootedSignedLaw b d p (rates n)) atTop (𝓝 0) := by
  let μ := (((gridDigitLaw b d).prod ((markedEnvironmentLaw d p).prod
    (latticeThresholdLaw d))).prod (commonSignLaw d))
  let _ : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let _ : IsProbabilityMeasure (latticeThresholdLaw d) := by unfold latticeThresholdLaw; infer_instance
  let _ : IsProbabilityMeasure μ := by unfold μ; infer_instance
  let Q (z : RootedSignedSample b d) := (clipIncidenceCurrent M₀
    (rootedCoreDepartureDisplacement (B := B) L M K h rank a i z) -
    clipIncidenceCurrent M₀ (zeroCoreDepartureDisplacement (B := B) L M K h a i (forgetRootedCuts z)
      (decide (rootedInfiniteArrowName (B := B) L M K h rank z (.inl a)))))^2
  let T n := rootedThresholdApply (b := b) (d := d) (rates n)
  have hp (n : ℕ) : MeasurePreserving (T n) μ (rootedSignedLaw b d p (rates n)) :=
    rootedThresholdApply_preserves p (rates n)
  have hclip := (lipschitz_clipIncidenceCurrent M₀).continuous.measurable
  have hgate : Measurable (fun z : RootedSignedSample b d =>
      decide (rootedInfiniteArrowName (B := B) L M K h rank z (.inl a))) := by
    apply measurable_to_countable'
    intro v
    let E := {z : RootedSignedSample b d | rootedInfiniteArrowName (B := B) L M K h rank z (.inl a)}
    have hE : MeasurableSet E := measurableSet_rootedFluxArrowName L M K h rank (.inl a)
    cases v
    · change MeasurableSet {z : RootedSignedSample b d | decide (z ∈ E) = false}
      simp only [decide_eq_false_iff_not]
      exact hE.compl
    · change MeasurableSet {z : RootedSignedSample b d | decide (z ∈ E) = true}
      simp only [decide_eq_true_eq]
      exact hE
  have hQ : Measurable Q := ((hclip.comp (measurable_rootedCoreDepartureDisplacement (B := B)
    L M K h rank a i)).sub (hclip.comp
      ((measurable_zeroCoreDepartureDisplacement (B := B) L M K h a i).comp
        (measurable_forgetRootedCuts.prodMk hgate)))).pow_const 2
  have hmap (n : ℕ) : (∫ z, Q z ∂rootedSignedLaw b d p (rates n)) = ∫ z, Q (T n z) ∂μ := by
    rw [← (hp n).map_eq]
    exact integral_map (hp n).measurable.aemeasurable hQ.aestronglyMeasurable
  change Tendsto (fun n => ∫ z, Q z ∂rootedSignedLaw b d p (rates n)) atTop (𝓝 0)
  simp_rw [hmap]
  rw [← integral_zero (μ := μ) (G := ℝ)]
  apply tendsto_integral_of_dominated_convergence (fun _ => (M₀+M₀)^2)
  · exact fun n => (hQ.comp (hp n).measurable).aestronglyMeasurable
  · exact integrable_const _
  · exact fun n => Eventually.of_forall fun z => by
      rw [show ‖Q (T n z)‖ = Q (T n z) from Real.norm_of_nonneg (sq_nonneg _)]
      unfold Q
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((abs_sub _ _).trans (add_le_add (abs_clipIncidenceCurrent_le hM _)
          (abs_clipIncidenceCurrent_le hM _))) 2
  · filter_upwards [ae_rootedThreshold_departureDisplacement_matches (B := B)
      L M K h p rank hb hmiss rates hpos hlim a i] with z hz
    apply tendsto_const_nhds.congr'
    filter_upwards [hz] with n hn
    change rootedCoreDepartureDisplacement (B := B) L M K h rank a i (T n z) =
      zeroCoreDepartureDisplacement (B := B) L M K h a i (forgetRootedCuts (T n z))
        (decide (rootedInfiniteArrowName (B := B) L M K h rank (T n z) (.inl a))) at hn
    simp [Q,hn]

/-- Squared clipping error is controlled by the fourth power. -/
theorem sq_sub_clipIncidenceCurrent_le (M₀ : ℝ) (hM : 0 < M₀) (x : ℝ) :
    (x - clipIncidenceCurrent M₀ x)^2 ≤ |x|^4 / M₀^2 := by
    unfold clipIncidenceCurrent
    by_cases hx : x ≤ M₀
    · rw [min_eq_right hx]
      by_cases hx' : -M₀ ≤ x
      · rw [max_eq_right hx',sub_self,zero_pow (by decide)]
        positivity
      · rw [max_eq_left (le_of_not_ge hx'),abs_of_nonpos (by linarith : x ≤ 0)]
        apply (le_div_iff₀ (by positivity : 0 < M₀^2)).mpr
        have hm : M₀^2 ≤ (-x)^2 := pow_le_pow_left₀ hM.le (by linarith) 2
        have hd : (x - -M₀)^2 ≤ (-x)^2 := by
          rw [← sq_abs (x - -M₀),abs_of_nonpos (by linarith : x - -M₀ ≤ 0)]
          exact pow_le_pow_left₀ (by linarith) (by linarith) 2
        exact (mul_le_mul hd hm (sq_nonneg _) (sq_nonneg _)).trans_eq (by ring)
    · rw [min_eq_left (le_of_not_ge hx),max_eq_right (by linarith : -M₀ ≤ M₀),
        abs_of_nonneg (by linarith : 0 ≤ x)]
      apply (le_div_iff₀ (by positivity : 0 < M₀^2)).mpr
      have hm : M₀^2 ≤ x^2 := pow_le_pow_left₀ hM.le (le_of_not_ge hx) 2
      have hd : (x-M₀)^2 ≤ x^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      exact (mul_le_mul hd hm (sq_nonneg _) (sq_nonneg _)).trans_eq (by ring)

/-- Removing a truncation of the positive physical displacement
costs the actual fourth moment times the inverse cutoff squared. -/
theorem rootedCoreDepartureDisplacement_clipSqError_le (L M K h p : ℝ) (rank : State d → ℕ)
    (a : State d) (i : Fin d) (rate : I) (M₀ : ℝ) (hM : 0 < M₀) :
    (∫⁻ z, ENNReal.ofReal ((rootedCoreDepartureDisplacement (B := B) L M K h rank a i z -
      clipIncidenceCurrent M₀ (rootedCoreDepartureDisplacement (B := B) L M K h rank a i z))^2)
      ∂rootedSignedLaw b d p rate) ≤
    (ENNReal.ofReal (M₀^2))⁻¹ *
      (∫⁻ z, ENNReal.ofReal (rootedInfiniteFluxSlotMoment (B := B) L M K h rank (.inl a) i 4 z)
        ∂rootedSignedLaw b d p rate) := by
  let μ := rootedSignedLaw b d p rate
  let D := rootedCoreDepartureDisplacement (B := B) (b := b) L M K h rank a i
  let F z := ENNReal.ofReal (rootedInfiniteFluxSlotMoment (B := B) (b := b) L M K h rank (.inl a) i 4 z)
  have hF : Measurable F := (measurable_rootedInfiniteFluxSlotMoment (B := B)
    L M K h rank (.inl a) i 4).ennreal_ofReal
  have hD₄ (z : RootedSignedSample b d) : F z = ENNReal.ofReal |D z| ^ (4 : ℕ) := by
    unfold F D rootedCoreDepartureDisplacement rootedInfiniteFluxSlotMoment
    split
    · rw [ENNReal.ofReal_pow (abs_nonneg _)]
      rfl
    · simp
  calc
    _ ≤ ∫⁻ z, (ENNReal.ofReal (M₀^2))⁻¹ * F z ∂μ := by
      apply lintegral_mono
      intro z
      change ENNReal.ofReal ((D z - clipIncidenceCurrent M₀ (D z))^2) ≤ (ENNReal.ofReal (M₀^2))⁻¹ * F z
      rw [hD₄]
      refine (ENNReal.ofReal_le_ofReal (sq_sub_clipIncidenceCurrent_le M₀ hM (D z))).trans_eq ?_
      rw [ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_pow (abs_nonneg _),div_eq_mul_inv,mul_comm]
    _ = _ := lintegral_const_mul _ hF

end LorentzMirror.Homogenization
