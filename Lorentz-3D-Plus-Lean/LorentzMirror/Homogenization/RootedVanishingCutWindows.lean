import LorentzMirror.Homogenization.RootedZeroCurrentLaw
import LorentzMirror.Homogenization.RootedVanishingCuts
import LorentzMirror.Homogenization.RootedCurrentJointLimit

open Filter MeasureTheory
open scoped Classical BigOperators ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]

abbrev RootedThresholdSample (b d : ℕ) :=
  (Fin d × ℕ → Fin b) × ((Site d → Bool × Matching d) × (PhysicalBond d → I))

noncomputable def rootedThresholdApply (rate : I)
    (z : RootedThresholdSample b d × (State d → Bool)) : RootedSignedSample b d :=
  ((z.1.1,z.1.2.1,thresholdCuts rate z.1.2.2),z.2)

theorem rootedThresholdApply_preserves (p : ℝ) (rate : I) :
    MeasurePreserving (rootedThresholdApply (b := b) (d := d) rate)
      (((gridDigitLaw b d).prod ((markedEnvironmentLaw d p).prod (latticeThresholdLaw d))).prod
        (commonSignLaw d)) (rootedSignedLaw b d p rate) := by
  let _ : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  let _ : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  exact ((MeasurePreserving.id (gridDigitLaw b d)).prod
    ((MeasurePreserving.id (markedEnvironmentLaw d p)).prod
      (thresholdCuts_preserves d rate))).prod (MeasurePreserving.id (commonSignLaw d))

variable (lineCap trailCap incompleteCap expansion : ℝ) (rank : State d → ℕ)

/-- Read the common original hierarchy, marks and frozen matching
from a positive-rate rooted sample. -/
def forgetRootedCuts (z : RootedSignedSample b d) : RootedZeroCutSample b d :=
  (z.1.1,z.1.2.1)

theorem measurable_forgetRootedCuts : Measurable (forgetRootedCuts (b := b) (d := d)) :=
  (measurable_fst.comp measurable_fst).prodMk
    (measurable_fst.comp (measurable_snd.comp measurable_fst))

/-- Along one deterministic vanishing-rate sequence on exhausting
boxes, bounded joint tests of the signed finite windows converge to
their actual uncut law. The conditional sign comparison uses the
same shared trajectory signs for the whole finite family. -/
theorem rootedVanishingCuts_geometry_windows_integral_tendsto {J : Type*} [Fintype J]
    (hr : Function.Injective rank) (hb : 1 < b) (p : ℝ)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) lineCap trailCap incompleteCap expansion a) = 0)
    (potential : J → Bool) (a : J → State d) (axis : J → Fin d) (order : J → ℕ) (coeff : J → ℕ → ℝ)
    (rates : ℕ → I) (hrates : Tendsto (fun n => (rates n : ℝ)) atTop (𝓝 0))
    (test : RootedZeroCutSample b d → (J → ℝ) → ℝ) (htest : Measurable (Function.uncurry test)) (C : ℝ)
    (hC : ∀ z u, ‖test z u‖ ≤ C) :
    Tendsto (fun n => ∫ z, test (forgetRootedCuts z) (fun j => rootedFiniteNamedWindow (B := B)
        lineCap trailCap incompleteCap expansion rank hr n (potential j) (a j) (axis j) (order j) (coeff j) z)
        ∂rootedSignedLaw b d p (rates n)) atTop
      (𝓝 (∫ z, test z.1 (fun j => rootedZeroNamedWindow (B := B)
        lineCap trailCap incompleteCap expansion rank (potential j) (a j) (axis j) (order j) (coeff j) z)
        ∂rootedZeroSignedLaw b d p)) := by
  let μ := (gridDigitLaw b d).prod ((markedEnvironmentLaw d p).prod (latticeThresholdLaw d))
  let ν := commonSignLaw d
  let _ : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  let _ : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure ν := by unfold ν commonSignLaw; infer_instance
  let drop (z : RootedThresholdSample b d) : RootedZeroCutSample b d := (z.1,z.2.1)
  have hdrop : MeasurePreserving drop μ ((gridDigitLaw b d).prod (markedEnvironmentLaw d p)) :=
    (MeasurePreserving.id (gridDigitLaw b d)).prod measurePreserving_fst
  have hdrop' : MeasurePreserving (fun z : RootedThresholdSample b d × (State d → Bool) =>
      (drop z.1,z.2)) (μ.prod ν) (rootedZeroSignedLaw b d p) :=
    hdrop.prod (MeasurePreserving.id ν)
  let f (n : ℕ) (z : RootedThresholdSample b d × (State d → Bool)) := test (drop z.1) (fun j =>
    rootedFiniteNamedWindow (B := B) lineCap trailCap incompleteCap expansion rank hr
      n (potential j) (a j) (axis j) (order j) (coeff j) (rootedThresholdApply (rates n) z))
  let g (z : RootedZeroSignedSample b d) := test z.1 (fun j => rootedZeroNamedWindow (B := B)
    lineCap trailCap incompleteCap expansion rank (potential j) (a j) (axis j) (order j) (coeff j) z)
  have hf (n : ℕ) : Measurable (f n) := htest.comp
    ((hdrop.measurable.comp measurable_fst).prodMk (measurable_pi_iff.mpr fun j =>
      (measurable_rootedFiniteNamedWindow (B := B) lineCap trailCap incompleteCap expansion rank hr
        n (potential j) (a j) (axis j) (order j) (coeff j)).comp
          (rootedThresholdApply_preserves (b := b) (d := d) p (rates n)).measurable))
  have hg : Measurable g := htest.comp (measurable_fst.prodMk (measurable_pi_iff.mpr fun j =>
    measurable_rootedZeroNamedWindow (B := B) lineCap trailCap incompleteCap expansion rank hr
      (potential j) (a j) (axis j) (order j) (coeff j)))
  have hfi n : Integrable (f n) (μ.prod ν) :=
    Integrable.of_bound (hf n).aestronglyMeasurable C (Eventually.of_forall fun _ => hC _ _)
  have hgi : Integrable (fun z => g (drop z.1,z.2)) (μ.prod ν) :=
    Integrable.of_bound (hg.comp hdrop'.measurable).aestronglyMeasurable C
      (Eventually.of_forall fun _ => hC _ _)
  have hmap (n : ℕ) : (∫ z, test (forgetRootedCuts z) (fun j => rootedFiniteNamedWindow (B := B) (b := b)
        lineCap trailCap incompleteCap expansion rank hr n (potential j) (a j) (axis j) (order j) (coeff j) z)
      ∂rootedSignedLaw b d p (rates n)) = ∫ z, f n z ∂μ.prod ν := by
    rw [← (rootedThresholdApply_preserves (b := b) (d := d) p (rates n)).map_eq]
    exact integral_map (rootedThresholdApply_preserves (b := b) (d := d) p (rates n)).measurable.aemeasurable
      (htest.comp (measurable_forgetRootedCuts.prodMk (measurable_pi_iff.mpr fun j =>
        measurable_rootedFiniteNamedWindow (B := B) lineCap trailCap incompleteCap expansion rank hr
          n (potential j) (a j) (axis j) (order j) (coeff j)))).aestronglyMeasurable
  simp_rw [hmap,integral_prod _ (hfi _)]
  change Tendsto (fun n => ∫ z, ∫ bits, f n (z,bits) ∂ν ∂μ) atTop
    (𝓝 (∫ z, g z ∂rootedZeroSignedLaw b d p))
  rw [← hdrop'.map_eq,integral_map hdrop'.measurable.aemeasurable hg.aestronglyMeasurable,
    integral_prod _ hgi]
  apply tendsto_integral_of_dominated_convergence (fun _ : RootedThresholdSample b d => C)
  · exact fun n => (hfi n).integral_prod_left.aestronglyMeasurable
  · exact integrable_const _
  · exact fun n => Eventually.of_forall fun z => by
      simpa using (norm_integral_le_of_norm_le_const (μ := ν)
        (Eventually.of_forall fun bits => hC (drop z) (fun j => rootedFiniteNamedWindow (B := B)
          lineCap trailCap incompleteCap expansion rank hr n (potential j) (a j) (axis j) (order j) (coeff j)
          (rootedThresholdApply (rates n) (z,bits)))) )
  · have hbox := (Measure.quasiMeasurePreserving_fst (μ := gridDigitLaw b d)
        (ν := (markedEnvironmentLaw d p).prod (latticeThresholdLaw d))).ae
      (digitRootBox_exhausts_ae (B := B) (d := d) hb (NeZero.pos B))
    have hcuts : ∀ᵐ z ∂μ, ∀ e, ∀ᶠ n in atTop, thresholdCuts (rates n) z.2.2 e = false :=
      (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd).ae
        (ae_thresholdCuts_eventually_false d rates hrates)
    have hfirst := hdrop.quasiMeasurePreserving.ae
      (ae_zeroCore_firstHit_of_miss_null (B := B) lineCap trailCap incompleteCap expansion p hmiss)
    filter_upwards [hbox,hcuts,hfirst] with z hz hc hfirst
    apply tendsto_const_nhds.congr'
    have he := zeroCut_namedWindows_joint_integral_eventually (B := B) (NeZero.pos b)
      lineCap trailCap incompleteCap expansion (fun y => (z.2.1 y).1) (fun y => (z.2.1 y).2)
      (fun j k => z.1 (j,k)) (fun n => thresholdCuts (rates n) z.2.2) hz
      hc hfirst rank hr potential a axis order coeff
    have hk := zeroSampleCore_eq_of_exhaustion (B := B)
      lineCap trailCap incompleteCap expansion (drop z) hz
    filter_upwards [he] with n hn
    have heq :
        (∫ bits, f n (z,bits) ∂ν) = ∫ bits, g (drop z,bits) ∂ν := by
      simp only [g,rootedZeroNamedWindow,hk]
      exact hn (test (drop z))
    exact heq.symm

theorem rootedVanishingCuts_windows_integral_tendsto {J : Type*} [Fintype J]
    (hr : Function.Injective rank) (hb : 1 < b) (p : ℝ)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) lineCap trailCap incompleteCap expansion a) = 0)
    (potential : J → Bool) (a : J → State d) (axis : J → Fin d) (order : J → ℕ) (coeff : J → ℕ → ℝ)
    (rates : ℕ → I) (hrates : Tendsto (fun n => (rates n : ℝ)) atTop (𝓝 0))
    (test : (J → ℝ) → ℝ) (htest : Measurable test) (C : ℝ)
    (hC : ∀ u, ‖test u‖ ≤ C) :
    Tendsto (fun n => ∫ z, test (fun j => rootedFiniteNamedWindow (B := B)
        lineCap trailCap incompleteCap expansion rank hr n (potential j) (a j) (axis j) (order j) (coeff j) z)
        ∂rootedSignedLaw b d p (rates n)) atTop
      (𝓝 (∫ z, test (fun j => rootedZeroNamedWindow (B := B)
        lineCap trailCap incompleteCap expansion rank (potential j) (a j) (axis j) (order j) (coeff j) z)
        ∂rootedZeroSignedLaw b d p)) :=
  rootedVanishingCuts_geometry_windows_integral_tendsto (B := B)
    lineCap trailCap incompleteCap expansion rank hr hb p hmiss potential a axis order coeff
    rates hrates (fun _ => test) (htest.comp measurable_snd) C (fun _ => hC)

theorem rates_extend_strictMono (rates : ℕ → I)
    (hrates : Tendsto (fun n => (rates n : ℝ)) atTop (𝓝 0))
    (height : ℕ → ℕ) (hheight : StrictMono height) :
    ∃ ext : ℕ → I, (∀ n, ext (height n) = rates n) ∧
      Tendsto (fun n => (ext n : ℝ)) atTop (𝓝 0) := by
  let ext (j : ℕ) : I := if j ∈ Set.range height then rates (Function.invFun height j) else 0
  have hAgree (n : ℕ) : ext (height n) = rates n := by
    simp only [ext,ite_eq_left (Set.mem_range_self n), Function.leftInverse_invFun hheight.injective n]
  refine ⟨ext,hAgree,Metric.tendsto_atTop.mpr ?_⟩
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hrates ε hε
  refine ⟨height N,?_⟩
  intro j hj
  by_cases h : j ∈ Set.range height
  · obtain ⟨n,rfl⟩ := h
    rw [hAgree]
    exact hN n (hheight.le_iff_le.mp hj)
  · rw [show ext j = 0 by exact ite_eq_right h]
    simpa using hε

/-- Read the genuinely infinite positive-rate window at each rate.
A deterministic diagonal of exhausting boxes identifies its
vanishing-rate joint law with the actual uncut windows. -/
theorem rootedInfiniteGeometryWindows_integral_tendsto_zero {J : Type*} [Fintype J]
    (hr : Function.Injective rank) (hb : 1 < b) (p : ℝ)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) lineCap trailCap incompleteCap expansion a) = 0)
    (a : J → State d) (axis : J → Fin d) (order : J → ℕ) (coeff : J → ℕ → ℝ)
    (rates : ℕ → I) (hpos : ∀ n, 0 < (rates n : ℝ))
    (hrates : Tendsto (fun n => (rates n : ℝ)) atTop (𝓝 0))
    (test : RootedZeroCutSample b d → (J → ℝ) → ℝ) (htest : Measurable (Function.uncurry test)) (C : ℝ)
    (hC : ∀ z u, ‖test z u‖ ≤ C) :
    Tendsto (fun n => ∫ z, test (forgetRootedCuts z) (fun j => rootedInfinitePolynomialAt (B := B)
        lineCap trailCap incompleteCap expansion rank (a j) (axis j) (order j) (coeff j) z)
        ∂rootedSignedLaw b d p (rates n)) atTop
      (𝓝 (∫ z, test z.1 (fun j => rootedZeroPolynomialAt (B := B)
        lineCap trailCap incompleteCap expansion rank (a j) (axis j) (order j) (coeff j) z)
        ∂rootedZeroSignedLaw b d p)) := by
  let _ : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  let _ : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let μ n := rootedSignedLaw b d p (rates n)
  let _ (n : ℕ) : IsProbabilityMeasure (μ n) := by unfold μ rootedSignedLaw; infer_instance
  let F (k : ℕ) (z : RootedSignedSample b d) := test (forgetRootedCuts z) (fun j => rootedFinitePolynomialAt (B := B)
    lineCap trailCap incompleteCap expansion rank hr k (a j) (axis j) (order j) (coeff j) z)
  let G (z : RootedSignedSample b d) := test (forgetRootedCuts z) (fun j => rootedInfinitePolynomialAt (B := B)
    lineCap trailCap incompleteCap expansion rank (a j) (axis j) (order j) (coeff j) z)
  let V := ∫ z, test z.1 (fun j => rootedZeroPolynomialAt (B := B) (b := b)
    lineCap trailCap incompleteCap expansion rank (a j) (axis j) (order j) (coeff j) z)
    ∂rootedZeroSignedLaw b d p
  have hF (k : ℕ) : Measurable (F k) := htest.comp (measurable_forgetRootedCuts.prodMk (measurable_pi_iff.mpr fun j =>
    measurable_rootedFinitePolynomialAt (B := B) lineCap trailCap incompleteCap expansion rank hr
      k (a j) (axis j) (order j) (coeff j)))
  have hfixed (n : ℕ) : Tendsto (fun k => ∫ z, F k z ∂μ n) atTop (𝓝 (∫ z, G z ∂μ n)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => C)
    · exact fun k => (hF k).aestronglyMeasurable
    · exact integrable_const _
    · exact fun _ => Eventually.of_forall fun _ => hC _ _
    · have hlocal (j : J) := rootedPolynomialAt_eventually_eq (B := B)
        lineCap trailCap incompleteCap expansion rank hr hb p (rates n) (hpos n)
        (a j) (axis j) (order j) (coeff j)
      filter_upwards [ae_all_iff.mpr hlocal] with z hz
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_all.mpr hz] with k hk
      exact congrArg (test (forgetRootedCuts z)) (funext hk).symm
  have hε (n : ℕ) : 0 < (1 / ((n : ℝ) + 1)) := by positivity
  choose cutoff hcutoff using fun n => Metric.tendsto_atTop.mp (hfixed n) _ (hε n)
  let height : ℕ → ℕ := fun n => Nat.rec (cutoff 0) (fun j prev => max (prev+1) (cutoff (j+1))) n
  have hheight : StrictMono height := by
    apply strictMono_nat_of_lt_succ
    intro n
    exact (Nat.lt_succ_self _).trans_le (le_max_left _ _)
  have hcut n : cutoff n ≤ height n := by
    cases n
    · exact le_rfl
    · exact le_max_right _ _
  obtain ⟨ext,hExt,hExtlim⟩ := rates_extend_strictMono rates hrates height hheight
  have hv := rootedVanishingCuts_geometry_windows_integral_tendsto (B := B)
    lineCap trailCap incompleteCap expansion rank hr hb p hmiss (fun _ : J => false)
    a axis order coeff ext hExtlim test htest C hC
  have hv' : Tendsto (fun n => ∫ z, F (height n) z ∂μ n) atTop (𝓝 V) := by
    simpa only [Function.comp_def,F,V,μ,hExt,rootedFiniteNamedWindow,finiteNamedWindow,
      rootedFinitePolynomialAt,rootedZeroNamedWindow,zeroNamedWindow,rootedZeroPolynomialAt,
      Bool.false_eq_true,ite_false] using hv.comp hheight.tendsto_atTop
  have hsmall : Tendsto (fun n : ℕ => 1 / ((n : ℝ)+1)) atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    simp only [one_div]
    change Tendsto ((fun n : ℕ => (n : ℝ)+1)⁻¹) atTop (𝓝 0)
    exact h.inv_tendsto_atTop
  have hdist : Tendsto (fun n => dist (∫ z, F (height n) z ∂μ n) (∫ z, G z ∂μ n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsmall
      (Eventually.of_forall fun _ => dist_nonneg)
      (Eventually.of_forall fun n => (hcutoff n (height n) (hcut n)).le)
  exact hv'.congr_dist hdist

theorem rootedInfiniteWindows_integral_tendsto_zero {J : Type*} [Fintype J]
    (hr : Function.Injective rank) (hb : 1 < b) (p : ℝ)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) lineCap trailCap incompleteCap expansion a) = 0)
    (a : J → State d) (axis : J → Fin d) (order : J → ℕ) (coeff : J → ℕ → ℝ)
    (rates : ℕ → I) (hpos : ∀ n, 0 < (rates n : ℝ))
    (hrates : Tendsto (fun n => (rates n : ℝ)) atTop (𝓝 0))
    (test : (J → ℝ) → ℝ) (htest : Measurable test) (C : ℝ)
    (hC : ∀ u, ‖test u‖ ≤ C) :
    Tendsto (fun n => ∫ z, test (fun j => rootedInfinitePolynomialAt (B := B)
        lineCap trailCap incompleteCap expansion rank (a j) (axis j) (order j) (coeff j) z)
        ∂rootedSignedLaw b d p (rates n)) atTop
      (𝓝 (∫ z, test (fun j => rootedZeroPolynomialAt (B := B)
        lineCap trailCap incompleteCap expansion rank (a j) (axis j) (order j) (coeff j) z)
        ∂rootedZeroSignedLaw b d p)) :=
  rootedInfiniteGeometryWindows_integral_tendsto_zero (B := B)
    lineCap trailCap incompleteCap expansion rank hr hb p hmiss a axis order coeff rates hpos hrates
    (fun _ => test) (htest.comp measurable_snd) C (fun _ => hC)

end LorentzMirror.Homogenization
