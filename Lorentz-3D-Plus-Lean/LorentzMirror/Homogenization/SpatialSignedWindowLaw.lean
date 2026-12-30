import LorentzMirror.Homogenization.RootedVanishingCutWindows

open Filter MeasureTheory
open scoped Classical Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]
variable (L M K slope : ℝ) (rank : State d → ℕ)

noncomputable def rootedFiniteOutgoing (hr : Function.Injective rank)
    (n : ℕ) (a : State d) (z : RootedSignedSample b d) : Bool :=
  let V := rootedCurrentVolume (B := B) n z
  let ω := sampleMatching z.1
  let signs := rootedCurrentSigns (B := B) rank hr n z
  let core := rootedCurrentCore (B := B) L M K slope n z
  decide (a.2 ∈ finiteCurrentPorts V ω signs core a.1 ∧
    (V.exposureBoxOrientation ω signs).outward a)

theorem measurable_rootedFiniteOutgoing (hr : Function.Injective rank) (n : ℕ) (a : State d) :
    Measurable (rootedFiniteOutgoing (B := B) (b := b) L M K slope rank hr n a) := by
  apply measurable_to_countable'
  intro k
  let P (z : RootedSignedSample b d) :=
    let V := rootedCurrentVolume (B := B) n z
    let ω := sampleMatching z.1
    let signs := rootedCurrentSigns (B := B) rank hr n z
    let core := rootedCurrentCore (B := B) L M K slope n z
    a.2 ∈ finiteCurrentPorts V ω signs core a.1 ∧ (V.exposureBoxOrientation ω signs).outward a
  have h : MeasurableSet {z | P z} := by
    exact (measurableSet_rootedFiniteCurrentPort (B := B) (b := b) L M K slope rank hr n a).inter
      (measurableSet_rootedFiniteOutward (B := B) (b := b) rank hr n a)
  change MeasurableSet {z | rootedFiniteOutgoing (B := B) L M K slope rank hr n a z = k}
  cases k
  · change MeasurableSet {z | decide (P z) = false}
    simp only [decide_eq_false_iff_not]
    exact h.compl
  · change MeasurableSet {z | decide (P z) = true}
    simpa only [decide_eq_true_eq] using h

noncomputable def rootedZeroOutgoing (a : State d) (z : RootedZeroSignedSample b d) : Bool :=
  let ω : Environment d := fun x => (z.1.2 x).2
  decide (a.2 ∈ zeroCurrentPorts ω (zeroSampleCore (B := B) L M K slope z.1) a.1) &&
    zeroPathForward rank z.2 ω a

theorem measurable_rootedZeroOutgoing (hr : Function.Injective rank) (a : State d) :
    Measurable (rootedZeroOutgoing (B := B) (b := b) L M K slope rank a) := by
  let Ω := RootedZeroSignedSample b d
  let ω (z : Ω) : Environment d := fun x => (z.1.2 x).2
  have hω : Measurable ω := measurable_pi_iff.mpr fun x => measurable_snd.comp
    ((measurable_pi_apply x).comp (measurable_snd.comp measurable_fst))
  have hs : Measurable (fun z : Ω => zeroPathForward rank z.2 (ω z) a) :=
    (measurable_zeroPathForward rank hr a).comp (hω.prodMk measurable_snd)
  have hp : MeasurableSet {z : Ω |
      a.2 ∈ zeroCurrentPorts (ω z) (zeroSampleCore (B := B) L M K slope z.1) a.1} := by
    simp only [zeroCurrentPorts,Finset.mem_filter,Finset.mem_univ,true_and]
    exact (measurable_fst (measurableSet_zeroSampleCore (B := B) (b := b) L M K slope a.1)).inter
      (hω (measurableSet_nonreturning a))
  let F (z : Ω) := if a.2 ∈ zeroCurrentPorts (ω z) (zeroSampleCore (B := B) L M K slope z.1) a.1
    then true else false
  have hF : Measurable F := measurable_const.ite hp measurable_const
  have he : rootedZeroOutgoing (B := B) L M K slope rank a =
      (fun z : Ω => F z && zeroPathForward rank z.2 (ω z) a) := by
    funext z
    change (decide (a.2 ∈ zeroCurrentPorts (ω z)
      (zeroSampleCore (B := B) L M K slope z.1) a.1) && zeroPathForward rank z.2 (ω z) a) = _
    by_cases h : a.2 ∈ zeroCurrentPorts (ω z) (zeroSampleCore (B := B) L M K slope z.1) a.1 <;>
      simp [F,h]
  rw [he]
  exact (measurable_of_countable (Function.uncurry Bool.and)).comp (hF.prodMk hs)

/-- Bounded tests of the original geometry, finite current windows, and
finitely many actual outgoing ports converge jointly. The port signs
and the current windows use the same physical trajectory orientations. -/
theorem rootedVanishingCuts_signedWindows_integral_tendsto
    {J P : Type*} [Fintype J] [Fintype P]
    (hr : Function.Injective rank) (hb : 1 < b) (p : ℝ)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K slope a) = 0)
    (potential : J → Bool) (a : J → State d) (axis : J → Fin d) (order : J → ℕ) (coeff : J → ℕ → ℝ)
    (probe : P → State d) (rates : ℕ → I) (hrates : Tendsto (fun n => (rates n : ℝ)) atTop (𝓝 0))
    (test : RootedZeroCutSample b d → ((J → ℝ) × (P → Bool)) → ℝ)
    (htest : Measurable (Function.uncurry test)) (C : ℝ)
    (hC : ∀ z u, ‖test z u‖ ≤ C) :
    Tendsto (fun n => ∫ z, test (forgetRootedCuts z) ((fun j => rootedFiniteNamedWindow (B := B)
      L M K slope rank hr n (potential j) (a j) (axis j) (order j) (coeff j) z),
      (fun k => rootedFiniteOutgoing (B := B) L M K slope rank hr n (probe k) z))
      ∂rootedSignedLaw b d p (rates n)) atTop
    (𝓝 (∫ z, test z.1 ((fun j => rootedZeroNamedWindow (B := B) L M K slope rank
      (potential j) (a j) (axis j) (order j) (coeff j) z),
      (fun k => rootedZeroOutgoing (B := B) L M K slope rank (probe k) z))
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
  let F (n : ℕ) (z : RootedSignedSample b d) :=
    test (forgetRootedCuts z) ((fun j => rootedFiniteNamedWindow (B := B) L M K slope rank hr
      n (potential j) (a j) (axis j) (order j) (coeff j) z),
      (fun k => rootedFiniteOutgoing (B := B) L M K slope rank hr n (probe k) z))
  let G (z : RootedZeroSignedSample b d) :=
    test z.1 ((fun j => rootedZeroNamedWindow (B := B) L M K slope rank
      (potential j) (a j) (axis j) (order j) (coeff j) z),
      (fun k => rootedZeroOutgoing (B := B) L M K slope rank (probe k) z))
  have hF (n : ℕ) : Measurable (F n) := htest.comp (measurable_forgetRootedCuts.prodMk
    ((measurable_pi_iff.mpr fun j => measurable_rootedFiniteNamedWindow (B := B) L M K slope rank hr
      n (potential j) (a j) (axis j) (order j) (coeff j)).prodMk
      (measurable_pi_iff.mpr fun k => measurable_rootedFiniteOutgoing (B := B) L M K slope rank hr n (probe k))))
  have hG : Measurable G := htest.comp (measurable_fst.prodMk
    ((measurable_pi_iff.mpr fun j => measurable_rootedZeroNamedWindow (B := B) L M K slope rank hr
      (potential j) (a j) (axis j) (order j) (coeff j)).prodMk
      (measurable_pi_iff.mpr fun k => measurable_rootedZeroOutgoing (B := B) L M K slope rank hr (probe k))))
  let f (n : ℕ) := F n ∘ rootedThresholdApply (rates n)
  let g := G ∘ (fun z : RootedThresholdSample b d × (State d → Bool) => (drop z.1,z.2))
  have hf (n : ℕ) : Integrable (f n) (μ.prod ν) :=
    Integrable.of_bound ((hF n).comp (rootedThresholdApply_preserves p (rates n)).measurable).aestronglyMeasurable
      C (Eventually.of_forall fun _ => hC _ _)
  have hg : Integrable g (μ.prod ν) :=
    Integrable.of_bound (hG.comp hdrop'.measurable).aestronglyMeasurable
      C (Eventually.of_forall fun _ => hC _ _)
  change Tendsto (fun n => ∫ z, F n z ∂rootedSignedLaw b d p (rates n)) atTop
    (𝓝 (∫ z, G z ∂rootedZeroSignedLaw b d p))
  have hfmap (n : ℕ) : (∫ z, F n z ∂rootedSignedLaw b d p (rates n)) =
      ∫ z, f n z ∂μ.prod ν := by
    rw [← (rootedThresholdApply_preserves (b := b) (d := d) p (rates n)).map_eq]
    exact integral_map (rootedThresholdApply_preserves (b := b) (d := d) p (rates n)).measurable.aemeasurable
      (hF n).aestronglyMeasurable
  simp_rw [hfmap, integral_prod _ (hf _)]
  rw [← hdrop'.map_eq, integral_map hdrop'.measurable.aemeasurable hG.aestronglyMeasurable]
  change Tendsto (fun n => ∫ z, ∫ bits, f n (z,bits) ∂ν ∂μ) atTop
    (𝓝 (∫ z, g z ∂μ.prod ν))
  rw [integral_prod _ hg]
  apply tendsto_integral_of_dominated_convergence (fun _ : RootedThresholdSample b d => C)
  · exact fun n => (hf n).integral_prod_left.aestronglyMeasurable
  · exact integrable_const _
  · exact fun n => Eventually.of_forall fun z => by
      refine (norm_integral_le_of_norm_le_const (μ := ν) (C := C) ?_).trans (by simp)
      exact Eventually.of_forall fun _ => hC _ _
  · have hbox := (Measure.quasiMeasurePreserving_fst (μ := gridDigitLaw b d)
        (ν := (markedEnvironmentLaw d p).prod (latticeThresholdLaw d))).ae
      (digitRootBox_exhausts_ae (B := B) (d := d) hb (NeZero.pos B))
    have hcuts : ∀ᵐ z ∂μ, ∀ e, ∀ᶠ n in atTop, thresholdCuts (rates n) z.2.2 e = false :=
      (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd).ae
        (ae_thresholdCuts_eventually_false d rates hrates)
    have hfirst := hdrop.quasiMeasurePreserving.ae
      (ae_zeroCore_firstHit_of_miss_null (B := B) L M K slope p hmiss)
    filter_upwards [hbox,hcuts,hfirst] with z hz hc hfirst
    apply tendsto_const_nhds.congr'
    have he := zeroCut_signedNamedWindows_joint_integral_eventually (B := B) (NeZero.pos b)
      L M K slope (fun y => (z.2.1 y).1) (fun y => (z.2.1 y).2)
      (fun j k => z.1 (j,k)) (fun n => thresholdCuts (rates n) z.2.2) hz
      hc hfirst rank hr potential a axis order coeff probe
    have hk := zeroSampleCore_eq_of_exhaustion (B := B) L M K slope (drop z) hz
    filter_upwards [he] with n hn
    have heq : (∫ bits, f n (z,bits) ∂ν) = ∫ bits, g (z,bits) ∂ν := by
      simp only [g,Function.comp_apply,G,rootedZeroNamedWindow,rootedZeroOutgoing,hk]
      exact hn (fun x s => test (drop z) (x,s))
    exact heq.symm

end LorentzMirror.Homogenization
