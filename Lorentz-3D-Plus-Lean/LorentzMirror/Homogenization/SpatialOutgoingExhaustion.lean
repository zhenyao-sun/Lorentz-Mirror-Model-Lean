import LorentzMirror.Homogenization.SpatialSignedWindowLaw

open Filter MeasureTheory
open scoped Classical Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]
variable (L M K slope : ℝ) (rank : State d → ℕ)

local instance : MeasurableSpace (RootedGraphReadout d) := ⊤

noncomputable def rootedInfiniteOutgoing (a : State d) (z : RootedSignedSample b d) : Bool :=
  let g := rootedGraphReport (B := B) L M K slope rank z
  decide (a.2 ∈ reportedActiveCorePorts g a.1) && (g a).2.2.2.1

theorem measurable_rootedInfiniteOutgoing (a : State d) :
    Measurable (rootedInfiniteOutgoing (B := B) (b := b) L M K slope rank a) := by
  let g := rootedGraphReport (B := B) (b := b) L M K slope rank
  have hg := measurable_rootedGraphReport (B := B) (b := b) L M K slope rank
  have hm : Measurable (fun z => (g z a).2.2.2.1) :=
    (measurable_of_countable (fun r : RootedGraphReadout d => r.2.2.2.1)).comp
      ((measurable_pi_apply a).comp hg)
  let F (z : RootedSignedSample b d) := if a.2 ∈ reportedActiveCorePorts (g z) a.1 then true else false
  have hF : Measurable F :=
    measurable_const.ite (hg (measurableSet_reportedActiveCorePort a.1 a.2)) measurable_const
  have he : rootedInfiniteOutgoing (B := B) L M K slope rank a =
      (fun z => F z && (g z a).2.2.2.1) := by
    funext z
    change (decide (a.2 ∈ reportedActiveCorePorts (g z) a.1) && (g z a).2.2.2.1) = _
    by_cases h : a.2 ∈ reportedActiveCorePorts (g z) a.1 <;> simp [F,h]
  rw [he]
  exact (measurable_of_countable (Function.uncurry Bool.and)).comp (hF.prodMk hm)

private theorem outgoing_cutSection
    (hr : Function.Injective rank) (ξ : Fin d × ℕ → Fin b)
    (η : Site d → Bool × Matching d) (bits : State d → Bool)
    (rate : I) (hpos : 0 < (rate : ℝ))
    (hex : ∀ x, ∀ᶠ n in atTop, x ∈ digitRootBox B (fun j k => ξ (j,k)) n)
    (a : State d) :
    ∀ᵐ cut ∂latticeCutLaw d rate, ∀ᶠ n in atTop,
      rootedFiniteOutgoing (B := B) L M K slope rank hr n a ((ξ,η,cut),bits) =
      rootedInfiniteOutgoing (B := B) L M K slope rank a ((ξ,η,cut),bits) := by
  filter_upwards [finiteRootedGraphAt_eventually_eq (B := B) L M K slope rank hr ξ η bits rate hpos hex,
    markedGridCore_eventually_ae (B := B) L M K slope
      (fun x => (η x).1) (fun x => (η x).2) (fun j k => ξ (j,k))
      (NeZero.pos b) rate hpos hex] with cut hReport hK
  let z : RootedSignedSample b d := ((ξ,η,cut),bits)
  let g := rootedGraphReport (B := B) L M K slope rank z
  let V n := rootedCurrentVolume (B := B) n z
  let core n := rootedCurrentCore (B := B) L M K slope n z
  let s n := rootedCurrentSigns (B := B) rank hr n z
  filter_upwards [hex a.1, hReport a, hK a.1] with n hx h he
  have hval : a.1 ∈ (V n).sites := hx
  have ha := congrArg (fun r : RootedGraphReadout d => r.2.2.1) h
  have ho := congrArg (fun r : RootedGraphReadout d => r.2.2.2.1) h
  change (finiteRootedGraphAt (V n) (sampleMatching z.1) (s n) (core n) (sampleMark z.1) a).2.2.1 =
    (g a).2.2.1 at ha
  change (finiteRootedGraphAt (V n) (sampleMatching z.1) (s n) (core n) (sampleMark z.1) a).2.2.2.1 =
    (g a).2.2.2.1 at ho
  simp only [finiteRootedGraphAt, dite_eq_left hval] at ha ho
  have hk : a.1 ∈ core n ↔ a.1 ∈ reportedCore g := he.trans (by
    rw [reportedCore_eq_rootedInfiniteCore (B := B) L M K slope rank z a.2]
    rfl)
  have hg : a.2 ∈ finiteCurrentPorts (V n) (sampleMatching z.1) (s n) (core n) a.1 ↔
      a.2 ∈ reportedActiveCorePorts g a.1 := by
    simp only [finiteCurrentPorts, reportedActiveCorePorts, Finset.mem_filter, Finset.mem_univ,
      true_and, hk, ← ha, decide_eq_true_eq]
  change decide (a.2 ∈ finiteCurrentPorts (V n) (sampleMatching z.1) (s n) (core n) a.1 ∧
      ((V n).exposureBoxOrientation (sampleMatching z.1) (s n)).outward a) =
    (decide (a.2 ∈ reportedActiveCorePorts g a.1) && (g a).2.2.2.1)
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Bool.and_eq_true, hg, ← ho]

/-- Positive-rate exhaustion preserves the same realized outgoing
indicator used in the joint vanishing-cut finite-window comparison. -/
theorem rootedOutgoingAt_eventually_eq (hr : Function.Injective rank)
    (hb : 1 < b) (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ)) (a : State d) :
    ∀ᵐ z ∂rootedSignedLaw b d p rate, ∀ᶠ n in atTop,
      rootedFiniteOutgoing (B := B) L M K slope rank hr n a z =
      rootedInfiniteOutgoing (B := B) L M K slope rank a z := by
  let F n := rootedFiniteOutgoing (B := B) (b := b) L M K slope rank hr n a
  let G := rootedInfiniteOutgoing (B := B) (b := b) L M K slope rank a
  have hE : MeasurableSet {z | ∀ᶠ n in atTop, F n z = G z} := by
    rw [show {z | ∀ᶠ n in atTop, F n z = G z} =
        ⋃ k : ℕ, ⋂ n : ℕ, ⋂ _ : k ≤ n, {z | F n z = G z} by ext z; simp [eventually_atTop]]
    exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
      measurableSet_eq_fun (measurable_rootedFiniteOutgoing (B := B) L M K slope rank hr n a)
        (measurable_rootedInfiniteOutgoing (B := B) L M K slope rank a)
  let D := gridDigitLaw b d
  let E := markedEnvironmentLaw d p
  let T := commonSignLaw d
  let _ : IsProbabilityMeasure D := by unfold D gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure E := by unfold E markedEnvironmentLaw; infer_instance
  let _ : IsProbabilityMeasure T := by unfold T commonSignLaw; infer_instance
  let hmap := cutLastCurrent_preserves (b := b) (d := d) p rate
  change ∀ᵐ z ∂_, ∀ᶠ n in atTop, F n z = G z
  rw [← hmap.map_eq]
  apply (ae_map_iff hmap.measurable.aemeasurable hE).mpr
  apply (Measure.ae_prod_iff_ae_ae (hmap.measurable hE)).mpr
  have hd := (Measure.quasiMeasurePreserving_fst (μ := D.prod E) (ν := T)).ae
    ((Measure.quasiMeasurePreserving_fst (μ := D) (ν := E)).ae
      (digitRootBox_exhausts_ae (B := B) (d := d) hb (NeZero.pos B)))
  filter_upwards [hd] with z hbox
  exact outgoing_cutSection (B := B) L M K slope rank hr z.1.1 z.1.2 z.2 rate hpos hbox a

/-- Joint signed and geometric local tests converge on the actual
infinite positive-rate charts by fixed-rate exhaustion and a diagonal
choice of box heights. -/
theorem rootedInfiniteSignedWindows_integral_tendsto_zero {J P : Type*} [Fintype J] [Fintype P]
    (hr : Function.Injective rank) (hb : 1 < b) (p : ℝ)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K slope a) = 0)
    (a : J → State d) (axis : J → Fin d) (order : J → ℕ) (coeff : J → ℕ → ℝ)
    (probe : P → State d) (rates : ℕ → I) (hpos : ∀ n, 0 < (rates n : ℝ))
    (hrates : Tendsto (fun n => (rates n : ℝ)) atTop (𝓝 0))
    (test : RootedZeroCutSample b d → ((J → ℝ) × (P → Bool)) → ℝ) (htest : Measurable (Function.uncurry test)) (C : ℝ)
    (hC : ∀ z u, ‖test z u‖ ≤ C) :
    Tendsto (fun n => ∫ z, test (forgetRootedCuts z) ((fun j => rootedInfinitePolynomialAt (B := B)
        L M K slope rank (a j) (axis j) (order j) (coeff j) z),
        (fun k => rootedInfiniteOutgoing (B := B) L M K slope rank (probe k) z))
        ∂rootedSignedLaw b d p (rates n)) atTop
      (𝓝 (∫ z, test z.1 ((fun j => rootedZeroPolynomialAt (B := B)
        L M K slope rank (a j) (axis j) (order j) (coeff j) z),
        (fun k => rootedZeroOutgoing (B := B) L M K slope rank (probe k) z))
        ∂rootedZeroSignedLaw b d p)) := by
  let _ : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  let _ : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let μ n := rootedSignedLaw b d p (rates n)
  let _ (n : ℕ) : IsProbabilityMeasure (μ n) := by unfold μ rootedSignedLaw; infer_instance
  let F (k : ℕ) (z : RootedSignedSample b d) := test (forgetRootedCuts z) ((fun j => rootedFinitePolynomialAt (B := B)
    L M K slope rank hr k (a j) (axis j) (order j) (coeff j) z),
    (fun l => rootedFiniteOutgoing (B := B) L M K slope rank hr k (probe l) z))
  let G (z : RootedSignedSample b d) := test (forgetRootedCuts z) ((fun j => rootedInfinitePolynomialAt (B := B)
    L M K slope rank (a j) (axis j) (order j) (coeff j) z),
    (fun k => rootedInfiniteOutgoing (B := B) L M K slope rank (probe k) z))
  let V := ∫ z, test z.1 ((fun j => rootedZeroPolynomialAt (B := B) (b := b)
    L M K slope rank (a j) (axis j) (order j) (coeff j) z),
    (fun k => rootedZeroOutgoing (B := B) L M K slope rank (probe k) z))
    ∂rootedZeroSignedLaw b d p
  have hF (k : ℕ) : Measurable (F k) := htest.comp (measurable_forgetRootedCuts.prodMk
    ((measurable_pi_iff.mpr fun j => measurable_rootedFinitePolynomialAt (B := B) L M K slope rank hr
      k (a j) (axis j) (order j) (coeff j)).prodMk
      (measurable_pi_iff.mpr fun l => measurable_rootedFiniteOutgoing (B := B) L M K slope rank hr k (probe l))))
  have hfixed (n : ℕ) : Tendsto (fun k => ∫ z, F k z ∂μ n) atTop (𝓝 (∫ z, G z ∂μ n)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => C)
    · exact fun k => (hF k).aestronglyMeasurable
    · exact integrable_const _
    · exact fun _ => Eventually.of_forall fun _ => hC _ _
    · have hlocal (j : J) := rootedPolynomialAt_eventually_eq (B := B)
        L M K slope rank hr hb p (rates n) (hpos n)
        (a j) (axis j) (order j) (coeff j)
      have hp (l : P) := rootedOutgoingAt_eventually_eq (B := B) L M K slope rank hr hb p
        (rates n) (hpos n) (probe l)
      filter_upwards [ae_all_iff.mpr hlocal, ae_all_iff.mpr hp] with z hz hzp
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_all.mpr hz, eventually_all.mpr hzp] with k hk hkp
      exact congrArg (test (forgetRootedCuts z)) (Prod.ext (funext hk).symm (funext hkp).symm)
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
  have hv := rootedVanishingCuts_signedWindows_integral_tendsto (B := B)
    L M K slope rank hr hb p hmiss (fun _ : J => false)
    a axis order coeff probe ext hExtlim test htest C hC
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

end LorentzMirror.Homogenization
