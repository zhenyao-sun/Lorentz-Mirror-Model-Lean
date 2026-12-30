import LorentzMirror.Homogenization.PositiveObservedGradientShift
import LorentzMirror.Homogenization.SpatialOutgoingExhaustion
import LorentzMirror.Homogenization.StationaryZeroCurrent
import LorentzMirror.Homogenization.ZeroWalkMassTransport
import LorentzMirror.Homogenization.SignedErgodicity.LatticeMeasureAverage

open Filter MeasureTheory
open scoped Classical BigOperators Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention Moments.CutVolume ClippedProbeScale

variable {b d B : ℕ} [NeZero b] [NeZero B]
variable (L M K slope : ℝ)

local instance observedWindowReadoutSpace : MeasurableSpace (RootedGraphReadout d) := ⊤

noncomputable def positiveObservedPolynomial (a : State d) (i : Fin d) (N : ℕ)
    (c : ℕ → ℝ) (z : RootedSignedSample b d) : ℝ :=
  let g := positiveObservedReport (B := B) L M K slope z
  if a.2 ∈ reportedActiveCorePorts g a.1 then
    ((reportedCurrentEndpoint g (.inl a)).map
      (reportedPolynomialCurrent g (fun q => (g q).2.2.2.1) i N c (.inl a))).getD 0
  else 0

theorem measurable_positiveObservedPolynomial (a : State d) (i : Fin d)
    (N : ℕ) (c : ℕ → ℝ) :
    Measurable (positiveObservedPolynomial (B := B) (b := b) L M K slope a i N c) := by
  let hm := measurable_positiveObservedReport (B := B) (b := b) (d := d) L M K slope
  unfold positiveObservedPolynomial
  exact ((measurable_reportedPhysicalPolynomialCurrent_at i N c (.inl a)).comp hm).ite
    (hm (measurableSet_reportedActiveCorePort a.1 a.2)) measurable_const

noncomputable def positiveObservedOutgoing (a : State d) (z : RootedSignedSample b d) : Bool :=
  let g := positiveObservedReport (B := B) L M K slope z
  decide (a.2 ∈ reportedActiveCorePorts g a.1) && (g a).2.2.2.1

theorem positiveObservedOutgoing_eq_chart (a : State d) (z : RootedSignedSample b d) :
    positiveObservedOutgoing (B := B) L M K slope a z =
      decide (a.2 ∈ (reportedWalkChart (positiveObservedReport (B := B) L M K slope z)).outgoing a.1) := by
  unfold positiveObservedOutgoing reportedActiveCorePorts reportedWalkChart
  simp [Bool.and_assoc]

theorem measurable_positiveObservedOutgoing (a : State d) :
    Measurable (positiveObservedOutgoing (B := B) (b := b) L M K slope a) := by
  let g := positiveObservedReport (B := B) (b := b) (d := d) L M K slope
  let hg := measurable_positiveObservedReport (B := B) (b := b) (d := d) L M K slope
  have hcore : Measurable (fun z => decide (a.2 ∈ reportedActiveCorePorts (g z) a.1)) := by
    have hm : Measurable (fun z : RootedSignedSample b d =>
        if a.2 ∈ reportedActiveCorePorts (g z) a.1 then true else false) :=
      measurable_const.ite (hg (measurableSet_reportedActiveCorePort a.1 a.2)) measurable_const
    convert hm using 1
    funext z
    change decide (a.2 ∈ reportedActiveCorePorts (g z) a.1) =
      (if a.2 ∈ reportedActiveCorePorts (g z) a.1 then true else false)
    by_cases h : a.2 ∈ reportedActiveCorePorts (g z) a.1 <;> simp [h]
  have hdir : Measurable (fun z => (g z a).2.2.2.1) :=
    (measurable_of_countable (fun r : RootedGraphReadout d => r.2.2.2.1)).comp
      ((measurable_pi_apply a).comp hg)
  exact (measurable_of_countable (Function.uncurry Bool.and)).comp (hcore.prodMk hdir)

noncomputable def zeroObservedOutgoing (a : State d) (z : RootedZeroSignedSample b d) : Bool :=
  decide (zeroOutgoing (B := B) L M K slope a z)

theorem measurable_zeroObservedOutgoing (a : State d) :
    Measurable (zeroObservedOutgoing (B := B) (b := b) L M K slope a) := by
  have hm : MeasurableSet {z : RootedZeroSignedSample b d | zeroOutgoing (B := B) L M K slope a z} :=
    (measurableSet_zeroStarMem (B := B) (b := b) L M K slope a).inter
      (measurableSet_eq_fun ((measurable_pi_apply a).comp measurable_snd) measurable_const)
  have hd : Measurable (fun z : RootedZeroSignedSample b d =>
      if zeroOutgoing (B := B) L M K slope a z then true else false) :=
    measurable_const.ite hm measurable_const
  convert hd using 1
  funext z
  by_cases h : zeroOutgoing (B := B) L M K slope a z <;> simp [zeroObservedOutgoing,h]

theorem ae_positiveObservedOutgoing_translate (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ))
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b) :
    ∀ᵐ z ∂positiveObservedLaw b d p rate rank, ∀ q a,
      positiveObservedOutgoing (B := B) L M K slope a (shiftPositiveObserved (B := B) q z) =
        positiveObservedOutgoing (B := B) L M K slope (shiftState (cellOffset B q) a) z := by
  let μ := positiveObservedLaw b d p rate rank
  have heq : ∀ᵐ z ∂μ, ∀ a : State d,
      positiveObservedOutgoing (B := B) L M K slope a z =
        decide (a.2 ∈ (positiveObservedChart (B := B) L M K slope z).outgoing a.1) := by
    apply ae_all_iff.mpr
    intro a
    filter_upwards [ae_positiveObservedReport_chart (B := B) L M K slope p rate hpos rank hb a.2]
      with z hz
    rw [positiveObservedOutgoing_eq_chart,hz]
  have hall : ∀ᵐ z ∂μ, ∀ q, ∀ a : State d,
      positiveObservedOutgoing (B := B) L M K slope a (shiftPositiveObserved (B := B) q z) =
        decide (a.2 ∈ (positiveObservedChart (B := B) L M K slope
          (shiftPositiveObserved (B := B) q z)).outgoing a.1) := by
    apply ae_all_iff.mpr
    intro q
    exact (shiftPositiveObserved_preserves (B := B) p rate hpos hb q rank hr).quasiMeasurePreserving.ae heq
  filter_upwards [heq,hall,ae_positiveObservedChart_shift (B := B) L M K slope p rate hb rank]
    with z hz hs hc
  intro q a
  rw [hs q a,hz _,(hc q).1]
  rfl

theorem ae_zeroObservedOutgoing_translate (p : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (hb : 1 < b) :
    ∀ᵐ z ∂zeroObservedLaw b d p rank, ∀ q a,
      zeroObservedOutgoing (B := B) L M K slope a (shiftZeroObserved (B := B) q z) =
        zeroObservedOutgoing (B := B) L M K slope (shiftState (cellOffset B q) a) z := by
  filter_upwards [(zeroObservedLaw_geometry_preserves (b := b) p rank hr).quasiMeasurePreserving.ae
    (ae_zeroSampleCore_translate (B := B) L M K slope p hb)] with z hz
  intro q a
  let x := cellOffset B q
  let ω : Environment d := fun y => (z.1.2 y).2
  let C := zeroSampleCore (B := B) L M K slope z.1
  have hc : zeroSampleCore (B := B) L M K slope (translateZeroGeometry (B := B) q z.1) =
      (x + ·) ⁻¹' C := Set.ext (hz q)
  apply Bool.eq_iff_iff.mpr
  simp only [zeroObservedOutgoing,decide_eq_true_eq]
  change (a.2 ∈ zeroCurrentPorts (translate x ω)
      (zeroSampleCore (B := B) L M K slope (translateZeroGeometry (B := B) q z.1)) a.1 ∧
        z.2 (shiftState x a) = true) ↔
      (a.2 ∈ zeroCurrentPorts ω C (x+a.1) ∧ z.2 (shiftState x a) = true)
  rw [hc,zeroCurrentPorts_cellTranslate]

/-- Joint window and departure tests on the common observed laws, including
any bounded measurable function of the uncut geometry. -/
theorem observedSpatialWindow_integrals {J P : Type*} [Fintype J] [Fintype P]
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b) (p : ℝ)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K slope a) = 0)
    (a : J → State d) (i : J → Fin d) (ord : J → ℕ) (coeff : J → ℕ → ℝ)
    (probe : P → State d) (rates : ℕ → I) (hpos : ∀ n, 0 < (rates n : ℝ))
    (hlim : Tendsto (fun n => (rates n : ℝ)) atTop (𝓝 0))
    (test : RootedZeroCutSample b d → ((J → ℝ) × (P → Bool)) → ℝ)
    (htest : Measurable (Function.uncurry test)) (C : ℝ) (hC : ∀ z v, ‖test z v‖ ≤ C) :
    Tendsto (fun n => ∫ z, test (forgetRootedCuts z)
      ((fun j => positiveObservedPolynomial (B := B) L M K slope (a j) (i j) (ord j) (coeff j) z),
        (fun j => positiveObservedOutgoing (B := B) L M K slope (probe j) z))
        ∂positiveObservedLaw b d p (rates n) rank) atTop
      (𝓝 (∫ z, test z.1
        ((fun j => observedZeroPolynomial (B := B) L M K slope (a j) (i j) (ord j) (coeff j) z),
         (fun j => zeroObservedOutgoing (B := B) L M K slope (probe j) z))
        ∂zeroObservedLaw b d p rank)) := by
  let f (z : RootedSignedSample b d) := test (forgetRootedCuts z)
    ((fun j => positiveObservedPolynomial (B := B) L M K slope (a j) (i j) (ord j) (coeff j) z),
      (fun j => positiveObservedOutgoing (B := B) L M K slope (probe j) z))
  let g (z : RootedZeroSignedSample b d) := test z.1
    ((fun j => observedZeroPolynomial (B := B) L M K slope (a j) (i j) (ord j) (coeff j) z),
      (fun j => zeroObservedOutgoing (B := B) L M K slope (probe j) z))
  have hf : Measurable f := htest.comp (measurable_forgetRootedCuts.prodMk
    ((measurable_pi_iff.mpr fun j => measurable_positiveObservedPolynomial (B := B)
      L M K slope (a j) (i j) (ord j) (coeff j)).prodMk
      (measurable_pi_iff.mpr fun j => measurable_positiveObservedOutgoing (B := B) L M K slope (probe j))))
  have hg : Measurable g := htest.comp (measurable_fst.prodMk
    ((measurable_pi_iff.mpr fun j => measurable_observedZeroPolynomial (B := B)
      L M K slope (a j) (i j) (ord j) (coeff j)).prodMk
      (measurable_pi_iff.mpr fun j => measurable_zeroObservedOutgoing (B := B) L M K slope (probe j))))
  change Tendsto (fun n => ∫ z, f z ∂positiveObservedLaw b d p (rates n) rank) atTop
    (𝓝 (∫ z, g z ∂zeroObservedLaw b d p rank))
  have hp (n : ℕ) : (∫ z, f z ∂positiveObservedLaw b d p (rates n) rank) =
      ∫ z, f (observePositiveSigns rank z) ∂rootedSignedLaw b d p (rates n) :=
    integral_map (measurable_observePositiveSigns rank).aemeasurable hf.aestronglyMeasurable
  have hz : (∫ z, g z ∂zeroObservedLaw b d p rank) =
      ∫ z, g (observeZeroSigns rank z) ∂rootedZeroSignedLaw b d p :=
    integral_map (measurable_observeZeroSigns rank hr).aemeasurable hg.aestronglyMeasurable
  simp_rw [hp,hz]
  have hzero (z : RootedZeroSignedSample b d) (t : State d) :
      zeroObservedOutgoing (B := B) L M K slope t (observeZeroSigns rank z) =
        rootedZeroOutgoing (B := B) L M K slope rank t z := by
    apply Bool.eq_iff_iff.mpr
    simp only [zeroObservedOutgoing,zeroOutgoing,observeZeroSigns,rootedZeroOutgoing,
      decide_eq_true_eq,Bool.and_eq_true]
    exact ⟨@of_decide_eq_true _ (Classical.propDecidable _), @decide_eq_true _ (Classical.propDecidable _)⟩
  have hfgeom (z : RootedSignedSample b d) : forgetRootedCuts (observePositiveSigns rank z) =
      forgetRootedCuts z := rfl
  have hzgeom (z : RootedZeroSignedSample b d) : (observeZeroSigns rank z).1 = z.1 := rfl
  have hpoly (z : RootedZeroSignedSample b d) (j : J) :
      observedZeroPolynomial (B := B) L M K slope (a j) (i j) (ord j) (coeff j)
        (observeZeroSigns rank z) =
      rootedZeroPolynomialAt (B := B) L M K slope rank (a j) (i j) (ord j) (coeff j) z := rfl
  simpa only [f,g,positiveObservedPolynomial,positiveObservedOutgoing,positiveObservedReport_pullback,
    rootedInfinitePolynomialAt,rootedInfiniteOutgoing,hzero,hfgeom,hzgeom,hpoly] using
    rootedInfiniteSignedWindows_integral_tendsto_zero (B := B) L M K slope rank hr hb p hmiss
      a i ord coeff probe rates hpos hlim test htest C hC

/-- The joint cell tests have their actual limiting L² cost. This also
applies to differences and finite linear combinations of tests. -/
theorem observedSpatialWindow_normSq_integrals {J P : Type*} [Fintype J] [Fintype P]
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b) (p : ℝ)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K slope a) = 0)
    (a : J → State d) (i : J → Fin d) (ord : J → ℕ) (coeff : J → ℕ → ℝ)
    (probe : P → State d) (rates : ℕ → I) (hpos : ∀ n, 0 < (rates n : ℝ))
    (hlim : Tendsto (fun n => (rates n : ℝ)) atTop (𝓝 0))
    (test : RootedZeroCutSample b d → ((J → ℝ) × (P → Bool)) → ℂ)
    (htest : Measurable (Function.uncurry test)) (C : ℝ) (hC : ∀ z v, ‖test z v‖ ≤ C) :
    Tendsto (fun n => ∫ z, ‖test (forgetRootedCuts z)
      ((fun j => positiveObservedPolynomial (B := B) L M K slope (a j) (i j) (ord j) (coeff j) z),
        (fun j => positiveObservedOutgoing (B := B) L M K slope (probe j) z))‖ ^ 2
        ∂positiveObservedLaw b d p (rates n) rank) atTop
      (𝓝 (∫ z, ‖test z.1
        ((fun j => observedZeroPolynomial (B := B) L M K slope (a j) (i j) (ord j) (coeff j) z),
         (fun j => zeroObservedOutgoing (B := B) L M K slope (probe j) z))‖ ^ 2
        ∂zeroObservedLaw b d p rank)) :=
  observedSpatialWindow_integrals (B := B) L M K slope rank hr hb p hmiss a i ord coeff probe
    rates hpos hlim (fun z u => ‖test z u‖ ^ 2) (htest.norm.pow_const 2) (C ^ 2)
    (fun z u => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hC z u) _)

/-- A bounded test of the uncut geometry and finitely many physical
departure labels. The same test is evaluated in both chart laws. -/
theorem observedDepartureBlock_integrals {P : Type*} [Fintype P]
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b) (p : ℝ)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K slope a) = 0)
    (probe : P → State d) (rates : ℕ → I) (hpos : ∀ n, 0 < (rates n : ℝ))
    (hlim : Tendsto (fun n => (rates n : ℝ)) atTop (𝓝 0))
    (test : RootedZeroCutSample b d → (P → Bool) → ℝ)
    (htest : Measurable (Function.uncurry test)) (C : ℝ) (hC : ∀ z v, ‖test z v‖ ≤ C)
    (c : ℝ) (S : Finset (Site d)) :
    let f (z : RootedSignedSample b d) := test (forgetRootedCuts z)
      (fun j => positiveObservedOutgoing (B := B) L M K slope (probe j) z)
    let g (z : RootedZeroSignedSample b d) := test z.1
      (fun j => zeroObservedOutgoing (B := B) L M K slope (probe j) z)
    Tendsto (fun n => ∫ z, |latticeMeasureAverage (shiftPositiveObserved (B := B)) S f z - c|
        ∂positiveObservedLaw b d p (rates n) rank) atTop
      (𝓝 (∫ z, |latticeMeasureAverage (shiftZeroObserved (B := B)) S g z - c|
        ∂zeroObservedLaw b d p rank)) := by
  intro f g
  let probe' (j : S × P) := shiftState (cellOffset B j.1.val) (probe j.2)
  let F (z : RootedZeroCutSample b d) (u : (Empty → ℝ) × (S × P → Bool)) :=
    |((S.card : ℝ)⁻¹) * ∑ q : S, test (translateZeroGeometry (B := B) q.val z)
      (fun j => u.2 (q,j)) - c|
  have hF : Measurable (Function.uncurry F) := by
    have hs : Measurable (fun x : RootedZeroCutSample b d ×
        ((Empty → ℝ) × (S × P → Bool)) =>
        ∑ q : S, test (translateZeroGeometry (B := B) q.val x.1) (fun j => x.2.2 (q,j))) := by
      apply Finset.measurable_sum
      intro q _
      exact htest.comp (((translateZeroGeometry_preserves (B := B) p q.val).measurable.comp
        measurable_fst).prodMk (measurable_pi_iff.mpr fun j =>
          (measurable_pi_apply (q,j)).comp (measurable_snd.comp measurable_snd)))
    simpa only [F,Function.uncurry_def,Real.norm_eq_abs,Pi.mul_apply,Pi.sub_apply] using
      (((measurable_const (a := ((S.card : ℝ)⁻¹))).mul hs).sub
        (measurable_const (a := c))).norm
  have hbound (z : RootedZeroCutSample b d) (u : (Empty → ℝ) × (S × P → Bool)) :
      ‖F z u‖ ≤ |(S.card : ℝ)⁻¹| * (S.card * C) + |c| := by
    have hs : ‖∑ q : S, test (translateZeroGeometry (B := B) q.val z) (fun j => u.2 (q,j))‖ ≤
        (S.card : ℝ) * C := by
      refine (norm_sum_le _ _).trans ?_
      simpa using Finset.sum_le_sum (s := (Finset.univ : Finset S)) (fun q _ =>
        hC (translateZeroGeometry (B := B) q.val z) (fun j => u.2 (q,j)))
    dsimp only [F]
    rw [Real.norm_eq_abs,abs_abs]
    refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
    rw [abs_mul,← Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hs (abs_nonneg _)
  have hv := observedSpatialWindow_integrals (B := B) L M K slope rank hr hb p hmiss
    (J := Empty) Empty.elim Empty.elim Empty.elim Empty.elim probe' rates hpos hlim
    F hF _ hbound
  have hplus (n : ℕ) : (∫ z, F (forgetRootedCuts z) ((fun j => Empty.elim j),
      (fun j => positiveObservedOutgoing (B := B) L M K slope (probe' j) z))
      ∂positiveObservedLaw b d p (rates n) rank) =
      ∫ z, |latticeMeasureAverage (shiftPositiveObserved (B := B)) S f z - c|
        ∂positiveObservedLaw b d p (rates n) rank := by
    apply integral_congr_ae
    filter_upwards [ae_positiveObservedOutgoing_translate (B := B) L M K slope p
      (rates n) (hpos n) rank hr hb] with z hz
    unfold F latticeMeasureAverage
    rw [← Finset.sum_attach S,Finset.attach_eq_univ]
    apply congrArg (fun t : ℝ => |((S.card : ℝ)⁻¹) * t - c|)
    apply Finset.sum_congr rfl
    intro q _
    unfold f
    congr 1
    funext j
    exact (hz q.val (probe j)).symm
  have hzero : (∫ z, F z.1 ((fun j => Empty.elim j),
      (fun j => zeroObservedOutgoing (B := B) L M K slope (probe' j) z))
      ∂zeroObservedLaw b d p rank) =
      ∫ z, |latticeMeasureAverage (shiftZeroObserved (B := B)) S g z - c|
        ∂zeroObservedLaw b d p rank := by
    apply integral_congr_ae
    filter_upwards [ae_zeroObservedOutgoing_translate (B := B) L M K slope p rank hr hb]
      with z hz
    unfold F latticeMeasureAverage
    rw [← Finset.sum_attach S,Finset.attach_eq_univ]
    apply congrArg (fun t : ℝ => |((S.card : ℝ)⁻¹) * t - c|)
    apply Finset.sum_congr rfl
    intro q _
    unfold g
    congr 1
    funext j
    exact (hz q.val (probe j)).symm
  rw [← hzero]
  exact hv.congr hplus

end LorentzMirror.Homogenization
