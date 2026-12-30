import LorentzMirror.Homogenization.ZeroCutPolynomialLaw
import LorentzMirror.Homogenization.RootedZeroCutLongJumpLaw

open Filter MeasureTheory ProbabilityTheory
open scoped Classical BigOperators ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]

abbrev RootedZeroSignedSample (b d : ℕ) := RootedZeroCutSample b d × (State d → Bool)

noncomputable def rootedZeroSignedLaw (b d : ℕ) [NeZero b] (p : ℝ) :
    Measure (RootedZeroSignedSample b d) :=
  ((gridDigitLaw b d).prod (markedEnvironmentLaw d p)).prod (commonSignLaw d)

def embedRootedZero (z : RootedZeroSignedSample b d) : RootedSignedSample b d :=
  ((z.1.1,z.1.2,fun _ => false),z.2)

theorem measurable_embedRootedZero : Measurable (embedRootedZero (b := b) (d := d)) :=
  ((measurable_fst.comp measurable_fst).prodMk
    ((measurable_snd.comp measurable_fst).prodMk measurable_const)).prodMk measurable_snd

theorem latticeCutLaw_zero_eq_dirac :
    latticeCutLaw d (0 : I) = Measure.dirac (fun _ => false) := by
  unfold latticeCutLaw
  simp only [bernoulliMeasure_zero,Measure.infinitePi_dirac]

theorem embedRootedZero_preserves (p : ℝ) :
    MeasurePreserving (embedRootedZero (b := b) (d := d)) (rootedZeroSignedLaw b d p)
      (rootedSignedLaw b d p 0) := by
  let μ := markedEnvironmentLaw d p
  let _ : IsProbabilityMeasure μ := by unfold μ markedEnvironmentLaw; infer_instance
  let _ : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  have h : MeasurePreserving (fun f : Site d → Bool × Matching d => (f,fun _ : PhysicalBond d => false))
      μ (markedCutSampleLaw d p 0) := by
    refine ⟨measurable_id.prodMk measurable_const,?_⟩
    rw [markedCutSampleLaw,latticeCutLaw_zero_eq_dirac,Measure.prod_dirac]
  exact ((MeasurePreserving.id (gridDigitLaw b d)).prod h).prod
    (MeasurePreserving.id (commonSignLaw d))

def zeroSampleCore (lineCap trailCap incompleteCap expansion : ℝ)
    (z : RootedZeroCutSample b d) : Set (Site d) :=
  {x | ∀ᶠ n in atTop, x ∈ finiteMarkedGridCore (B := B) lineCap trailCap incompleteCap
    expansion (fun y => (z.2 y).1) (fun y => (z.2 y).2) (fun j k => z.1 (j,k))
    (fun _ => false) n}

theorem measurableSet_zeroSampleCore (lineCap trailCap incompleteCap expansion : ℝ) (x : Site d) :
    MeasurableSet {z : RootedZeroCutSample b d |
      x ∈ zeroSampleCore (B := B) lineCap trailCap incompleteCap expansion z} := by
  let e (z : RootedZeroCutSample b d) : RootedGridSample b d := (z.1,z.2,fun _ => false)
  have hm : Measurable e := measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
  let H (n : ℕ) := e ⁻¹' {z : RootedGridSample b d | x ∈ finiteMarkedGridCore (B := B)
    lineCap trailCap incompleteCap expansion (sampleMark z) (sampleMatching z)
    (sampleDigits z) (sampleCut z) n}
  have hh (n : ℕ) : MeasurableSet (H n) :=
    hm (measurableSet_finiteMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion n x)
  have he : {z : RootedZeroCutSample b d |
      x ∈ zeroSampleCore (B := B) lineCap trailCap incompleteCap expansion z} =
      ⋃ k : ℕ, ⋂ n : ℕ, ⋂ _ : k ≤ n, H n := by
    ext z
    simp [H,e,zeroSampleCore,sampleCut,eventually_atTop]
    rfl
  rw [he]
  exact MeasurableSet.iUnion fun k => MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => hh n

theorem zeroSampleCore_eq_of_exhaustion (lineCap trailCap incompleteCap expansion : ℝ)
    (z : RootedZeroCutSample b d)
    (hex : ∀ x, ∀ᶠ n in atTop, x ∈ digitRootBox B (fun j k => z.1 (j,k)) n) :
    zeroSampleCore (B := B) lineCap trailCap incompleteCap expansion z =
      zeroCutMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion
        (fun y => (z.2 y).1) (fun y => (z.2 y).2) (fun j k => z.1 (j,k)) := by
  ext x
  have he := zeroCutMarkedGridCore_eventually lineCap trailCap incompleteCap expansion
    (fun y => (z.2 y).1) (fun y => (z.2 y).2) (NeZero.pos b) (fun j k => z.1 (j,k))
    (fun _ _ => false) hex (fun _ => Eventually.of_forall fun _ => rfl) x
  constructor
  · intro h
    exact eventually_const.mp (h.mp (he.mono fun _ e => e.mp))
  · intro h
    exact he.mono fun _ e => e.mpr h

variable (lineCap trailCap incompleteCap expansion : ℝ) (rank : State d → ℕ)

noncomputable def rootedZeroPolynomialAt (a : State d) (i : Fin d)
    (N : ℕ) (coeff : ℕ → ℝ) (z : RootedZeroSignedSample b d) : ℝ :=
  let ω : Environment d := fun x => (z.1.2 x).2
  zeroPolynomialCurrent ω (zeroSampleCore (B := B) lineCap trailCap incompleteCap expansion z.1)
    (zeroPathForward rank z.2 ω) a i N coeff

noncomputable def rootedZeroNamedWindow (potential : Bool) (a : State d) (i : Fin d)
    (N : ℕ) (coeff : ℕ → ℝ) (z : RootedZeroSignedSample b d) : ℝ :=
  let ω : Environment d := fun x => (z.1.2 x).2
  zeroNamedWindow ω (zeroSampleCore (B := B) lineCap trailCap incompleteCap expansion z.1)
    (zeroPathForward rank z.2 ω) potential a i N coeff

noncomputable def rootedFiniteNamedWindow (hr : Function.Injective rank)
    (n : ℕ) (potential : Bool) (a : State d) (i : Fin d)
    (N : ℕ) (coeff : ℕ → ℝ) (z : RootedSignedSample b d) : ℝ :=
  finiteNamedWindow (rootedCurrentVolume (B := B) n z) (sampleMatching z.1)
    (rootedCurrentSigns (B := B) rank hr n z)
    (rootedCurrentCore (B := B) lineCap trailCap incompleteCap expansion n z)
    potential a i N coeff

theorem measurable_rootedFiniteNamedWindow (hr : Function.Injective rank)
    (n : ℕ) (potential : Bool) (a : State d) (i : Fin d)
    (N : ℕ) (coeff : ℕ → ℝ) :
    Measurable (rootedFiniteNamedWindow (B := B) (b := b)
      lineCap trailCap incompleteCap expansion rank hr n potential a i N coeff) := by
  cases potential
  · exact measurable_rootedFinitePolynomialAt (B := B) lineCap trailCap incompleteCap
      expansion rank hr n a i N coeff
  · exact measurable_rootedFinitePotential (B := B) lineCap trailCap incompleteCap
      expansion rank hr n i N coeff a.1

local instance : MeasurableSpace (RootedGraphReadout d) := ⊤
local instance : MeasurableSpace (PhysicalDart d) := ⊤
local instance : MeasurableSpace (Option (Port d)) := ⊤
local instance : MeasurableSpace (Option (ℕ × PhysicalDart d)) := ⊤

/-- A zero-cut window read with a supplied observation of the
physical direction at each original port. This permits using the
realized directions directly on their stationary observed law. -/
noncomputable def rootedZeroReadWindow (sign : RootedZeroSignedSample b d → State d → Bool)
    (potential : Bool) (a : State d) (i : Fin d)
    (N : ℕ) (coeff : ℕ → ℝ) (z : RootedZeroSignedSample b d) : ℝ :=
  let ω : Environment d := fun x => (z.1.2 x).2
  zeroNamedWindow ω (zeroSampleCore (B := B) lineCap trailCap incompleteCap expansion z.1)
    (sign z) potential a i N coeff

private noncomputable def zeroGraphReport
    (sign : RootedZeroSignedSample b d → State d → Bool) (z : RootedZeroSignedSample b d) : RootedGraphReport d :=
  fun a => let ω := fun x => (z.1.2 x).2
    (false,(z.1.2 a.1).1,decide (Nonreturning ω a),sign z a,
      if a.1 ∈ zeroSampleCore (B := B) lineCap trailCap incompleteCap expansion z.1
      then none else some (ω a.1 a.2))

private theorem measurable_zeroGraphReport
    (sign : RootedZeroSignedSample b d → State d → Bool) (hsign : ∀ a, Measurable (fun z => sign z a)) :
    Measurable (zeroGraphReport (B := B) (b := b) lineCap trailCap incompleteCap expansion sign) := by
  apply measurable_pi_iff.mpr
  intro a
  let Ω := RootedZeroSignedSample b d
  let ω (z : Ω) : Environment d := fun x => (z.1.2 x).2
  have hω : Measurable ω := measurable_pi_iff.mpr fun x => measurable_snd.comp
    ((measurable_pi_apply x).comp (measurable_snd.comp measurable_fst))
  have hmark : Measurable (fun z : Ω => (z.1.2 a.1).1) :=
    measurable_fst.comp ((measurable_pi_apply a.1).comp (measurable_snd.comp measurable_fst))
  have hn : Measurable (fun z : Ω => decide (Nonreturning (ω z) a)) := by
    have he : (fun z : Ω => decide (Nonreturning (ω z) a)) =
        (fun z => if Nonreturning (ω z) a then true else false) := by
      funext z
      split <;> simp_all
    rw [he]
    exact measurable_const.ite (hω (measurableSet_nonreturning a)) measurable_const
  have hK : MeasurableSet {z : Ω |
      a.1 ∈ zeroSampleCore (B := B) lineCap trailCap incompleteCap expansion z.1} :=
    measurable_fst (measurableSet_zeroSampleCore (B := B) (b := b)
    lineCap trailCap incompleteCap expansion a.1)
  have hp : Measurable (fun z : Ω => (ω z) a.1 a.2) :=
    (measurable_of_countable (fun m : Matching d => m a.2)).comp
      ((measurable_pi_apply a.1).comp hω)
  have hpair : Measurable (fun z : Ω =>
      if a.1 ∈ zeroSampleCore (B := B) lineCap trailCap incompleteCap expansion z.1
      then (none : Option (Port d)) else some (ω z a.1 a.2)) :=
    measurable_const.ite hK ((measurable_of_countable Option.some).comp hp)
  let pack (z : Bool × Bool × Bool × Option (Port d)) : RootedGraphReadout d :=
    (false,z.1,z.2.1,z.2.2.1,z.2.2.2)
  exact (measurable_of_countable pack).comp (hmark.prodMk (hn.prodMk ((hsign a).prodMk hpair)))

theorem measurable_rootedZeroReadWindow
    (sign : RootedZeroSignedSample b d → State d → Bool) (hsign : ∀ a, Measurable (fun z => sign z a))
    (potential : Bool) (a : State d) (i : Fin d) (N : ℕ) (coeff : ℕ → ℝ) :
    Measurable (rootedZeroReadWindow (B := B) (b := b)
      lineCap trailCap incompleteCap expansion sign potential a i N coeff) := by
  let g := zeroGraphReport (B := B) (b := b) lineCap trailCap incompleteCap expansion sign
  have hm := measurable_zeroGraphReport (B := B) (b := b) lineCap trailCap incompleteCap expansion sign hsign
  let read (z : RootedGraphReport d) :=
    if potential then reportedPolynomialPotential z (fun q => (z q).2.2.2.1) i N coeff a.1
    else if a.2 ∈ reportedActiveCorePorts z a.1 then
      ((reportedCurrentEndpoint z (.inl a)).map
        (reportedPolynomialCurrent z (fun q => (z q).2.2.2.1) i N coeff (.inl a))).getD 0
    else 0
  have hread : Measurable read := by
    cases potential
    · simp only [read,Bool.false_eq_true,ite_false]
      exact (measurable_reportedPhysicalPolynomialCurrent_at i N coeff (.inl a)).ite
        (measurableSet_reportedActiveCorePort a.1 a.2) measurable_const
    · simp only [read,ite_true]
      exact measurable_reportedPolynomialPotential _
        (fun q => (measurable_of_countable (fun r : RootedGraphReadout d => r.2.2.2.1)).comp
          (measurable_pi_apply q)) i N coeff a.1
  convert hread.comp hm using 1
  funext z
  let ω : Environment d := fun x => (z.1.2 x).2
  let K := zeroSampleCore (B := B) lineCap trailCap incompleteCap expansion z.1
  have hCore : reportedCore (g z) = K := by
    ext x
    change (∃ p : Port d, (if x ∈ K then none else some (ω x p)) = none) ↔ x ∈ K
    by_cases hx : x ∈ K
    · exact ⟨fun _ => hx,fun _ => ⟨a.2,by simp [hx]⟩⟩
    · simp [hx]
  have hmatch : ∀ x ∉ K, reportedMatching (g z) x = ω x := by
    intro x hx
    have ht : ∃ m : Matching d, ∀ p, (g z (x,p)).2.2.2.2 = some (m p) :=
      ⟨ω x,fun p => by simp [g,zeroGraphReport,K,hx,ω]⟩
    unfold reportedMatching
    rw [dite_eq_left ht]
    apply Subtype.ext
    funext p
    have hp := Classical.choose_spec ht p
    exact Option.some.inj (by simpa [g,zeroGraphReport,K,hx,ω] using hp.symm)
  have hcut : reportedCuts (g z) = fun _ => false := by
    funext e
    simp [reportedCuts,g,zeroGraphReport]
  have hEnd (q : State d) : reportedCurrentEndpoint (g z) (.inl q) = zeroCurrentEndpoint ω K q := by
    unfold reportedCurrentEndpoint zeroCurrentEndpoint
    rw [hCore,hcut]
    have ht : namedTurn (reportedMatching (g z)) K = namedTurn ω K := by
      funext e
      cases e with
      | inl q =>
        by_cases h : q.1 ∈ K
        · simp [namedTurn,h]
        · simp [namedTurn,h,hmatch _ h]
      | inr q => rfl
    have hstep : namedStep (reportedMatching (g z)) (fun _ => false) K =
        namedStep ω (fun _ => false) K := by
      unfold namedStep
      rw [ht]
    unfold namedReturn
    simp only [ht,hstep]
  have hP (x : Site d) : reportedActiveCorePorts (g z) x = zeroCurrentPorts ω K x := by
    simp [reportedActiveCorePorts,zeroCurrentPorts,hCore,g,zeroGraphReport,ω]
  have hOp : reportedGroundedOperator (g z) = zeroCurrentOperator ω K := by
    funext u x
    simp only [reportedGroundedOperator,zeroCurrentOperator,hP,hEnd]
  have hForce : reportedCoordinateForce (g z) (fun q => ((g z) q).2.2.2.1) i =
      zeroCurrentForce ω K (sign z) i := by
    funext x
    simp [reportedCoordinateForce,zeroCurrentForce,hP,hEnd,g,zeroGraphReport,ω]
  cases h : potential
  · simp only [rootedZeroReadWindow,zeroNamedWindow,read,Function.comp_apply,
      h,Bool.false_eq_true,ite_false]
    unfold zeroPolynomialCurrent
    change (if a.2 ∈ zeroCurrentPorts ω K a.1 then _ else _) = (if a.2 ∈ reportedActiveCorePorts (g z) a.1 then _ else _)
    rw [hP]
    split
    · change _ = ((reportedCurrentEndpoint (g z) (.inl a)).map
        (reportedPolynomialCurrent (g z) (fun q => ((g z) q).2.2.2.1) i N coeff (.inl a))).getD 0
      rw [hEnd a]
      unfold reportedPolynomialCurrent reportedPolynomialPotential zeroPolynomialPotential
      rw [hOp,hForce]
      rfl
    · rfl
  · simp only [read,Function.comp_apply,h,ite_true]
    change zeroNamedWindow ω K (sign z) true a i N coeff =
      reportedPolynomialPotential (g z) (fun q => ((g z) q).2.2.2.1) i N coeff a.1
    simp only [zeroNamedWindow,if_true]
    unfold reportedPolynomialPotential zeroPolynomialPotential
    rw [hOp,hForce]

theorem measurable_rootedZeroNamedWindow (hr : Function.Injective rank)
    (potential : Bool) (a : State d) (i : Fin d) (N : ℕ) (coeff : ℕ → ℝ) :
    Measurable (rootedZeroNamedWindow (B := B) (b := b)
      lineCap trailCap incompleteCap expansion rank potential a i N coeff) := by
  let ω (z : RootedZeroSignedSample b d) : Environment d := fun x => (z.1.2 x).2
  have hω : Measurable ω := measurable_pi_iff.mpr fun x => measurable_snd.comp
    ((measurable_pi_apply x).comp (measurable_snd.comp measurable_fst))
  exact measurable_rootedZeroReadWindow (B := B) lineCap trailCap incompleteCap expansion
    (fun z => zeroPathForward rank z.2 (ω z))
    (fun q => (measurable_zeroPathForward rank hr q).comp (hω.prodMk measurable_snd))
    potential a i N coeff

theorem measurable_rootedZeroPolynomialAt (hr : Function.Injective rank)
    (a : State d) (i : Fin d) (N : ℕ) (coeff : ℕ → ℝ) :
    Measurable (rootedZeroPolynomialAt (B := B) (b := b)
      lineCap trailCap incompleteCap expansion rank a i N coeff) :=
  measurable_rootedZeroNamedWindow (B := B) lineCap trailCap incompleteCap expansion
    rank hr false a i N coeff

/-- The absence of missed nonreturning rays implies simultaneous
first hits at all countably many named departures. -/
theorem ae_zeroCore_firstHit_of_miss_null
    (p : ℝ)
    (hm : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) lineCap trailCap incompleteCap expansion a) = 0) :
    ∀ᵐ z ∂(gridDigitLaw b d).prod (markedEnvironmentLaw d p), ∀ a : State d,
      Nonreturning (fun x => (z.2 x).2) a →
      ∃ m : ℕ, (stateAt (fun x => (z.2 x).2) a (m+1)).1 ∈
        zeroCutMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion
          (fun x => (z.2 x).1) (fun x => (z.2 x).2) (fun j k => z.1 (j,k)) ∧
        ∀ k, 0 < k → k ≤ m → (stateAt (fun x => (z.2 x).2) a k).1 ∉
          zeroCutMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion
            (fun x => (z.2 x).1) (fun x => (z.2 x).2) (fun j k => z.1 (j,k)) := by
  let μ := (gridDigitLaw b d).prod (markedEnvironmentLaw d p)
  have hg : ∀ᵐ z ∂μ, ∀ a : State d,
      z ∉ rootedZeroCutMiss (B := B) lineCap trailCap incompleteCap expansion a :=
    ae_all_iff.mpr fun a => ae_iff.mpr (by simpa only [not_not,Set.ofPred_mem_eq] using hm a)
  filter_upwards [hg] with z hz a ha
  let ω : Environment d := fun x => (z.2 x).2
  let K := zeroCutMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion
    (fun x => (z.2 x).1) ω (fun j k => z.1 (j,k))
  have hh : ∃ m, (stateAt ω a (m+1)).1 ∈ K := by
    by_contra! h
    exact hz a ⟨ha,fun k hk => by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      exact h j⟩
  refine ⟨Nat.find hh,Nat.find_spec hh,?_⟩
  intro k hk hm h
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hj := Nat.find_min' hh h
  omega

set_option maxHeartbeats 650000 in
/-- Annealed bounded tests of any finite family of physical polynomial
windows converge on the original zero-cut law. -/
theorem rootedZeroNamedWindows_integral_tendsto {J : Type*} [Fintype J]
    (hr : Function.Injective rank) (hb : 1 < b) (p : ℝ)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) lineCap trailCap incompleteCap expansion a) = 0)
    (potential : J → Bool) (a : J → State d) (axis : J → Fin d) (order : J → ℕ) (coeff : J → ℕ → ℝ)
    (test : (J → ℝ) → ℝ) (htest : Measurable test) (C : ℝ)
    (hC : ∀ u, ‖test u‖ ≤ C) :
    Tendsto (fun n => ∫ z, test (fun j => rootedFiniteNamedWindow (B := B)
        lineCap trailCap incompleteCap expansion rank hr n (potential j) (a j) (axis j) (order j) (coeff j) z)
        ∂rootedSignedLaw b d p 0) atTop
      (𝓝 (∫ z, test (fun j => rootedZeroNamedWindow (B := B)
        lineCap trailCap incompleteCap expansion rank (potential j) (a j) (axis j) (order j) (coeff j) z)
        ∂rootedZeroSignedLaw b d p)) := by
  let μ := (gridDigitLaw b d).prod (markedEnvironmentLaw d p)
  let ν := commonSignLaw d
  let _ : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  let _ : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure ν := by unfold ν commonSignLaw; infer_instance
  let f (n : ℕ) (z : RootedZeroSignedSample b d) := test (fun j =>
    rootedFiniteNamedWindow (B := B) lineCap trailCap incompleteCap expansion rank hr
      n (potential j) (a j) (axis j) (order j) (coeff j) (embedRootedZero z))
  let g (z : RootedZeroSignedSample b d) := test (fun j => rootedZeroNamedWindow (B := B)
    lineCap trailCap incompleteCap expansion rank (potential j) (a j) (axis j) (order j) (coeff j) z)
  have hf (n : ℕ) : Measurable (f n) := htest.comp (measurable_pi_iff.mpr fun j =>
    (measurable_rootedFiniteNamedWindow (B := B) lineCap trailCap incompleteCap expansion rank hr
      n (potential j) (a j) (axis j) (order j) (coeff j)).comp measurable_embedRootedZero)
  have hg : Measurable g := htest.comp (measurable_pi_iff.mpr fun j =>
    measurable_rootedZeroNamedWindow (B := B) lineCap trailCap incompleteCap expansion rank hr
      (potential j) (a j) (axis j) (order j) (coeff j))
  have hfi n : Integrable (f n) (μ.prod ν) :=
    Integrable.of_bound (hf n).aestronglyMeasurable C (Eventually.of_forall fun _ => hC _)
  have hgi : Integrable g (μ.prod ν) :=
    Integrable.of_bound hg.aestronglyMeasurable C (Eventually.of_forall fun _ => hC _)
  have hmap (n : ℕ) : (∫ z, test (fun j => rootedFiniteNamedWindow (B := B) (b := b)
        lineCap trailCap incompleteCap expansion rank hr n (potential j) (a j) (axis j) (order j) (coeff j) z)
      ∂rootedSignedLaw b d p 0) = ∫ z, f n z ∂μ.prod ν := by
    rw [← (embedRootedZero_preserves (b := b) (d := d) p).map_eq]
    exact integral_map measurable_embedRootedZero.aemeasurable
      (htest.comp (measurable_pi_iff.mpr fun j =>
        measurable_rootedFiniteNamedWindow (B := B) lineCap trailCap incompleteCap expansion rank hr
          n (potential j) (a j) (axis j) (order j) (coeff j))).aestronglyMeasurable
  simp_rw [hmap,integral_prod _ (hfi _)]
  change Tendsto (fun n => ∫ z, ∫ bits, f n (z,bits) ∂ν ∂μ) atTop
    (𝓝 (∫ z, g z ∂μ.prod ν))
  rw [integral_prod _ hgi]
  apply tendsto_integral_of_dominated_convergence (fun _ : RootedZeroCutSample b d => C)
  · exact fun n => (hfi n).integral_prod_left.aestronglyMeasurable
  · exact integrable_const _
  · exact fun n => Eventually.of_forall fun z => by
      simpa using (norm_integral_le_of_norm_le_const (μ := ν)
        (Eventually.of_forall fun bits => hC (fun j => rootedFiniteNamedWindow (B := B)
          lineCap trailCap incompleteCap expansion rank hr n (potential j) (a j) (axis j) (order j) (coeff j)
          (embedRootedZero (z,bits)))) )
  · have hbox := (Measure.quasiMeasurePreserving_fst (μ := gridDigitLaw b d)
        (ν := markedEnvironmentLaw d p)).ae
      (digitRootBox_exhausts_ae (B := B) (d := d) hb (NeZero.pos B))
    filter_upwards [hbox,ae_zeroCore_firstHit_of_miss_null lineCap trailCap incompleteCap expansion p hmiss]
      with z hz hfirst
    apply tendsto_const_nhds.congr'
    have he := zeroCut_namedWindows_joint_integral_eventually (B := B) (NeZero.pos b)
      lineCap trailCap incompleteCap expansion (fun y => (z.2 y).1) (fun y => (z.2 y).2)
      (fun j k => z.1 (j,k)) (fun _ _ => false) hz
      (fun _ => Eventually.of_forall fun _ => rfl) hfirst rank hr potential a axis order coeff
    have hk := zeroSampleCore_eq_of_exhaustion (B := B) lineCap trailCap incompleteCap expansion z hz
    filter_upwards [he] with n hn
    have heq :
        (∫ bits, f n (z,bits) ∂ν) = ∫ bits, g (z,bits) ∂ν := by
      simp only [g,rootedZeroNamedWindow,hk]
      exact hn test
    exact heq.symm

theorem rootedZeroWindows_integral_tendsto {J : Type*} [Fintype J]
    (hr : Function.Injective rank) (hb : 1 < b) (p : ℝ)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) lineCap trailCap incompleteCap expansion a) = 0)
    (a : J → State d) (axis : J → Fin d) (order : J → ℕ) (coeff : J → ℕ → ℝ)
    (test : (J → ℝ) → ℝ) (htest : Measurable test) (C : ℝ)
    (hC : ∀ u, ‖test u‖ ≤ C) :
    Tendsto (fun n => ∫ z, test (fun j => rootedFinitePolynomialAt (B := B)
        lineCap trailCap incompleteCap expansion rank hr n (a j) (axis j) (order j) (coeff j) z)
        ∂rootedSignedLaw b d p 0) atTop
      (𝓝 (∫ z, test (fun j => rootedZeroPolynomialAt (B := B)
        lineCap trailCap incompleteCap expansion rank (a j) (axis j) (order j) (coeff j) z)
        ∂rootedZeroSignedLaw b d p)) :=
  rootedZeroNamedWindows_integral_tendsto (B := B) lineCap trailCap incompleteCap expansion
    rank hr hb p hmiss (fun _ : J => false) a axis order coeff test htest C hC

end LorentzMirror.Homogenization
