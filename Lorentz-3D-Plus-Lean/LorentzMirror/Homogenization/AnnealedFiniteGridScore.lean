import LorentzMirror.Homogenization.GridCoreReports
import LorentzMirror.Homogenization.FiniteBoxAssigned
import LorentzMirror.Homogenization.CommonPathSigns
import LorentzMirror.Affine.FirstReturnLabels
import LorentzMirror.Homogenization.PhysicalWalkChart
import LorentzMirror.Homogenization.PhysicalGreenChart
import LorentzMirror.Homogenization.IndependentStoppedScore
import LorentzMirror.Escape.Retention.CompressedPhysicalExitLaw
import LorentzMirror.Homogenization.FairVarianceTransport
import LorentzMirror.Escape.Retention.FairExposureAverage
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators InnerProductSpace

namespace LorentzMirror.Homogenization

noncomputable section

open LorentzMirror.Retention LorentzMirror.Moments

variable {d : ℕ} (V : CutVolume d)
variable (selectCore : BoxFlags V → BoxBits V → Finset (Site d))

private abbrev reportω (a : FairProfile V.sites V.cuts) := profileEnvironment V.sites a.1
private abbrev reportFlags (a : FairProfile V.sites V.cuts) : BoxFlags V := fun x => (a.1 x).1
private abbrev reportCore (a : FairProfile V.sites V.cuts) :=
  selectCore (reportFlags V a) (observedActiveBits V a)
private noncomputable def reportSigns (a : FairProfile V.sites V.cuts) : V.PathSigns (reportω V a) :=
  V.pathSignsOfHalfSigns (reportω V a) a.2
private noncomputable def reportBox (a : FairProfile V.sites V.cuts) :=
  V.exposureBoxOrientation (reportω V a) (reportSigns V a)
private abbrev reportKnown (a : FairProfile V.sites V.cuts) :=
  V.exposureKnown (reportω V a) (reportCore V selectCore a)

private theorem reportBlank (a : FairProfile V.sites V.cuts) (h : validMarkedProfile V a)
    (x : V.sites) (hx : reportFlags V a x = false) :
    reportω V a x.val = Matching.straight d := by
  simpa [reportω,profileEnvironment,x.property] using h x hx

private theorem reportFeasible (a : FairProfile V.sites V.cuts) (h : validMarkedProfile V a) :
    Nonempty ((reportBox V a).ActiveCompletions (reportFlags V a) (reportKnown V selectCore a)) :=
  V.exposure_feasible (reportω V a) (reportSigns V a) (reportCore V selectCore a)
    (reportFlags V a) (reportBlank V a h)

private noncomputable def reportCompression (a : FairProfile V.sites V.cuts)
    (h : validMarkedProfile V a) :=
  (reportBox V a).physicalCompression (reportFlags V a) (reportKnown V selectCore a)
    (reportFeasible V selectCore a h)

/-- A selected localization fibre, with two distinct source labels and
a test of the bounded first-route readout. An omitted fibre contributes
zero to the annealed score. -/
structure FiniteVariancePlan (r : Option (FiniteObservedGrid V)) where
  sample : FairProfile V.sites V.cuts
  valid : validMarkedProfile V sample
  report_eq : finiteObservedGrid V selectCore sample = r
  source₁ : (reportCompression V selectCore sample valid).Label
  source₂ : (reportCompression V selectCore sample valid).Label
  firstSource : (reportCompression V selectCore sample valid).graph.tail source₁ = none
  secondSource : (reportCompression V selectCore sample valid).graph.tail source₂ = none
  distinct : source₁ ≠ source₂
  payoff : (reportCompression V selectCore sample valid).Label → ℂ
  horizon : ℕ
  stop : ∀ P : (reportCompression V selectCore sample valid).graph.AcyclicAssignments,
    traceLabel (P.val.next (reportCompression V selectCore sample valid).graph) source₁ horizon = none
  test : List.Vector (Option (reportCompression V selectCore sample valid).Label) horizon → ℂ

variable {V selectCore}

noncomputable def FiniteVariancePlan.profile {r} (plan : FiniteVariancePlan V selectCore r) :=
  (reportBox V plan.sample).compressedFairProfile (reportFlags V plan.sample)
    (reportKnown V selectCore plan.sample) (reportFeasible V selectCore plan.sample plan.valid)

noncomputable def FiniteVariancePlan.score {r} (plan : FiniteVariancePlan V selectCore r) :=
  fairVarianceScore (reportBox V plan.sample) (reportFlags V plan.sample)
    (reportKnown V selectCore plan.sample) (reportFeasible V selectCore plan.sample plan.valid)
    plan.payoff plan.source₁ plan.source₂ plan.horizon plan.test

theorem FiniteVariancePlan.mem_profile_iff {r} (plan : FiniteVariancePlan V selectCore r)
    (a : FairProfile V.sites V.cuts) :
    a ∈ Finset.univ.map plan.profile ↔ finiteObservedGrid V selectCore a = r := by
  have h := finiteObservedGrid_fibre V selectCore plan.sample plan.valid a
  dsimp only at h
  rw [plan.report_eq] at h
  exact ((reportBox V plan.sample).mem_compressedFairProfile_iff (reportFlags V plan.sample)
    (reportKnown V selectCore plan.sample) (reportFeasible V selectCore plan.sample plan.valid) a).trans h.symm

private noncomputable def finiteGridVarianceScoreFor
    (plans : ∀ r, Option (FiniteVariancePlan V selectCore r))
    (a : FairProfile V.sites V.cuts) (r : Option (FiniteObservedGrid V)) : ℝ :=
  match plans r with
  | none => 0
  | some plan =>
    if h : ∃ X, plan.profile X = a then plan.score (Classical.choose h).1 else 0

noncomputable def finiteGridVarianceScore
    (plans : ∀ r, Option (FiniteVariancePlan V selectCore r))
    (a : FairProfile V.sites V.cuts) : ℝ :=
  finiteGridVarianceScoreFor plans a (finiteObservedGrid V selectCore a)

private theorem finiteGridVarianceScore_at {r} (plan : FiniteVariancePlan V selectCore r)
    (plans : ∀ r, Option (FiniteVariancePlan V selectCore r))
    (hp : plans r = some plan) (X : _) :
    finiteGridVarianceScore plans (plan.profile X) = plan.score X.1 := by
  have h := (plan.mem_profile_iff (plan.profile X)).mp (Finset.mem_map.mpr ⟨X,Finset.mem_univ _,rfl⟩)
  rw [finiteGridVarianceScore,h,finiteGridVarianceScoreFor,hp]
  dsimp only
  let hX : ∃ Y, plan.profile Y = plan.profile X := ⟨X,rfl⟩
  rw [dite_eq_left hX, plan.profile.injective (Classical.choose_spec hX)]

/-- The actual finite fair law satisfies the annealed inequality after
localizing to any family of selected physical graph reports, with a
separately chosen observed-route test on every selected report. -/
theorem finiteGridVariance_annealed_le (p : ℝ)
    (plans : ∀ r, Option (FiniteVariancePlan V selectCore r)) :
    (∑ a : FairProfile V.sites V.cuts, (fairProfileLaw V.sites V.cuts p {a}).toReal *
      finiteGridVarianceScore plans a) ≤ 0 := by
  classical
  letI : Fintype (BoxFlags V) := inferInstance
  letI : Fintype (BoxBits V) := inferInstance
  letI : Fintype (BoxKnown V) := inferInstance
  letI : Fintype (FiniteObservedGrid V) :=
    instFintypeProd (BoxFlags V) (BoxBits V × BoxBits V × BoxKnown V)
  refine (fairProfile_annealed_le_of_fibres V.sites V.cuts p
    (finiteObservedGrid V selectCore) (finiteGridVarianceScore plans) (fun _ => 0) ?_).trans_eq (by simp)
  intro r
  dsimp only
  let F := @Finset.filter (FairProfile V.sites V.cuts)
    (fun a => finiteObservedGrid V selectCore a = r) (fun _ => Classical.propDecidable _) Finset.univ
  have memF (a : FairProfile V.sites V.cuts) :
      a ∈ F ↔ finiteObservedGrid V selectCore a = r :=
    (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) Finset.univ a).trans
      ⟨And.right,fun h => ⟨Finset.mem_univ _,h⟩⟩
  change fairProfileLaw V.sites V.cuts p (F : Set _) ≠ 0 →
    (∑ a ∈ F, ((fairProfileLaw V.sites V.cuts p)[{a} | (F : Set _)]).toReal *
      finiteGridVarianceScore plans a) ≤ 0
  intro hpos
  cases h : plans r with
  | none =>
    apply le_of_eq
    refine Finset.sum_eq_zero fun a ha => ?_
    have hr := (memF a).mp ha
    have : finiteGridVarianceScore plans a = 0 := by
      rw [finiteGridVarianceScore,hr,finiteGridVarianceScoreFor,h]
    rw [this,mul_zero]
  | some plan =>
    have he : F = Finset.univ.map plan.profile :=
      Finset.ext fun a => (memF a).trans (plan.mem_profile_iff a).symm
    rw [he] at hpos ⊢
    rw [Finset.sum_map]
    simp only [finiteGridVarianceScore_at plan plans h]
    have hV := fairJoint_varianceScore_le_zero
      (reportBox V plan.sample) (reportFlags V plan.sample) (reportKnown V selectCore plan.sample)
      (reportFeasible V selectCore plan.sample plan.valid) p hpos plan.source₁ plan.source₂
      plan.firstSource plan.secondSource plan.distinct plan.payoff plan.horizon plan.stop plan.test
    simpa only [FiniteVariancePlan.profile, FiniteVariancePlan.score,
      BoxOrientation.fairJointAtom, Finset.map_singleton, Finset.coe_singleton] using hV

/-- The same annealed localized score on the common marked-field and
terminal-bit sample, with the exact finite fair measure and weighting. -/
theorem finiteGridVariance_common_sample_le (p : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank)
    (plans : ∀ r, Option (FiniteVariancePlan V selectCore r)) :
    (∫ z, finiteGridVarianceScore plans (sharedFairProfile V rank hr z)
      ∂(markedEnvironmentLaw d p).prod (commonSignLaw d)) ≤ 0 := by
  let μ := (markedEnvironmentLaw d p).prod (commonSignLaw d)
  let ν := fairProfileLaw V.sites V.cuts p
  let f := finiteGridVarianceScore plans
  have hF : Measurable f := measurable_of_countable _
  have hm : MeasurePreserving (sharedFairProfile V rank hr) μ ν :=
    ⟨measurable_sharedFairProfile V rank hr,sharedFairProfile_map V rank hr p⟩
  change (∫ z, f (sharedFairProfile V rank hr z) ∂μ) ≤ 0
  rw [← integral_map hm.measurable.aemeasurable hF.aestronglyMeasurable,hm.map_eq]
  rw [integral_fintype (show Integrable f ν from Integrable.of_finite)]
  exact finiteGridVariance_annealed_le p plans

/-- The conditional fibre sum gives the finite localized annealed bound
on the actual marked retained grid and common sign bits. -/
theorem retainedGrid_finiteLocalizedScore_le {B b : ℕ} [NeZero B]
    (digits : Fin d → ℕ → Fin b) (n : ℕ)
    (lineCap trailCap incompleteCap expansion : ℝ) (cut : PhysicalBond d → Bool)
    (p : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank)
    (plans : ∀ r, Option (FiniteVariancePlan (CutVolume.mk (digitRootBox B digits n) cut)
      (retainedGridReportCore (B := B) digits n lineCap trailCap incompleteCap expansion cut) r)) :
    (∫ z, finiteGridVarianceScore plans
      (sharedFairProfile (CutVolume.mk (digitRootBox B digits n) cut) rank hr z)
      ∂(markedEnvironmentLaw d p).prod (commonSignLaw d)) ≤ 0 :=
  finiteGridVariance_common_sample_le p rank hr plans

/-- The physical name of an elementary directed arrow is its departure
dart, including the terminal tag at an incoming cut half. -/
def exposureLabelName {region : Finset (Site d)} {cuts : Set (PhysicalBond d)}
    (B : BoxOrientation region cuts) : B.Label → PhysicalDart d
  | .inl e => .inl e.val
  | .inr e => .inr e.val.val

private noncomputable def reportLabelName (a : FairProfile V.sites V.cuts)
    (ha : validMarkedProfile V a) (e : (reportCompression V selectCore a ha).Label) :
    Option (PhysicalDart d) :=
  ((reportCompression V selectCore a ha).route e).head?.map (exposureLabelName (reportBox V a))


private theorem finiteDartName_label (ω : Environment d) (s : V.PathSigns ω)
    (a : (V.exposureBoxOrientation ω s).Label) :
    finiteDartName V (V.elementaryLabelDart ω s a).val =
      exposureLabelName (V.exposureBoxOrientation ω s) a := by
  cases a <;> rfl

/-- Each observed compressed label names the actual physical first-return
arrow, even when its first dart is a cut half. -/
theorem reportLabelName_eq_physicalArrowName
    (y : FairProfile V.sites V.cuts) (hy : validMarkedProfile V y)
    (hm : ∀ x : V.sites, x.val ∈ reportCore V selectCore y → reportFlags V y x = true)
    (e : (reportCompression V selectCore y hy).Label) :
    let ω := reportω V y
    let s := reportSigns V y
    let K := reportCore V selectCore y
    let J := V.exposureJumpLabelEquiv ω s K (reportFlags V y) (reportBlank V y hy) hm
    reportLabelName (selectCore := selectCore) y hy e =
      some (physicalArrowName V ω K (V.orientationFromSigns ω K s) (J e)) := by
  intro ω s K J
  let S := V.exposureRouteStarts ω s K (reportFlags V y) (reportBlank V y hy)
  have hS : ((reportCompression V selectCore y hy).route e).head? =
      some (S.equiv e).val := S.head_eq e
  rw [reportLabelName,hS]
  change some (exposureLabelName (reportBox V y) (S.equiv e).val) =
    some (physicalArrowName V ω K (V.orientationFromSigns ω K s) (J e))
  congr 1
  change exposureLabelName (reportBox V y) (S.equiv e).val = finiteDartName V (J e).val.val.val
  rw [show (J e).val.val = V.elementaryLabelDart ω s (S.equiv e).val from
    V.exposureJumpLabel_dart ω s K (reportFlags V y) (reportBlank V y hy) hm e]
  exact (finiteDartName_label ω s (S.equiv e).val).symm



/-- The crossed endpoint of a named elementary arrow in a fixed box. -/
noncomputable def reportCrossName (V : CutVolume d) : PhysicalDart d → PhysicalDart d
  | .inl a => if physicalBond a ∈ keptBonds V.sites V.cuts then .inl (reverseState a) else .inr a
  | .inr a => .inl a

private theorem finiteDartName_cross_eq_report (a : V.Dart) :
    finiteDartName V (V.cross a) = reportCrossName V (finiteDartName V a) := by
  cases a with
  | inr t => rfl
  | inl u =>
    by_cases hu : V.IsTerminated u
    · have hk : physicalBond u.state ∉ keptBonds V.sites V.cuts :=
        (V.terminated_iff_not_kept u).mp hu
      rw [CutVolume.cross,dite_eq_left hu]
      change Sum.inr u.state = if physicalBond u.state ∈ keptBonds V.sites V.cuts then _ else _
      rw [if_neg hk]
    · have hk : physicalBond u.state ∈ keptBonds V.sites V.cuts :=
        not_not.mp (fun hn => hu ((V.terminated_iff_not_kept u).mpr hn))
      rw [CutVolume.cross,dite_eq_right hu]
      change Sum.inl _ = if physicalBond u.state ∈ keptBonds V.sites V.cuts then _ else _
      rw [if_pos hk]
      rfl

/-- The report's final elementary label determines the complete named
arrow end, including the individual terminal rather than just its site. -/
theorem reportLabelEnd_eq_physicalArrowEnd
    (y : FairProfile V.sites V.cuts) (hy : validMarkedProfile V y)
    (hm : ∀ x : V.sites, x.val ∈ reportCore V selectCore y → reportFlags V y x = true)
    (e : (reportCompression V selectCore y hy).Label) :
    let ω := reportω V y
    let s := reportSigns V y
    let K := reportCore V selectCore y
    let J := V.exposureJumpLabelEquiv ω s K (reportFlags V y) (reportBlank V y hy) hm
    ((reportCompression V selectCore y hy).route e).getLast?.map
      (fun a => reportCrossName V (exposureLabelName (reportBox V y) a)) =
      some (physicalArrowEnd V ω K (V.orientationFromSigns ω K s) (J e)) := by
  intro ω s K J
  let Z := V.exposureRouteFinal ω s K (reportFlags V y) (reportBlank V y hy)
  have hZ : ((reportCompression V selectCore y hy).route e).getLast? =
      some (Z.last e) := Z.last_eq e
  rw [hZ]
  have he := (V.exposureJumpLabel_firstReturn ω s K (reportFlags V y)
    (reportBlank V y hy) hm e).2
  change (V.reverseJump ω K (J e).val).val =
    (V.alternating ω K).cross (V.elementaryLabelDart ω s (Z.last e)) at he
  change some (reportCrossName V (exposureLabelName (reportBox V y) (Z.last e))) =
    some (finiteDartName V (V.reverseJump ω K (J e).val).val.val)
  rw [he]
  change _ = some (finiteDartName V (V.cross (V.elementaryLabelDart ω s (Z.last e)).val))
  rw [finiteDartName_cross_eq_report,finiteDartName_label]
  rfl

/-- A named prefix is the physical oriented first-return prefix of the
same assignment, with the same end markers. -/
theorem reportTracePrefix_eq_physicalArrowNames
    (y : FairProfile V.sites V.cuts) (hy : validMarkedProfile V y)
    (hm : ∀ x : V.sites, x.val ∈ reportCore V selectCore y → reportFlags V y x = true)
    (a : (reportCompression V selectCore y hy).Label)
    (P : (reportCompression V selectCore y hy).graph.AcyclicAssignments) (n : ℕ) :
    let ω := reportω V y
    let s := reportSigns V y
    let K := reportCore V selectCore y
    let J := V.exposureJumpLabelEquiv ω s K (reportFlags V y) (reportBlank V y hy) hm
    let history := tracePrefix (P.val.next (reportCompression V selectCore y hy).graph) a n
    history.map (fun e => e.bind (reportLabelName (selectCore := selectCore) y hy)) =
      history.map (fun e => e.map (fun b =>
        physicalArrowName V ω K (V.orientationFromSigns ω K s) (J b))) := by
  intro ω s K J history
  apply List.map_congr_left
  intro e _
  cases e with
  | none => rfl
  | some b =>
    exact reportLabelName_eq_physicalArrowName (selectCore := selectCore) y hy hm b



private noncomputable def physicalReportHead (B : BoxOrientation V.sites V.cuts)
    (flags : BoxFlags V) (known : BoxKnown V) (W : Nonempty (B.ActiveCompletions flags known))
    (a : PhysicalDart d) : PhysicalDart d :=
  let C := B.physicalCompression flags known W
  let start (e : C.Label) := (C.route e).head?.map (exposureLabelName B)
  if h : ∃ e, start e = some a then
    ((C.route (Classical.choose h)).getLast?.map
      (fun q => reportCrossName V (exposureLabelName B q))).getD a
  else a

private noncomputable def physicalReportChart (B : BoxOrientation V.sites V.cuts)
    (flags : BoxFlags V) (known : BoxKnown V) (W : Nonempty (B.ActiveCompletions flags known)) :
    PortWalkChart d :=
  let C := B.physicalCompression flags known W
  let start (e : C.Label) := (C.route e).head?.map (exposureLabelName B)
  { outgoing := fun x => Finset.univ.filter fun p => ∃ e, start e = some (.inl (x,p))
    jumpEnd := fun a => physicalReportHead B flags known W (.inl a) }

private theorem physicalReportHead_eq (y : FairProfile V.sites V.cuts)
    (hy : validMarkedProfile V y)
    (hm : ∀ x : V.sites, x.val ∈ reportCore V selectCore y → reportFlags V y x = true)
    (e : (reportCompression V selectCore y hy).Label) (a : PhysicalDart d)
    (ha : reportLabelName (selectCore := selectCore) y hy e = some a) :
    let ω := reportω V y
    let s := reportSigns V y
    let K := reportCore V selectCore y
    let J := V.exposureJumpLabelEquiv ω s K (reportFlags V y) (reportBlank V y hy) hm
    physicalReportHead (reportBox V y) (reportFlags V y) (reportKnown V selectCore y)
      (reportFeasible V selectCore y hy) a =
      physicalArrowEnd V ω K (V.orientationFromSigns ω K s) (J e) := by
  intro ω s K J
  let C := reportCompression V selectCore y hy
  let O := V.orientationFromSigns ω K s
  have he : ∃ e : C.Label, (C.route e).head?.map (exposureLabelName (reportBox V y)) = some a :=
    ⟨e,ha⟩
  change (if h : ∃ e : C.Label, (C.route e).head?.map (exposureLabelName (reportBox V y)) = some a
    then ((C.route (Classical.choose h)).getLast?.map
      (fun q => reportCrossName V (exposureLabelName (reportBox V y) q))).getD a else a) = _
  rw [dif_pos he]
  let b := Classical.choose he
  have hb : reportLabelName (selectCore := selectCore) y hy b = some a := Classical.choose_spec he
  have h₁ := reportLabelName_eq_physicalArrowName (selectCore := selectCore) y hy hm e
  have h₂ := reportLabelName_eq_physicalArrowName (selectCore := selectCore) y hy hm b
  have heq : b = e := J.injective (physicalArrowName_injective V ω K O
    (Option.some.inj (h₂.symm.trans (hb.trans (ha.symm.trans h₁)))))
  change ((C.route b).getLast?.map (fun q => reportCrossName V
    (exposureLabelName (reportBox V y) q))).getD a = _
  rw [heq, reportLabelEnd_eq_physicalArrowEnd (selectCore := selectCore) y hy hm e]
  rfl

private theorem physicalReportChart_congr
    {B D : BoxOrientation V.sites V.cuts} {flags flags' : BoxFlags V} {known known' : BoxKnown V}
    (W : Nonempty (B.ActiveCompletions flags known))
    (W' : Nonempty (D.ActiveCompletions flags' known'))
    (hB : B = D) (hf : flags = flags') (hk : known = known') :
    physicalReportChart B flags known W = physicalReportChart D flags' known' W' := by
  subst D flags' known'
  rfl

private theorem chart_eq_of_fields {A D : PortWalkChart d}
    (hOut : A.outgoing = D.outgoing) (hEnd : A.jumpEnd = D.jumpEnd) : A = D := by
  cases A
  cases D
  cases hOut
  cases hEnd
  rfl

private theorem physicalReportChart_eq (y : FairProfile V.sites V.cuts)
    (hy : validMarkedProfile V y)
    (hm : ∀ x : V.sites, x.val ∈ reportCore V selectCore y → reportFlags V y x = true) :
    let ω := reportω V y
    let s := reportSigns V y
    let K := reportCore V selectCore y
    physicalReportChart (reportBox V y) (reportFlags V y) (reportKnown V selectCore y)
      (reportFeasible V selectCore y hy) =
    physicalPortWalkChart V ω K (V.orientationFromSigns ω K s) := by
  intro ω s K
  let C := reportCompression V selectCore y hy
  let O := V.orientationFromSigns ω K s
  let J := V.exposureJumpLabelEquiv ω s K (reportFlags V y) (reportBlank V y hy) hm
  let name := physicalArrowName V ω K O
  have hn (e : C.Label) : ((C.route e).head?.map (exposureLabelName (reportBox V y))) =
      some (name (J e)) :=
    reportLabelName_eq_physicalArrowName (selectCore := selectCore) y hy hm e
  have ht (a : State d) : (∃ e : C.Label,
      (C.route e).head?.map (exposureLabelName (reportBox V y)) = some (.inl a)) ↔
      ∃ e, name e = .inl a := by
    simp only [hn, Option.some.injEq]
    exact ⟨fun ⟨e,he⟩ => ⟨J e,he⟩,
      fun ⟨e,he⟩ => ⟨J.symm e, by rwa [Equiv.apply_symm_apply]⟩⟩
  apply chart_eq_of_fields
  · funext x
    ext p
    change p ∈ Finset.univ.filter (fun p => ∃ e : C.Label,
      (C.route e).head?.map (exposureLabelName (reportBox V y)) = some (.inl (x,p))) ↔
      p ∈ physicalOutgoingPorts V ω K O x
    rw [mem_physicalOutgoingPorts_iff,Finset.mem_filter,
      and_iff_right (Finset.mem_univ _)]
    exact ht (x,p)
  · funext a
    change (if h : ∃ e : C.Label,
        (C.route e).head?.map (exposureLabelName (reportBox V y)) = some (.inl a) then
        ((C.route (Classical.choose h)).getLast?.map
          (fun e => reportCrossName V (exposureLabelName (reportBox V y) e))).getD (.inl a)
      else .inl a) = (physicalPortWalkChart V ω K O).jumpEnd a
    split
    · rename_i he
      let e := Classical.choose he
      have hne : name (J e) = .inl a := Option.some.inj ((hn e).symm.trans (Classical.choose_spec he))
      rw [reportLabelEnd_eq_physicalArrowEnd (selectCore := selectCore) y hy hm e]
      exact (physicalPortWalkChart_jumpEnd V ω K O (J e) a hne).symm
    · rename_i he
      have he' : ¬ ∃ e, name e = .inl a := fun h => he ((ht a).mpr h)
      change Sum.inl a = (if h : ∃ e, name e = .inl a then
        physicalArrowEnd V ω K O (Classical.choose h) else .inl a)
      rw [dif_neg he']

/-- The physical outgoing chart is constant on the exact finite
observation fibre. The two common-coin walks can therefore be evaluated
in the actual sample, without dependence on the chosen representative. -/
theorem finiteObservedGrid_chart_eq
    {y z : FairProfile V.sites V.cuts}
    (hy : validMarkedProfile V y) (hz : validMarkedProfile V z)
    (hyK : ∀ x : V.sites, x.val ∈ reportCore V selectCore y → reportFlags V y x = true)
    (hzK : ∀ x : V.sites, x.val ∈ reportCore V selectCore z → reportFlags V z x = true)
    (h : finiteObservedGrid V selectCore y = finiteObservedGrid V selectCore z) :
    physicalPortWalkChart V (reportω V y) (reportCore V selectCore y)
      (V.orientationFromSigns (reportω V y) (reportCore V selectCore y) (reportSigns V y)) =
    physicalPortWalkChart V (reportω V z) (reportCore V selectCore z)
      (V.orientationFromSigns (reportω V z) (reportCore V selectCore z) (reportSigns V z)) := by
  obtain ⟨hB,hflags,_,hknown⟩ := finiteObservedGrid_data_eq V selectCore hy hz h
  rw [← physicalReportChart_eq (selectCore := selectCore) y hy hyK,
    ← physicalReportChart_eq (selectCore := selectCore) z hz hzK]
  exact physicalReportChart_congr _ _ hB hflags hknown

private noncomputable def reportSourceName (a : FairProfile V.sites V.cuts)
    (e : (reportBox V a).graph.Source) : PhysicalDart d :=
  exposureLabelName (reportBox V a) e.val


private theorem reportLabelName_at_source (y : FairProfile V.sites V.cuts)
    (hy : validMarkedProfile V y) (a : (reportBox V y).graph.Source) :
    reportLabelName (selectCore := selectCore) y hy
      ((reportCompression V selectCore y hy).source a).val =
      some (reportSourceName (V := V) y a) := by
  let S := V.exposureRouteStarts (reportω V y) (reportSigns V y)
    (reportCore V selectCore y) (reportFlags V y) (reportBlank V y hy)
  have he := S.head_eq ((reportCompression V selectCore y hy).source a).val
  have hs : (S.equiv ((reportCompression V selectCore y hy).source a).val).val = a.val :=
    S.source_eq a
  rw [hs] at he
  change ((reportCompression V selectCore y hy).route
    ((reportCompression V selectCore y hy).source a).val).head? = some a.val at he
  rw [reportLabelName,he]
  rfl

private theorem physicalReportHead_congr
    {B D : BoxOrientation V.sites V.cuts} {flags flags' : BoxFlags V} {known known' : BoxKnown V}
    (W : Nonempty (B.ActiveCompletions flags known))
    (W' : Nonempty (D.ActiveCompletions flags' known'))
    (hB : B = D) (hf : flags = flags') (hk : known = known') (a : PhysicalDart d) :
    physicalReportHead B flags known W a = physicalReportHead D flags' known' W' a := by
  subst D flags' known'
  rfl

/-- The actual source head for the outgoing walk is also fixed by the
observed report and its named source, including for a direct arrow. -/
theorem finiteObservedGrid_sourceHead_eq
    {y z : FairProfile V.sites V.cuts}
    (hy : validMarkedProfile V y) (hz : validMarkedProfile V z)
    (hyK : ∀ x : V.sites, x.val ∈ reportCore V selectCore y → reportFlags V y x = true)
    (hzK : ∀ x : V.sites, x.val ∈ reportCore V selectCore z → reportFlags V z x = true)
    (h : finiteObservedGrid V selectCore y = finiteObservedGrid V selectCore z)
    (a : (reportBox V y).graph.Source) (b : (reportBox V z).graph.Source)
    (hab : reportSourceName (V := V) y a = reportSourceName (V := V) z b) :
    let Ky := reportCore V selectCore y
    let Kz := reportCore V selectCore z
    let Jy := V.exposureJumpLabelEquiv (reportω V y) (reportSigns V y) Ky (reportFlags V y)
      (reportBlank V y hy) hyK
    let Jz := V.exposureJumpLabelEquiv (reportω V z) (reportSigns V z) Kz (reportFlags V z)
      (reportBlank V z hz) hzK
    physicalArrowEnd V (reportω V y) Ky
      (V.orientationFromSigns (reportω V y) Ky (reportSigns V y))
      (Jy ((reportCompression V selectCore y hy).source a).val) =
    physicalArrowEnd V (reportω V z) Kz
      (V.orientationFromSigns (reportω V z) Kz (reportSigns V z))
      (Jz ((reportCompression V selectCore z hz).source b).val) := by
  intro Ky Kz Jy Jz
  obtain ⟨hB,hflags,_,hknown⟩ := finiteObservedGrid_data_eq V selectCore hy hz h
  have h₁ := physicalReportHead_eq (selectCore := selectCore) y hy hyK
    ((reportCompression V selectCore y hy).source a).val _
    (reportLabelName_at_source (selectCore := selectCore) y hy a)
  have h₂ := physicalReportHead_eq (selectCore := selectCore) z hz hzK
    ((reportCompression V selectCore z hz).source b).val _
    (reportLabelName_at_source (selectCore := selectCore) z hz b)
  rw [← h₁, ← h₂, ← hab]
  exact physicalReportHead_congr _ _ hB hflags hknown _

private noncomputable def reportTerminalPayoff (a : FairProfile V.sites V.cuts)
    (ha : validMarkedProfile V a) (f : State d → ℂ)
    (e : (reportCompression V selectCore a ha).Label) : ℂ :=
  if he : (reportCompression V selectCore a ha).graph.head e = none then
    let b := (reportCompression V selectCore a ha).sink.symm ⟨e,he⟩
    f (namedDartState (exposureLabelName (reportBox V a) b.val))
  else 0


private theorem reportSource_input (y : FairProfile V.sites V.cuts)
    (s : (reportBox V y).graph.Source) :
    ∃ a : (reportBox V y).Entry, s.val = Sum.inr a := by
  rcases s with ⟨s,hs⟩
  cases s with
  | inr a => exact ⟨a,rfl⟩
  | inl o => exact (Option.some_ne_none _ hs).elim

/-- The terminal payoff used by the selected report plan is the physical
exit payoff for every completion in that report fibre. -/
theorem namedPlan_terminalPayoff_eq (y : FairProfile V.sites V.cuts)
    (hy : validMarkedProfile V y) (f : State d → ℂ)
    (a : (reportBox V y).Entry)
    (P : (reportCompression V selectCore y hy).graph.AcyclicAssignments)
    (I : (reportBox V y).InactiveCompletions (reportFlags V y) (reportKnown V selectCore y)) :
    let B := reportBox V y
    let W := reportFeasible V selectCore y hy
    let w := B.compressedFairProfile (reportFlags V y) (reportKnown V selectCore y) W (P,I)
    terminalPayoff B (reportFlags V y) (reportKnown V selectCore y) W
      (reportTerminalPayoff (V := V) (selectCore := selectCore) y hy f)
      (B.compressedSource (reportFlags V y) (reportKnown V selectCore y) W a).val P =
    f (reverseState (boxPartner (profileEnvironment V.sites w.1) (B.entryTerminal a)).val.val) := by
  intro B W w
  let C := reportCompression V selectCore y hy
  let source := B.compressedSource (reportFlags V y) (reportKnown V selectCore y) W a
  let z := C.graph.terminalOf P.val P.property source.val
  have hroute : EndsAt (P.val.next C.graph) source.val z :=
    C.graph.terminalOf_spec P.val P.property source.val
  have hz : C.graph.head z = none := by
    have hterminal {x b : C.Label} (h : EndsAt (P.val.next C.graph) x b) :
        P.val.next C.graph b = none := by
      induction h with
      | terminal h => exact h
      | step _ _ ih => exact ih
    have he := hterminal hroute
    unfold ArrowGraph.DirectedAssignment.next at he
    split at he
    · assumption
    · contradiction
  let s := C.sink.symm ⟨z,hz⟩
  obtain ⟨o,ho,hout⟩ := B.head_eq_none_iff.mp s.property
  let target := B.compressedSink (reportFlags V y) (reportKnown V selectCore y) W o hout
  have heq : target = ⟨z,hz⟩ := by
    change C.sink _ = _
    apply C.sink.symm.injective
    rw [Equiv.symm_apply_apply]
    exact Subtype.ext ho.symm
  have hphys := (B.compressed_endsAt_iff_boxPartner (reportFlags V y)
    (reportKnown V selectCore y) W a o hout P I).mp
      (show EndsAt (P.val.next C.graph) source.val target.val by rw [heq]; exact hroute)
  change reportTerminalPayoff (V := V) (selectCore := selectCore) y hy f z = _
  rw [reportTerminalPayoff,dite_eq_left hz,hphys]
  change f (namedDartState (exposureLabelName B s.val)) = f (reverseState (reverseState o.val))
  rw [ho, reverseState_reverseState]
  rfl


/-- The plan's labelled boundary function is precisely the physical
chart payoff at each actual sink. -/
theorem reportTerminalPayoff_eq_chartPayoff (y : FairProfile V.sites V.cuts)
    (hy : validMarkedProfile V y)
    (hm : ∀ x : V.sites, x.val ∈ reportCore V selectCore y → reportFlags V y x = true)
    (f : State d → ℂ) :
    let ω := reportω V y
    let s := reportSigns V y
    let K := reportCore V selectCore y
    reportTerminalPayoff (selectCore := selectCore) y hy f =
      physicalComplexLabelPayoff V ω s K (reportFlags V y) (reportBlank V y hy) hm f := by
  intro ω s K
  let C := reportCompression V selectCore y hy
  let J := V.exposureJumpLabelEquiv ω s K (reportFlags V y) (reportBlank V y hy) hm
  let O := V.orientationFromSigns ω K s
  funext e
  by_cases he : C.graph.head e = none
  · let b := C.sink.symm ⟨e,he⟩
    have hb : (C.sink b).val = e := congrArg Subtype.val (C.sink.apply_symm_apply ⟨e,he⟩)
    obtain ⟨o,ho,hcut⟩ := (reportBox V y).head_eq_none_iff.mp b.property
    let x : V.PortAt := (⟨o.val.1,o.property.1⟩, o.val.2)
    let t : V.Terminal := ⟨x,(V.terminated_iff_not_kept x).mpr hcut⟩
    have ht : V.cross (.inl x) = .inr t := by
      rw [CutVolume.cross,dite_eq_left t.property]
    have hEnd := V.exposureJumpLabel_sink_dart ω s K (reportFlags V y) (reportBlank V y hy) hm b
    dsimp only at hEnd
    change (V.reverseJump ω K (J (C.sink b).val).val).val =
      ((V.alternating ω K).cross (V.elementaryLabelDart ω s b.val)) at hEnd
    rw [hb] at hEnd
    have hname : physicalArrowEnd V ω K O (J e) = .inr o.val := by
      change finiteDartName V (V.reverseJump ω K (J e).val).val.val = _
      rw [hEnd, ho]
      change finiteDartName V (V.cross (.inl x)) = _
      rw [ht]
      rfl
    rw [reportTerminalPayoff,dite_eq_left he]
    change f (namedDartState (exposureLabelName (reportBox V y) b.val)) =
      (physicalArrowEnd V ω K O (J e)).elim (fun _ => 0) f
    rw [ho,hname]
    rfl
  · have hHead := exposure_label_physicalHead V ω s K (reportFlags V y)
      (reportBlank V y hy) hm e
    change (DirectedNetwork.interiorOption ((V.directed ω K O).head (J e))).map
      (physicalInteriorSite V ω K) = C.graph.head e at hHead
    cases h : (V.directed ω K O).head (J e) with
    | inr t => exact (he (hHead.symm.trans (congrArg (fun z =>
        (DirectedNetwork.interiorOption z).map (physicalInteriorSite V ω K)) h))).elim
    | inl x =>
      have hEnd := physicalArrowEnd_represents V ω K O (J e)
      rw [h] at hEnd
      obtain ⟨q,hq⟩ := hEnd
      rw [reportTerminalPayoff,dite_eq_right he]
      change 0 = (physicalArrowEnd V ω K O (J e)).elim (fun _ => 0) f
      rw [hq]
      rfl

/-- The only eligible report fibres are localized by the graph key and
contain both specified incoming physical halves as distinct sources. -/
def NamedVarianceReport (localize : FiniteObservedGrid V → Prop) (a b : State d)
    (r : Option (FiniteObservedGrid V)) : Prop :=
  ∃ y : {y : FairProfile V.sites V.cuts // validMarkedProfile V y},
    finiteObservedGrid V selectCore y.val = r ∧ (∃ o, r = some o ∧ localize o) ∧
    ∃ s t : (reportBox V y.val).graph.Source,
      reportSourceName (V := V) y.val s = .inr a ∧ reportSourceName (V := V) y.val t = .inr b


private theorem namedSources_congr {B D : BoxOrientation V.sites V.cuts} (h : B = D)
    (a b : State d) :
    (∃ s t : B.graph.Source, exposureLabelName B s.val = .inr a ∧
      exposureLabelName B t.val = .inr b) ↔
    (∃ s t : D.graph.Source, exposureLabelName D s.val = .inr a ∧
      exposureLabelName D t.val = .inr b) := by rw [h]

/-- Report selection uses exactly the two named physical sources of the
current sample, irrespective of which completion represents its report. -/
theorem namedVarianceReport_iff_physicalSources
    (localize : FiniteObservedGrid V → Prop) (a b : State d)
    (y : FairProfile V.sites V.cuts) (hy : validMarkedProfile V y) :
    NamedVarianceReport (selectCore := selectCore) localize a b (finiteObservedGrid V selectCore y) ↔
      (∃ o, finiteObservedGrid V selectCore y = some o ∧ localize o) ∧
      ∃ s t : (reportBox V y).graph.Source,
        reportSourceName (V := V) y s = .inr a ∧ reportSourceName (V := V) y t = .inr b := by
  constructor
  · rintro ⟨z,hzy,hlocal,hsource⟩
    have hgeom : reportBox V z.val = reportBox V y :=
      (finiteObservedGrid_data_eq V selectCore z.property hy hzy).1
    exact ⟨hlocal, (namedSources_congr hgeom a b).mp hsource⟩
  · rintro ⟨hlocal,hs⟩
    exact ⟨⟨y,hy⟩,rfl,hlocal,hs⟩

/-- Build the finite plan for an actual graph cylinder, a finite
observation of the first route in physical jump names, and a common
terminal payoff in physical coordinates. The hidden completion enters
only through the observed trace. -/
noncomputable def namedFiniteVariancePlan
    (localize : FiniteObservedGrid V → Prop) (a b : State d) (hab : a ≠ b)
    (f : State d → ℂ) (depth : ℕ)
    (g : Option (FiniteObservedGrid V) → List (Option (PhysicalDart d)) → ℂ)
    (r : Option (FiniteObservedGrid V)) : Option (FiniteVariancePlan V selectCore r) :=
  if h : NamedVarianceReport (selectCore := selectCore) localize a b r then
    some (by
      let y := Classical.choose h
      have H := Classical.choose_spec h
      let s := Classical.choose H.2.2
      let t := Classical.choose (Classical.choose_spec H.2.2)
      have hS := Classical.choose_spec (Classical.choose_spec H.2.2)
      let C := reportCompression V selectCore y.val y.property
      let x := C.source s
      let z := C.source t
      have hne : x.val ≠ z.val := by
        intro hx
        have he := C.source.injective (Subtype.ext hx)
        exact hab (Sum.inr.inj (hS.1.symm.trans ((congrArg (reportSourceName (V := V) y.val) he).trans hS.2)))
      let M := Classical.choose (RevealHistory.exists_uniform_trace_stop (G := C.graph) x.val)
      have hM := Classical.choose_spec (RevealHistory.exists_uniform_trace_stop (G := C.graph) x.val)
      exact ⟨y.val,y.property,H.1,x.val,z.val,x.property,z.property,hne,
        reportTerminalPayoff (V := V) (selectCore := selectCore) y.val y.property f,max depth M,
        fun P => traceLabel_none_of_le (hM P) (le_max_right _ _),
        fun trace => g r ((trace.val.take depth).map
          (fun e => e.bind (reportLabelName (V := V) (selectCore := selectCore) y.val y.property)))⟩)
  else none


/-- Every selected finite plan has the specified physical sources and
evaluates its first-route cylinder on exactly the requested prefix,
including the padded absence markers. -/
theorem namedFiniteVariancePlan_selected
    (localize : FiniteObservedGrid V → Prop) (a b : State d) (hab : a ≠ b)
    (f : State d → ℂ) (depth : ℕ)
    (g : Option (FiniteObservedGrid V) → List (Option (PhysicalDart d)) → ℂ)
    {r : Option (FiniteObservedGrid V)} {plan : FiniteVariancePlan V selectCore r}
    (hplan : namedFiniteVariancePlan (selectCore := selectCore) localize a b hab f depth g r =
      some plan) :
    let y := plan.sample
    let C := reportCompression V selectCore y plan.valid
    (∃ s t : (reportBox V y).graph.Source,
      reportSourceName (V := V) y s = .inr a ∧ reportSourceName (V := V) y t = .inr b ∧
      plan.source₁ = (C.source s).val ∧ plan.source₂ = (C.source t).val) ∧
    plan.payoff = reportTerminalPayoff (selectCore := selectCore) y plan.valid f ∧
    ∀ P : C.graph.AcyclicAssignments,
      plan.test (traceHistory (P.val.next C.graph) plan.source₁ plan.horizon) =
      g r (((traceHistory (P.val.next C.graph) plan.source₁ depth).val).map
        (fun e => e.bind (reportLabelName (selectCore := selectCore) y plan.valid))) := by
  unfold namedFiniteVariancePlan at hplan
  split at hplan
  · rename_i h
    cases Option.some.inj hplan
    let y := Classical.choose h
    have H := Classical.choose_spec h
    let s := Classical.choose H.2.2
    let t := Classical.choose (Classical.choose_spec H.2.2)
    have hS := Classical.choose_spec (Classical.choose_spec H.2.2)
    refine ⟨⟨s,t,hS.1,hS.2,rfl,rfl⟩,rfl,?_⟩
    intro P
    dsimp only [traceHistory]
    rw [tracePrefix_take _ _ (le_max_left _ _)]
  · contradiction

/-- The named terminal score in each selected finite fibre is evaluated
at the stopped readout of the supplied sample, at the originally
specified incoming state. -/
theorem namedPlan_physicalExit_readout
    (y : FairProfile V.sites V.cuts) (hy : validMarkedProfile V y)
    (f : State d → ℂ) (a : State d) (s : (reportBox V y).graph.Source)
    (hs : reportSourceName (V := V) y s = .inr a)
    (P : (reportCompression V selectCore y hy).graph.AcyclicAssignments)
    (I : (reportBox V y).InactiveCompletions (reportFlags V y) (reportKnown V selectCore y)) :
    let B := reportBox V y
    let W := reportFeasible V selectCore y hy
    let C := reportCompression V selectCore y hy
    let w := B.compressedFairProfile (reportFlags V y) (reportKnown V selectCore y) W (P,I)
    ∃ n z, terminalReadout (profileEnvironment V.sites w.1) (keptBonds V.sites V.cuts)
      (reverseState a) = some (n,z) ∧
      terminalPayoff B (reportFlags V y) (reportKnown V selectCore y) W
        (reportTerminalPayoff (selectCore := selectCore) y hy f) (C.source s).val P = f z := by
  intro B W C w
  obtain ⟨input,hi⟩ := reportSource_input y s
  have hname : input.val.val = a :=
    Sum.inr.inj (show exposureLabelName B (.inr input) = .inr a from by
      simpa only [reportSourceName,hi] using hs)
  let ω := profileEnvironment V.sites w.1
  let t := B.entryTerminal input
  let hf := keptBonds_finite V.sites V.cuts
  let n := terminalLength ω hf t.val
  have hta : t.val.val = reverseState a := congrArg reverseState hname
  let z := reverseState (boxPartner ω t).val.val
  refine ⟨n,z,terminalReadout_eq_some_iff.mpr ⟨?_,?_⟩,?_⟩
  · exact hta ▸ terminalLength_spec ω hf t.val
  · change stateAt ω (reverseState a) n = reverseState (reverseState (stateAt ω t.val.val n))
    rw [hta,reverseState_reverseState]
  · have hsource : C.source s =
        B.compressedSource (reportFlags V y) (reportKnown V selectCore y) W input :=
      congrArg C.source (Subtype.ext hi)
    rw [hsource]
    exact namedPlan_terminalPayoff_eq (selectCore := selectCore) y hy f input P I


/-- The sampled true endpoint terms and first-route test in the localized
finite score are evaluated on the actual common-sample physical profile. -/
theorem namedFiniteVariancePlan_sample_readouts
    (localize : FiniteObservedGrid V → Prop) (a b : State d) (hab : a ≠ b)
    (f : State d → ℂ) (depth : ℕ)
    (g : Option (FiniteObservedGrid V) → List (Option (PhysicalDart d)) → ℂ)
    {r : Option (FiniteObservedGrid V)} {plan : FiniteVariancePlan V selectCore r}
    (hplan : namedFiniteVariancePlan (selectCore := selectCore) localize a b hab f depth g r =
      some plan)
    (w : FairProfile V.sites V.cuts) (hw : finiteObservedGrid V selectCore w = r) :
    let y := plan.sample
    let B := reportBox V y
    let W := reportFeasible V selectCore y plan.valid
    let C := reportCompression V selectCore y plan.valid
    ∃ (P : C.graph.AcyclicAssignments) (n m : ℕ) (x z : State d),
      terminalReadout (profileEnvironment V.sites w.1) (keptBonds V.sites V.cuts)
        (reverseState a) = some (n,x) ∧
      terminalReadout (profileEnvironment V.sites w.1) (keptBonds V.sites V.cuts)
        (reverseState b) = some (m,z) ∧
      terminalPayoff B (reportFlags V y) (reportKnown V selectCore y) W
        plan.payoff plan.source₁ P = f x ∧
      terminalPayoff B (reportFlags V y) (reportKnown V selectCore y) W
        plan.payoff plan.source₂ P = f z ∧
      plan.test (traceHistory (P.val.next C.graph) plan.source₁ plan.horizon) =
        g r (((traceHistory (P.val.next C.graph) plan.source₁ depth).val).map
          (fun e => e.bind (reportLabelName (selectCore := selectCore) y plan.valid))) ∧
      (∃ I, plan.profile (P,I) = w) ∧
      finiteGridVarianceScore
        (namedFiniteVariancePlan (selectCore := selectCore) localize a b hab f depth g) w = plan.score P := by
  intro y B W C
  obtain ⟨⟨P,I⟩,_,hprof⟩ := Finset.mem_map.mp ((plan.mem_profile_iff w).mpr hw)
  obtain ⟨⟨s,t,hs,ht,h₁,h₂⟩,hf,hg⟩ :=
    namedFiniteVariancePlan_selected localize a b hab f depth g hplan
  obtain ⟨n,x,ha,ha'⟩ := namedPlan_physicalExit_readout (selectCore := selectCore)
    y plan.valid f a s hs P I
  obtain ⟨m,z,hb,hb'⟩ := namedPlan_physicalExit_readout (selectCore := selectCore)
    y plan.valid f b t ht P I
  rw [← hprof]
  refine ⟨P,n,m,x,z,ha,hb,?_,?_,hg P,⟨I,rfl⟩,finiteGridVarianceScore_at plan _ hplan (P,I)⟩
  · rw [h₁,hf]
    exact ha'
  · rw [h₂,hf]
    exact hb'


private noncomputable def decodedNamedTrace
    (B : BoxOrientation V.sites V.cuts) (flags : BoxFlags V) (known : BoxKnown V)
    (W : Nonempty (B.ActiveCompletions flags known))
    (w : FairProfile V.sites V.cuts) (a : PhysicalDart d) (n : ℕ) :
    List (Option (PhysicalDart d)) :=
  let C := B.physicalCompression flags known W
  let name (e : C.Label) := (C.route e).head?.map (exposureLabelName B)
  if h : ∃ X, B.compressedFairProfile flags known W X = w then
    if ha : ∃ e, name e = some a then
      (tracePrefix ((Classical.choose h).1.val.next C.graph) (Classical.choose ha) n).map
        (fun e => e.bind name)
    else []
  else []

private theorem decodedNamedTrace_congr
    {B D : BoxOrientation V.sites V.cuts} {flags flags' : BoxFlags V} {known known' : BoxKnown V}
    (W : Nonempty (B.ActiveCompletions flags known))
    (W' : Nonempty (D.ActiveCompletions flags' known'))
    (hB : B = D) (hf : flags = flags') (hk : known = known')
    (w : FairProfile V.sites V.cuts) (a : PhysicalDart d) (n : ℕ) :
    decodedNamedTrace B flags known W w a n = decodedNamedTrace D flags' known' W' w a n := by
  subst D flags' known'
  rfl

private theorem decodedNamedTrace_eval
    (y : FairProfile V.sites V.cuts) (hy : validMarkedProfile V y)
    (hm : ∀ x : V.sites, x.val ∈ reportCore V selectCore y → reportFlags V y x = true)
    (w : FairProfile V.sites V.cuts) (a : PhysicalDart d) (n : ℕ) :
    let B := reportBox V y
    let W := reportFeasible V selectCore y hy
    let C := reportCompression V selectCore y hy
    ∀ (X : C.graph.AcyclicAssignments × B.InactiveCompletions (reportFlags V y)
        (reportKnown V selectCore y)) (e : C.Label),
      B.compressedFairProfile (reportFlags V y) (reportKnown V selectCore y) W X = w →
      reportLabelName (selectCore := selectCore) y hy e = some a →
      decodedNamedTrace B (reportFlags V y) (reportKnown V selectCore y) W w a n =
        (tracePrefix (X.1.val.next C.graph) e n).map
          (fun e => e.bind (reportLabelName (selectCore := selectCore) y hy)) := by
  intro B W C X e hX he
  let embed := B.compressedFairProfile (reportFlags V y) (reportKnown V selectCore y) W
  let name := reportLabelName (selectCore := selectCore) y hy
  have hprofile : ∃ Z, embed Z = w := ⟨X,hX⟩
  have hname : ∃ b, name b = some a := ⟨e,he⟩
  have hdecode := embed.injective ((Classical.choose_spec hprofile).trans hX.symm)
  let J := V.exposureJumpLabelEquiv (reportω V y) (reportSigns V y) (reportCore V selectCore y)
    (reportFlags V y) (reportBlank V y hy) hm
  have hsame : Classical.choose hname = e := by
    apply J.injective
    apply physicalArrowName_injective
    apply Option.some.inj
    rw [← reportLabelName_eq_physicalArrowName (selectCore := selectCore) y hy hm,
      ← reportLabelName_eq_physicalArrowName (selectCore := selectCore) y hy hm]
    exact (Classical.choose_spec hname).trans he.symm
  unfold decodedNamedTrace
  change (if h : ∃ Z, embed Z = w then
    if ha : ∃ b, name b = some a then
      (tracePrefix ((Classical.choose h).1.val.next C.graph) (Classical.choose ha) n).map
        (fun e => e.bind name)
    else [] else []) = _
  rw [dite_eq_left hprofile,dite_eq_left hname,hdecode,hsame]

private theorem decodedNamedTrace_physical
    (w : FairProfile V.sites V.cuts) (hw : validMarkedProfile V w)
    (hm : ∀ x : V.sites, x.val ∈ reportCore V selectCore w → reportFlags V w x = true)
    (u : (reportBox V w).graph.Source) (n : ℕ) :
    decodedNamedTrace (reportBox V w) (reportFlags V w) (reportKnown V selectCore w)
      (reportFeasible V selectCore w hw) w (reportSourceName (V := V) w u) n =
    tracePrefix (namedFirstReturnAssignedNext (reportω V w) (finiteBoxCut V)
      (reportCore V selectCore w : Set (Site d))) (reportSourceName (V := V) w u) n := by
  let B := reportBox V w
  let W := reportFeasible V selectCore w hw
  let C := reportCompression V selectCore w hw
  let e := (C.source u).val
  have he := reportLabelName_at_source (selectCore := selectCore) w hw u
  have hmem := (B.mem_compressedFairProfile_iff (reportFlags V w)
    (reportKnown V selectCore w) W w).mpr
    ((finiteObservedGrid_fibre V selectCore w hw w).mp rfl)
  obtain ⟨X,_,hX⟩ := Finset.mem_map.mp hmem
  rw [decodedNamedTrace_eval w hw hm w _ n X e hX he,
    reportTracePrefix_eq_physicalArrowNames w hw hm e X.1 n]
  have hω := congrArg (fun z : FairProfile V.sites V.cuts => reportω V z) hX
  have hq := physicalCompressedFairProfile_prefix_eq V (reportω V w) (reportSigns V w)
    (reportCore V selectCore w) (reportFlags V w) (reportBlank V w hw) hm n X hω e
  have hn := reportLabelName_eq_physicalArrowName (selectCore := selectCore) w hw hm e
  have hname := Option.some.inj (hn.symm.trans he)
  rw [hname] at hq
  exact hq

/-- On a selected report, the two walk factors in the measured finite
score are exactly independent stopped common-coin walk payoffs. -/
theorem namedFiniteVariancePlan_score_eq_commonCoin_integral
    (localize : FiniteObservedGrid V → Prop) (a b : State d) (hab : a ≠ b)
    (f : State d → ℂ) (depth : ℕ)
    (g : Option (FiniteObservedGrid V) → List (Option (PhysicalDart d)) → ℂ)
    {r : Option (FiniteObservedGrid V)} {plan : FiniteVariancePlan V selectCore r}
    (hplan : namedFiniteVariancePlan (selectCore := selectCore) localize a b hab f depth g r =
      some plan)
    (hm : ∀ x : V.sites, x.val ∈ reportCore V selectCore plan.sample →
      reportFlags V plan.sample x = true)
    (P : (reportCompression V selectCore plan.sample plan.valid).graph.AcyclicAssignments)
    (p : ℝ) (hpos : fairProfileLaw V.sites V.cuts p (Finset.univ.map plan.profile) ≠ 0)
    {R : ℝ} (hR : 0 ≤ R) (hf : ∀ x, ‖f x‖ ≤ R) :
    let y := plan.sample
    let ω := reportω V y
    let s := reportSigns V y
    let K := reportCore V selectCore y
    let B := reportBox V y
    let W := reportFeasible V selectCore y plan.valid
    let C := reportCompression V selectCore y plan.valid
    let O := V.orientationFromSigns ω K s
    let J := V.exposureJumpLabelEquiv ω s K (reportFlags V y) (reportBlank V y plan.valid) hm
    let A := physicalPortWalkChart V ω K O
    let walk (e : C.Label) := chartExitPayoff A (physicalArrowEnd V ω K O (J e)) f
    plan.score P =
      ∫ coins, exitScore (terminalPayoff B (reportFlags V y) (reportKnown V selectCore y) W
          plan.payoff plan.source₁ P)
        (terminalPayoff B (reportFlags V y) (reportKnown V selectCore y) W
          plan.payoff plan.source₂ P)
        (plan.test (traceHistory (P.val.next C.graph) plan.source₁ plan.horizon))
        (walk plan.source₁ coins.1) (walk plan.source₂ coins.2)
        ∂(walkCoinLaw d).prod (walkCoinLaw d) := by
  intro y ω s K B W C O J A walk
  obtain ⟨_,hpay,_⟩ := namedFiniteVariancePlan_selected localize a b hab f depth g hplan
  have hchart : plan.payoff =
      physicalComplexLabelPayoff V ω s K (reportFlags V y) (reportBlank V y plan.valid) hm f :=
    hpay.trans (reportTerminalPayoff_eq_chartPayoff (selectCore := selectCore) y plan.valid hm f)
  have hw (e : C.Label) : Integrable (walk e) (walkCoinLaw d) :=
    Integrable.mono' (integrable_const R)
      (measurable_chartExitPayoff A (physicalArrowEnd V ω K O (J e)) f).aestronglyMeasurable
      (ae_of_all _ fun z => chartExitPayoff_norm_le A _ f hR hf z)
  have hmean (e : C.graph.Source) :
      initialPhysicalSourceMean B (reportFlags V y) (reportKnown V selectCore y) W
        plan.payoff e.val = ∫ coins, walk e.val coins ∂walkCoinLaw d := by
    rw [hchart]
    exact initialPhysicalSourceMean_eq_chartExitPayoff V ω s K (reportFlags V y)
      (reportBlank V y plan.valid) hm f hR hf P e p hpos
  have he := fairVarianceScore_eq_initialMeans B (reportFlags V y)
    (reportKnown V selectCore y) W plan.payoff plan.source₁ plan.source₂ plan.horizon plan.test P
  change fairVarianceScore B (reportFlags V y) (reportKnown V selectCore y) W
    plan.payoff plan.source₁ plan.source₂ plan.horizon plan.test P = _
  have h₁ : initialPhysicalSourceMean B (reportFlags V y) (reportKnown V selectCore y) W
      plan.payoff plan.source₁ = ∫ coins, walk plan.source₁ coins ∂walkCoinLaw d :=
    hmean ⟨plan.source₁,plan.firstSource⟩
  have h₂ : initialPhysicalSourceMean B (reportFlags V y) (reportKnown V selectCore y) W
      plan.payoff plan.source₂ = ∫ coins, walk plan.source₂ coins ∂walkCoinLaw d :=
    hmean ⟨plan.source₂,plan.secondSource⟩
  rw [he,h₁,h₂]
  exact (exitScore_integral_independent (hw plan.source₁) (hw plan.source₂) _ _ _).symm


/-- The finite score on any sampled profile reads its own physical
endpoints and uses independent walks in the very same physical chart.
This combines the geometry fixed by the report with the hidden
matching readouts that vary inside its posterior. -/
theorem namedFiniteVariancePlan_sample_score
    (localize : FiniteObservedGrid V → Prop) (a b : State d) (hab : a ≠ b)
    (f : State d → ℂ) (depth : ℕ)
    (g : Option (FiniteObservedGrid V) → List (Option (PhysicalDart d)) → ℂ)
    {r : Option (FiniteObservedGrid V)} {plan : FiniteVariancePlan V selectCore r}
    (hplan : namedFiniteVariancePlan (selectCore := selectCore) localize a b hab f depth g r =
      some plan)
    (hmarked : ∀ (y : FairProfile V.sites V.cuts) (x : V.sites),
      x.val ∈ reportCore V selectCore y → reportFlags V y x = true)
    (w : FairProfile V.sites V.cuts) (hw : finiteObservedGrid V selectCore w = r)
    (hv : validMarkedProfile V w) (p : ℝ)
    (hpos : fairProfileLaw V.sites V.cuts p (Finset.univ.map plan.profile) ≠ 0)
    {R : ℝ} (hR : 0 ≤ R) (hf : ∀ x, ‖f x‖ ≤ R) :
    let ω := reportω V w
    let s := reportSigns V w
    let K := reportCore V selectCore w
    let O := V.orientationFromSigns ω K s
    let A := physicalPortWalkChart V ω K O
    let J := V.exposureJumpLabelEquiv ω s K (reportFlags V w) (reportBlank V w hv) (hmarked w)
    let C := reportCompression V selectCore w hv
    ∃ (u v : (reportBox V w).graph.Source) (n m : ℕ) (x z : State d)
      (P : (reportCompression V selectCore plan.sample plan.valid).graph.AcyclicAssignments)
      (test : ℂ),
      reportSourceName (V := V) w u = .inr a ∧ reportSourceName (V := V) w v = .inr b ∧
      terminalReadout ω (keptBonds V.sites V.cuts) (reverseState a) = some (n,x) ∧
      terminalReadout ω (keptBonds V.sites V.cuts) (reverseState b) = some (m,z) ∧
      test = g r (tracePrefix (namedFirstReturnAssignedNext ω (finiteBoxCut V)
        (K : Set (Site d))) (.inr a) depth) ∧
      finiteGridVarianceScore
        (namedFiniteVariancePlan (selectCore := selectCore) localize a b hab f depth g) w =
        ∫ coins, exitScore (f x) (f z) test
          (chartExitPayoff A (physicalArrowEnd V ω K O (J (C.source u).val)) f coins.1)
          (chartExitPayoff A (physicalArrowEnd V ω K O (J (C.source v).val)) f coins.2)
          ∂(walkCoinLaw d).prod (walkCoinLaw d) := by
  intro ω s K O A J C
  have hrel := plan.report_eq.trans hw.symm
  have hdata := (finiteObservedGrid_data_eq V selectCore plan.valid hv hrel).1
  obtain ⟨⟨s₁,s₂,h₁,h₂,hu,hv'⟩,_,_⟩ :=
    namedFiniteVariancePlan_selected localize a b hab f depth g hplan
  have hSources : ∃ u v : (reportBox V w).graph.Source,
      reportSourceName (V := V) w u = .inr a ∧ reportSourceName (V := V) w v = .inr b :=
    (namedSources_congr hdata a b).mp ⟨s₁,s₂,h₁,h₂⟩
  obtain ⟨u,v,hu',hv''⟩ := hSources
  obtain ⟨P,n,m,x,z,hn,hm,ht₁,ht₂,hg,⟨I,hI⟩,hscore⟩ :=
    namedFiniteVariancePlan_sample_readouts localize a b hab f depth g hplan w hw
  let C' := reportCompression V selectCore plan.sample plan.valid
  let test := plan.test (traceHistory (P.val.next C'.graph) plan.source₁ plan.horizon)
  have hTest : test = g r (tracePrefix (namedFirstReturnAssignedNext ω (finiteBoxCut V)
      (K : Set (Site d))) (.inr a) depth) := by
    have hs := reportLabelName_at_source (selectCore := selectCore) plan.sample plan.valid s₁
    rw [← hu,h₁] at hs
    obtain ⟨hB,hflags,_,hknown⟩ := finiteObservedGrid_data_eq V selectCore plan.valid hv hrel
    have hdecode := decodedNamedTrace_eval plan.sample plan.valid (hmarked plan.sample)
      w (.inr a) depth (P,I) plan.source₁ hI hs
    have hd := decodedNamedTrace_congr (reportFeasible V selectCore plan.sample plan.valid)
      (reportFeasible V selectCore w hv) hB hflags hknown w (.inr a) depth
    have hphys := decodedNamedTrace_physical w hv (hmarked w) u depth
    rw [hu'] at hphys
    exact hg.trans (congrArg (g r) (hdecode.symm.trans (hd.trans hphys)))
  refine ⟨u,v,n,m,x,z,P,test,hu',hv'',hn,hm,hTest,?_⟩
  have hchart := finiteObservedGrid_chart_eq plan.valid hv (hmarked plan.sample) (hmarked w) hrel
  have hhead₁ := finiteObservedGrid_sourceHead_eq plan.valid hv
    (hmarked plan.sample) (hmarked w) hrel s₁ u (h₁.trans hu'.symm)
  have hhead₂ := finiteObservedGrid_sourceHead_eq plan.valid hv
    (hmarked plan.sample) (hmarked w) hrel s₂ v (h₂.trans hv''.symm)
  rw [hscore, namedFiniteVariancePlan_score_eq_commonCoin_integral
    localize a b hab f depth g hplan (hmarked plan.sample) P p hpos hR hf, ht₁,ht₂]
  change (∫ coins, exitScore (f x) (f z) test _ _ ∂(walkCoinLaw d).prod (walkCoinLaw d)) = _
  rw [hchart,hu,hv']
  dsimp only
  rw [hhead₁,hhead₂]

/-- A terminal source is the external half of a missing bond whose
interior half is active and points inward. -/
theorem reportPhysicalSource_iff (w : FairProfile V.sites V.cuts) (a : State d) :
    (∃ u : (reportBox V w).graph.Source, reportSourceName (V := V) w u = .inr a) ↔
      a.1 ∈ V.sites ∧ (reportBox V w).active a ∧ ¬ (reportBox V w).outward a ∧
        physicalBond a ∉ keptBonds V.sites V.cuts := by
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨t,ht⟩ := reportSource_input w u
    unfold reportSourceName at hu
    rw [ht] at hu
    have he : t.val.val = a := Sum.inr.inj hu
    exact he ▸ ⟨t.val.property.1,t.val.property.2.1,t.val.property.2.2,t.property⟩
  · rintro ⟨hsite,hact,hs,hcut⟩
    let t : (reportBox V w).Entry := ⟨⟨a,hsite,hact,hs⟩,hcut⟩
    exact ⟨⟨.inr t,rfl⟩,rfl⟩

private theorem reportPhysicalSource_head_namedReturn
    (w : FairProfile V.sites V.cuts) (hw : validMarkedProfile V w)
    (hm : ∀ x : V.sites, x.val ∈ reportCore V selectCore w → reportFlags V w x = true)
    (a : State d) (u : (reportBox V w).graph.Source)
    (hu : reportSourceName (V := V) w u = .inr a) :
    let ω := reportω V w
    let K := reportCore V selectCore w
    let s := reportSigns V w
    let O := V.orientationFromSigns ω K s
    let C := reportCompression V selectCore w hw
    let J := V.exposureJumpLabelEquiv ω s K (reportFlags V w) (reportBlank V w hw) hm
    ((namedReturn ω (finiteBoxCut V) (K : Set (Site d)) (.inr a)).map Prod.snd).getD (.inr a) =
      physicalArrowEnd V ω K O (J (C.source u).val) := by
  intro ω K s O C J
  let e := (C.source u).val
  have h₁ := reportLabelName_at_source (selectCore := selectCore) w hw u
  have h₂ := reportLabelName_eq_physicalArrowName (selectCore := selectCore) w hw hm e
  have he : physicalArrowName V ω K O (J e) = .inr a :=
    Option.some.inj (h₂.symm.trans (h₁.trans (congrArg some hu)))
  have hh := namedReturn_finiteBoxCut V ω K (J e).val
  change namedReturn ω (finiteBoxCut V) (K : Set (Site d))
    (physicalArrowName V ω K O (J e)) = some (_,physicalArrowEnd V ω K O (J e)) at hh
  rw [he] at hh
  rw [hh]
  rfl

private noncomputable def twoTapeExitScore (gate : Prop)
    (u v test : ℂ) (P Q : (ℕ → PortCoin d) → ℂ)
    (coins : (ℕ → PortCoin d) × (ℕ → PortCoin d)) : ℝ :=
  if gate then exitScore u v test (P coins.1) (Q coins.2) else 0

private theorem measurable_twoTapeExitScore (gate : Prop)
    (u v test : ℂ) {P Q : (ℕ → PortCoin d) → ℂ}
    (hP : Measurable P) (hQ : Measurable Q) :
    Measurable (twoTapeExitScore gate u v test P Q) := by
  unfold twoTapeExitScore
  by_cases hg : gate
  · simp only [ite_eq_left hg]
    have h₁ : Measurable (fun z : (ℕ → PortCoin d) × (ℕ → PortCoin d) => P z.1) :=
      hP.comp measurable_fst
    have h₂ : Measurable (fun z : (ℕ → PortCoin d) × (ℕ → PortCoin d) => Q z.2) :=
      hQ.comp measurable_snd
    unfold exitScore payoffPair
    fun_prop
  · simp only [ite_eq_right hg]
    exact measurable_const

/-- The finite physical score reads the actual matching field, rooted
observations, named chronological route, and two common-coin walks.
The selector is evaluated only on its finite graph report. -/
noncomputable def finiteCanonicalScoreWith
    (readout : PortWalkChart d → PhysicalDart d → (State d → ℂ) → (ℕ → PortCoin d) → ℂ)
    (localize : FiniteObservedGrid V → Prop) (a b : State d) (f : State d → ℂ) (depth : ℕ)
    (g : Option (FiniteObservedGrid V) → List (Option (PhysicalDart d)) → ℂ)
    (w : FairProfile V.sites V.cuts) (coins : (ℕ → PortCoin d) × (ℕ → PortCoin d)) : ℝ :=
  let r := finiteObservedGrid V selectCore w
  let ω := reportω V w
  let K := reportCore V selectCore w
  let O := V.orientationFromSigns ω K (reportSigns V w)
  let A := physicalPortWalkChart V ω K O
  let start (q : State d) :=
    ((namedReturn ω (finiteBoxCut V) (K : Set (Site d)) (.inr q)).map Prod.snd).getD (.inr q)
  let actual (q : State d) :=
    ((terminalReadout ω (keptBonds V.sites V.cuts) (reverseState q)).map (f ∘ Prod.snd)).getD 0
  let path := tracePrefix (namedFirstReturnAssignedNext ω (finiteBoxCut V)
    (K : Set (Site d))) (.inr a) depth
  twoTapeExitScore ((∃ o, r = some o ∧ localize o) ∧
      (∃ u : (reportBox V w).graph.Source, reportSourceName (V := V) w u = .inr a) ∧
      (∃ v : (reportBox V w).graph.Source, reportSourceName (V := V) w v = .inr b))
    (actual a) (actual b) (g r path) (readout A (start a) f) (readout A (start b) f) coins

set_option maxHeartbeats 1400000 in
/-- On a valid sample of positive atom mass, the finite variance plan
equals the integral of its canonical physical score. Unselected
cylinders and absent sources give zero in both definitions. -/
theorem namedFiniteVariancePlan_eq_canonicalScore
    (localize : FiniteObservedGrid V → Prop) (a b : State d) (hab : a ≠ b)
    (f : State d → ℂ) (depth : ℕ)
    (g : Option (FiniteObservedGrid V) → List (Option (PhysicalDart d)) → ℂ)
    (hmarked : ∀ (y : FairProfile V.sites V.cuts) (x : V.sites),
      x.val ∈ reportCore V selectCore y → reportFlags V y x = true)
    (w : FairProfile V.sites V.cuts) (hv : validMarkedProfile V w) (p : ℝ)
    (hpos : fairProfileLaw V.sites V.cuts p {w} ≠ 0)
    {R : ℝ} (hR : 0 ≤ R) (hf : ∀ x, ‖f x‖ ≤ R) :
    finiteGridVarianceScore
      (namedFiniteVariancePlan (selectCore := selectCore) localize a b hab f depth g) w =
      ∫ coins, finiteCanonicalScoreWith (selectCore := selectCore) chartExitPayoff
        localize a b f depth g w coins ∂(walkCoinLaw d).prod (walkCoinLaw d) := by
  let r := finiteObservedGrid V selectCore w
  let plans := namedFiniteVariancePlan (selectCore := selectCore) localize a b hab f depth g
  have hsel := namedVarianceReport_iff_physicalSources (selectCore := selectCore)
    localize a b w hv
  by_cases h : NamedVarianceReport (selectCore := selectCore) localize a b r
  · have hplan : ∃ plan, plans r = some plan := by
      unfold plans namedFiniteVariancePlan
      rw [dite_eq_left h]
      exact ⟨_,rfl⟩
    obtain ⟨plan,hplan⟩ := hplan
    have hw : w ∈ Finset.univ.map plan.profile := (plan.mem_profile_iff w).mpr rfl
    have hm : fairProfileLaw V.sites V.cuts p (Finset.univ.map plan.profile) ≠ 0 := by
      intro hz
      apply hpos
      exact le_antisymm ((measure_mono (Set.singleton_subset_iff.mpr hw)).trans hz.le) bot_le
    obtain ⟨u,v,n,m,x,z,_,test,hu,hv',h₁,h₂,ht,hscore⟩ :=
      namedFiniteVariancePlan_sample_score localize a b hab f depth g hplan hmarked w rfl hv p
        hm hR hf
    have hstart₁ := reportPhysicalSource_head_namedReturn w hv (hmarked w) a u hu
    have hstart₂ := reportPhysicalSource_head_namedReturn w hv (hmarked w) b v hv'
    obtain ⟨ho,_⟩ := hsel.mp h
    have hgate : (∃ o, r = some o ∧ localize o) ∧
        (∃ u : (reportBox V w).graph.Source, reportSourceName (V := V) w u = .inr a) ∧
        (∃ v : (reportBox V w).graph.Source, reportSourceName (V := V) w v = .inr b) :=
      ⟨ho,⟨u,hu⟩,⟨v,hv'⟩⟩
    rw [hscore]
    apply integral_congr_ae
    filter_upwards [] with coins
    unfold finiteCanonicalScoreWith twoTapeExitScore
    rw [ite_eq_left hgate]
    dsimp only
    rw [h₁,h₂,hstart₁,hstart₂,ht]
    rfl
  · have hgate : ¬ ((∃ o, r = some o ∧ localize o) ∧
        (∃ u : (reportBox V w).graph.Source, reportSourceName (V := V) w u = .inr a) ∧
        (∃ v : (reportBox V w).graph.Source, reportSourceName (V := V) w v = .inr b)) := by
      rintro ⟨ho,⟨u,hu⟩,v,hv'⟩
      exact h (hsel.mpr ⟨ho,u,v,hu,hv'⟩)
    have hn : plans r = none := dif_neg h
    change finiteGridVarianceScoreFor plans w r = _
    unfold finiteGridVarianceScoreFor
    rw [hn]
    rw [← integral_zero (G := ℝ) (μ := (walkCoinLaw d).prod (walkCoinLaw d))]
    apply integral_congr_ae
    filter_upwards [] with coins
    unfold finiteCanonicalScoreWith twoTapeExitScore
    rw [ite_eq_right hgate]

/-- Invalid reports are omitted by the plan and by the physical score. -/
theorem namedFiniteVariancePlan_eq_canonicalScore_of_atom
    (localize : FiniteObservedGrid V → Prop) (a b : State d) (hab : a ≠ b)
    (f : State d → ℂ) (depth : ℕ)
    (g : Option (FiniteObservedGrid V) → List (Option (PhysicalDart d)) → ℂ)
    (hmarked : ∀ (y : FairProfile V.sites V.cuts) (x : V.sites),
      x.val ∈ reportCore V selectCore y → reportFlags V y x = true)
    (w : FairProfile V.sites V.cuts) (p : ℝ)
    (hpos : fairProfileLaw V.sites V.cuts p {w} ≠ 0)
    {R : ℝ} (hR : 0 ≤ R) (hf : ∀ x, ‖f x‖ ≤ R) :
    finiteGridVarianceScore
      (namedFiniteVariancePlan (selectCore := selectCore) localize a b hab f depth g) w =
      ∫ coins, finiteCanonicalScoreWith (selectCore := selectCore) chartExitPayoff
        localize a b f depth g w coins ∂(walkCoinLaw d).prod (walkCoinLaw d) := by
  by_cases hw : validMarkedProfile V w
  · exact namedFiniteVariancePlan_eq_canonicalScore localize a b hab f depth g hmarked w hw
      p hpos hR hf
  · have hr : finiteObservedGrid V selectCore w = none := by simp [finiteObservedGrid,hw]
    have hn : ¬ NamedVarianceReport (selectCore := selectCore) localize a b none := by
      rintro ⟨_,_,⟨o,ho,_⟩,_⟩
      contradiction
    unfold finiteGridVarianceScore finiteGridVarianceScoreFor
    rw [hr]
    have hp : namedFiniteVariancePlan (selectCore := selectCore) localize a b hab f depth g
        none = none := dite_eq_right hn
    rw [hp,← integral_zero (G := ℝ) (μ := (walkCoinLaw d).prod (walkCoinLaw d))]
    apply integral_congr_ae
    filter_upwards [] with coins
    unfold finiteCanonicalScoreWith twoTapeExitScore
    simp only [hr,reduceCtorEq,false_and,exists_const,ite_false]

set_option maxHeartbeats 1200000 in
theorem measurable_finiteCanonicalScoreWith_coins
    (readout : PortWalkChart d → PhysicalDart d → (State d → ℂ) → (ℕ → PortCoin d) → ℂ)
    (hread : ∀ A a f, Measurable (readout A a f))
    (localize : FiniteObservedGrid V → Prop) (a b : State d) (f : State d → ℂ) (depth : ℕ)
    (g : Option (FiniteObservedGrid V) → List (Option (PhysicalDart d)) → ℂ)
    (w : FairProfile V.sites V.cuts) :
    Measurable (finiteCanonicalScoreWith (selectCore := selectCore) readout localize a b f depth g w) := by
  unfold finiteCanonicalScoreWith
  exact measurable_twoTapeExitScore _ _ _ _ (hread _ _ _) (hread _ _ _)

theorem abs_finiteCanonicalScoreWith_le
    (readout : PortWalkChart d → PhysicalDart d → (State d → ℂ) → (ℕ → PortCoin d) → ℂ)
    (localize : FiniteObservedGrid V → Prop) (a b : State d) (f : State d → ℂ) (depth : ℕ)
    (g : Option (FiniteObservedGrid V) → List (Option (PhysicalDart d)) → ℂ)
    {R : ℝ} (hR : 0 ≤ R) (hf : ∀ x, ‖f x‖ ≤ R) (hg : ∀ r p, ‖g r p‖ ≤ R)
    (hread : ∀ A a coins, ‖readout A a f coins‖ ≤ R)
    (w : FairProfile V.sites V.cuts) (coins : (ℕ → PortCoin d) × (ℕ → PortCoin d)) :
    |finiteCanonicalScoreWith (selectCore := selectCore) readout localize a b f depth g w coins| ≤
      7 * R^2 := by
  unfold finiteCanonicalScoreWith twoTapeExitScore
  dsimp only
  split
  · apply exitScore_abs_le
    · cases terminalReadout _ _ _ <;> simp [hf,hR]
    · cases terminalReadout _ _ _ <;> simp [hf,hR]
    · exact hg _ _
    · exact hread _ _ _
    · exact hread _ _ _
  · simp [pow_nonneg hR]

/-- Finite annealed inequality for localized, physically named first
route tests at a specified pair of rooted cut halves. -/
theorem retainedGrid_namedLocalizedScore_le {B b : ℕ} [NeZero B]
    (digits : Fin d → ℕ → Fin b) (n : ℕ)
    (lineCap trailCap incompleteCap expansion : ℝ) (cut : PhysicalBond d → Bool)
    (p : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank)
    (a b' : State d) (hab : a ≠ b') (f : State d → ℂ) (depth : ℕ) :
    let V := CutVolume.mk (digitRootBox B digits n) cut
    let K := retainedGridReportCore (B := B) digits n lineCap trailCap incompleteCap expansion cut
    ∀ (localize : FiniteObservedGrid V → Prop)
      (g : Option (FiniteObservedGrid V) → List (Option (PhysicalDart d)) → ℂ),
    (∫ z, finiteGridVarianceScore
      (namedFiniteVariancePlan (selectCore := K) localize a b' hab f depth g)
      (sharedFairProfile V rank hr z)
      ∂(markedEnvironmentLaw d p).prod (commonSignLaw d)) ≤ 0 := by
  intro V K localize g
  exact retainedGrid_finiteLocalizedScore_le digits n lineCap trailCap incompleteCap expansion
    cut p rank hr _

/-- The one-source residual from the actual exit and the uniform
outgoing walk, localized using only the finite graph report. -/
noncomputable def finiteCanonicalSingleMeanWith
    (readout : PortWalkChart d → PhysicalDart d → (State d → ℂ) → (ℕ → PortCoin d) → ℂ)
    (localize : FiniteObservedGrid V → Prop) (a : State d) (f : State d → ℂ)
    (w : FairProfile V.sites V.cuts) (tape : ℕ → PortCoin d) : ℂ :=
  let r := finiteObservedGrid V selectCore w
  let ω := reportω V w
  let K := reportCore V selectCore w
  let O := V.orientationFromSigns ω K (reportSigns V w)
  let A := physicalPortWalkChart V ω K O
  let start := ((namedReturn ω (finiteBoxCut V) (K : Set (Site d)) (.inr a)).map Prod.snd).getD (.inr a)
  let actual := ((terminalReadout ω (keptBonds V.sites V.cuts) (reverseState a)).map
    (f ∘ Prod.snd)).getD 0
  if (∃ o, r = some o ∧ localize o) ∧
      (∃ u : (reportBox V w).graph.Source, reportSourceName (V := V) w u = .inr a) then
    actual - readout A start f tape
  else 0

theorem measurable_finiteCanonicalSingleMeanWith_tape
    (readout : PortWalkChart d → PhysicalDart d → (State d → ℂ) → (ℕ → PortCoin d) → ℂ)
    (hread : ∀ A q f, Measurable (readout A q f))
    (localize : FiniteObservedGrid V → Prop) (a : State d) (f : State d → ℂ)
    (w : FairProfile V.sites V.cuts) :
    Measurable (finiteCanonicalSingleMeanWith (selectCore := selectCore) readout localize a f w) := by
  unfold finiteCanonicalSingleMeanWith
  dsimp only
  split
  · exact measurable_const.sub (hread _ _ _)
  · exact measurable_const

theorem norm_finiteCanonicalSingleMeanWith_le
    (readout : PortWalkChart d → PhysicalDart d → (State d → ℂ) → (ℕ → PortCoin d) → ℂ)
    (localize : FiniteObservedGrid V → Prop) (a : State d) (f : State d → ℂ)
    {R : ℝ} (hR : 0 ≤ R) (hf : ∀ q, ‖f q‖ ≤ R)
    (hread : ∀ A q tape, ‖readout A q f tape‖ ≤ R)
    (w : FairProfile V.sites V.cuts) (tape : ℕ → PortCoin d) :
    ‖finiteCanonicalSingleMeanWith (selectCore := selectCore) readout localize a f w tape‖ ≤ 2 * R := by
  unfold finiteCanonicalSingleMeanWith
  dsimp only
  split
  · refine (norm_sub_le _ _).trans ((add_le_add ?_ (hread _ _ _)).trans_eq (by ring))
    cases terminalReadout _ _ _ <;> simp [hR,hf]
  · simpa using mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) hR

private theorem namedSource_congr {B D : BoxOrientation V.sites V.cuts} (h : B = D)
    (a : State d) :
    (∃ s : B.graph.Source, exposureLabelName B s.val = .inr a) ↔
    (∃ s : D.graph.Source, exposureLabelName D s.val = .inr a) := by rw [h]

set_option maxHeartbeats 1100000 in
/-- On a valid physical report fibre, integration of the common walk
tape is exactly the centered assigned exit of that report. -/
theorem finiteCanonicalSingleMean_report_integral
    (localize : FiniteObservedGrid V → Prop) (a : State d) (f : State d → ℂ)
    (y : FairProfile V.sites V.cuts) (hy : validMarkedProfile V y)
    (hl : ∃ o, finiteObservedGrid V selectCore y = some o ∧ localize o)
    (s : (reportBox V y).graph.Source) (hs : reportSourceName (V := V) y s = .inr a)
    (hmarked : ∀ (w : FairProfile V.sites V.cuts) (x : V.sites),
      x.val ∈ reportCore V selectCore w → reportFlags V w x = true)
    (p : ℝ) (hpos : fairProfileLaw V.sites V.cuts p
      (Finset.univ.map ((reportBox V y).compressedFairProfile (reportFlags V y)
        (reportKnown V selectCore y) (reportFeasible V selectCore y hy))) ≠ 0)
    {R : ℝ} (hR : 0 ≤ R) (hf : ∀ x, ‖f x‖ ≤ R)
    (X : (reportCompression V selectCore y hy).graph.AcyclicAssignments ×
      (reportBox V y).InactiveCompletions (reportFlags V y) (reportKnown V selectCore y)) :
    let B := reportBox V y
    let W := reportFeasible V selectCore y hy
    let C := reportCompression V selectCore y hy
    let w := B.compressedFairProfile (reportFlags V y) (reportKnown V selectCore y) W X
    let v := reportTerminalPayoff (selectCore := selectCore) y hy f
    let e := (C.source s).val
    (∫ tape, finiteCanonicalSingleMeanWith (selectCore := selectCore) chartExitPayoff
      localize a f w tape ∂walkCoinLaw d) =
      terminalPayoff B (reportFlags V y) (reportKnown V selectCore y) W v e X.1 -
        initialPhysicalSourceMean B (reportFlags V y) (reportKnown V selectCore y) W v e := by
  intro B W C w v e
  have hw' := (B.mem_compressedFairProfile_iff (reportFlags V y) (reportKnown V selectCore y) W w).mp
    (Finset.mem_map.mpr ⟨X,Finset.mem_univ _,rfl⟩)
  have hwEq := (finiteObservedGrid_fibre V selectCore y hy w).mpr hw'
  have hwEq' : finiteObservedGrid V selectCore y = finiteObservedGrid V selectCore w := hwEq.symm
  have hw : validMarkedProfile V w := by
    by_contra h
    obtain ⟨o, ho, _⟩ := hl
    rw [ho,show finiteObservedGrid V selectCore w = none by simp [finiteObservedGrid,h]] at hwEq'
    contradiction
  have hGeom := (finiteObservedGrid_data_eq V selectCore hy hw hwEq').1
  obtain ⟨t,ht⟩ := (namedSource_congr hGeom a).mp ⟨s,hs⟩
  have hLocal : ∃ o, finiteObservedGrid V selectCore w = some o ∧ localize o := hwEq' ▸ hl
  obtain ⟨n,q,hq,hExit⟩ := namedPlan_physicalExit_readout (selectCore := selectCore)
    y hy f a s hs X.1 X.2
  let Ky := reportCore V selectCore y
  let Ay := physicalPortWalkChart V (reportω V y) Ky
    (V.orientationFromSigns (reportω V y) Ky (reportSigns V y))
  let sy := ((namedReturn (reportω V y) (finiteBoxCut V) (Ky : Set (Site d))
    (.inr a)).map Prod.snd).getD (.inr a)
  have hChart := finiteObservedGrid_chart_eq hy hw (hmarked y) (hmarked w) hwEq'
  have hHead := finiteObservedGrid_sourceHead_eq hy hw (hmarked y) (hmarked w) hwEq'
    s t (hs.trans ht.symm)
  have hStartY := reportPhysicalSource_head_namedReturn y hy (hmarked y) a s hs
  have hStartW := reportPhysicalSource_head_namedReturn w hw (hmarked w) a t ht
  have hStart := hStartY.trans (hHead.trans hStartW.symm)
  have hMean := initialPhysicalSourceMean_eq_chartExitPayoff V (reportω V y) (reportSigns V y)
    Ky (reportFlags V y) (reportBlank V y hy) (hmarked y) f hR hf X.1 ⟨e,(C.source s).property⟩ p hpos
  have hPay := reportTerminalPayoff_eq_chartPayoff (selectCore := selectCore) y hy (hmarked y) f
  have hMean' : initialPhysicalSourceMean B (reportFlags V y) (reportKnown V selectCore y) W v e =
      ∫ tape, chartExitPayoff Ay sy f tape ∂walkCoinLaw d := by
    have hSy : sy = _ := hStartY
    rw [hSy]
    unfold v
    rw [hPay]
    exact hMean
  have hPoint (tape : ℕ → PortCoin d) :
      finiteCanonicalSingleMeanWith (selectCore := selectCore) chartExitPayoff localize a f w tape =
        f q - chartExitPayoff Ay sy f tape := by
    unfold finiteCanonicalSingleMeanWith
    have hq' : terminalReadout (reportω V w) (keptBonds V.sites V.cuts)
        (reverseState a) = some (n,q) := hq
    rw [ite_eq_left ⟨hLocal,⟨t,ht⟩⟩, hq', ← hChart, ← hStart]
    rfl
  simp_rw [hPoint]
  rw [integral_sub (integrable_const _)
    (Integrable.of_bound (measurable_chartExitPayoff Ay sy f).aestronglyMeasurable R
      (ae_of_all _ fun tape => chartExitPayoff_norm_le Ay sy f hR hf tape)),
    integral_const, hExit, hMean']
  simp


private theorem finiteCanonicalSingleMean_annealed (p : ℝ)
    (localize : FiniteObservedGrid V → Prop) (a : State d) (f : State d → ℂ)
    (L : ℂ →L[ℝ] ℝ)
    (hmarked : ∀ (w : FairProfile V.sites V.cuts) (x : V.sites),
      x.val ∈ reportCore V selectCore w → reportFlags V w x = true)
    {R : ℝ} (hR : 0 ≤ R) (hf : ∀ x, ‖f x‖ ≤ R) :
    (∑ w : FairProfile V.sites V.cuts, (fairProfileLaw V.sites V.cuts p {w}).toReal *
      L (∫ tape, finiteCanonicalSingleMeanWith (selectCore := selectCore)
        chartExitPayoff localize a f w tape ∂walkCoinLaw d)) = 0 := by
  let μ := fairProfileLaw V.sites V.cuts p
  let obs := finiteObservedGrid V selectCore
  let cost (w : FairProfile V.sites V.cuts) :=
    L (∫ tape, finiteCanonicalSingleMeanWith (selectCore := selectCore)
      chartExitPayoff localize a f w tape ∂walkCoinLaw d)
  letI : Fintype (BoxFlags V) := inferInstance
  letI : Fintype (BoxBits V) := inferInstance
  letI : Fintype (BoxKnown V) := inferInstance
  letI : Fintype (FiniteObservedGrid V) :=
    instFintypeProd (BoxFlags V) (BoxBits V × BoxBits V × BoxKnown V)
  have hfib (r : Option (FiniteObservedGrid V)) :
      let F := @Finset.filter (FairProfile V.sites V.cuts)
        (fun w => obs w = r) (fun _ => Classical.propDecidable _) Finset.univ
      μ F ≠ 0 → (∑ w ∈ F, ((μ[{w} | (F : Set _)]).toReal) * cost w) = 0 := by
    intro F hpos
    have memF (w : FairProfile V.sites V.cuts) : w ∈ F ↔ obs w = r := by
      simp [F]
    by_cases h : ∃ (y : FairProfile V.sites V.cuts), validMarkedProfile V y ∧
      obs y = r ∧ (∃ o, r = some o ∧ localize o) ∧
      (∃ s : (reportBox V y).graph.Source, reportSourceName (V := V) y s = .inr a)
    · obtain ⟨y,hy,hr,hLoc,s,hs⟩ := h
      let B := reportBox V y
      let W := reportFeasible V selectCore y hy
      let K := B.compressedFairProfile (reportFlags V y) (reportKnown V selectCore y) W
      have hF : F = Finset.univ.map K := by
        ext w
        rw [memF, ← hr]
        exact (finiteObservedGrid_fibre V selectCore y hy w).trans
          (B.mem_compressedFairProfile_iff (reportFlags V y) (reportKnown V selectCore y) W w).symm
      rw [hF] at hpos ⊢
      rw [Finset.sum_map]
      have hLoc' : ∃ o, finiteObservedGrid V selectCore y = some o ∧ localize o := by
        change ∃ o, obs y = some o ∧ localize o
        rwa [hr]
      have hmean := fairJoint_initialPhysicalSourceMean_centered B (reportFlags V y)
        (reportKnown V selectCore y) W p hpos (reportTerminalPayoff (selectCore := selectCore) y hy f)
        ((reportCompression V selectCore y hy).source s).val
      have hreal := congrArg L hmean
      simp only [map_sum, map_zero, ← Complex.real_smul, map_smul, smul_eq_mul] at hreal
      refine (Finset.sum_congr rfl fun X _ => ?_).trans hreal
      have hx := finiteCanonicalSingleMean_report_integral localize a f y hy hLoc' s hs
        hmarked p hpos hR hf X
      change _ * cost (K X) = _
      rw [show cost (K X) = L _ from congrArg L hx]
      simp only [BoxOrientation.fairJointAtom,Finset.map_singleton,Finset.coe_singleton, μ, K]
      rfl
    · refine Finset.sum_eq_zero fun w hw => ?_
      have hgate : ¬ ((∃ o, obs w = some o ∧ localize o) ∧
          (∃ s : (reportBox V w).graph.Source, reportSourceName (V := V) w s = .inr a)) := by
        rintro ⟨⟨o,ho,hlo⟩,hs⟩
        have hv : validMarkedProfile V w := by
          by_contra hn
          simp [obs,finiteObservedGrid,hn] at ho
        exact h ⟨w,hv,(memF w).mp hw,⟨o,((memF w).mp hw).symm.trans ho,hlo⟩, hs⟩
      have hzero : cost w = 0 := by
        unfold cost finiteCanonicalSingleMeanWith
        dsimp only
        change ¬ ((∃ o, finiteObservedGrid V selectCore w = some o ∧ localize o) ∧
          (∃ u : (reportBox V w).graph.Source, reportSourceName (V := V) w u = .inr a)) at hgate
        simp only [ite_eq_right hgate,integral_zero,map_zero]
      rw [hzero,mul_zero]
  have hle := fairProfile_annealed_le_of_fibres V.sites V.cuts p obs cost (fun _ => 0)
    (fun r hp => (hfib r hp).le)
  have hge := fairProfile_annealed_le_of_fibres V.sites V.cuts p obs (fun w => -cost w) (fun _ => 0)
    (fun r hp => by
      simp only [mul_neg, Finset.sum_neg_distrib, Pi.neg_apply]
      rw [hfib r hp,neg_zero])
  simp only [mul_zero,Finset.sum_const_zero] at hle
  simp only [mul_neg,Finset.sum_neg_distrib,mul_zero,Finset.sum_const_zero,neg_nonpos] at hge
  exact le_antisymm hle hge

/-- Annealed one-source mean, on the common marks and fair signs and
with the independent walk tape integrated in the same probability law. -/
theorem finiteCanonicalSingleMean_common_sample (p : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank)
    (localize : FiniteObservedGrid V → Prop) (a : State d) (f : State d → ℂ)
    (L : ℂ →L[ℝ] ℝ)
    (hmarked : ∀ (w : FairProfile V.sites V.cuts) (x : V.sites),
      x.val ∈ reportCore V selectCore w → reportFlags V w x = true)
    {R : ℝ} (hR : 0 ≤ R) (hf : ∀ x, ‖f x‖ ≤ R) :
    (∫ z, L (∫ tape, finiteCanonicalSingleMeanWith (selectCore := selectCore)
      chartExitPayoff localize a f (sharedFairProfile V rank hr z) tape ∂walkCoinLaw d)
      ∂(markedEnvironmentLaw d p).prod (commonSignLaw d)) = 0 := by
  let F (w : FairProfile V.sites V.cuts) :=
    L (∫ tape, finiteCanonicalSingleMeanWith (selectCore := selectCore)
      chartExitPayoff localize a f w tape ∂walkCoinLaw d)
  have hF : Measurable F := measurable_of_countable _
  change (∫ z, F (sharedFairProfile V rank hr z) ∂_) = _
  rw [← integral_map (measurable_sharedFairProfile V rank hr).aemeasurable hF.aestronglyMeasurable,
    sharedFairProfile_map V rank hr p]
  rw [integral_fintype]
  · exact finiteCanonicalSingleMean_annealed (selectCore := selectCore) p localize a f L hmarked hR hf
  · exact Integrable.of_finite


/-- With coincident sources, subtracting the two tests isolates a single
linear residual. The zero-payoff score supplies the graph-source gate.
This identity is pointwise and invokes no coincident-source variance
inequality. -/
theorem finiteCanonicalScore_singleMean_contrast
    (readout : PortWalkChart d → PhysicalDart d → (State d → ℂ) → (ℕ → PortCoin d) → ℂ)
    (hzero : ∀ A q tape, readout A q (fun _ => 0) tape = 0)
    (localize : FiniteObservedGrid V → Prop) (a : State d) (f : State d → ℂ) (t : ℂ)
    (w : FairProfile V.sites V.cuts) (coins : (ℕ → PortCoin d) × (ℕ → PortCoin d)) :
    finiteCanonicalScoreWith (selectCore := selectCore) readout localize a a f 0 (fun _ _ => t) w coins -
      finiteCanonicalScoreWith (selectCore := selectCore) readout localize a a f 0 (fun _ _ => 0) w coins -
      finiteCanonicalScoreWith (selectCore := selectCore) readout localize a a (fun _ => 0) 0
        (fun _ _ => t) w coins =
      2 * ⟪t, finiteCanonicalSingleMeanWith (selectCore := selectCore)
        readout localize a f w coins.2⟫_ℝ := by
  unfold finiteCanonicalScoreWith twoTapeExitScore finiteCanonicalSingleMeanWith
  simp only [and_self]
  split
  · rename_i h
    simp only [ite_eq_left h, real_inner_complex_eq_payoffPair, hzero]
    have hz : ((terminalReadout (reportω V w) (keptBonds V.sites V.cuts)
      (reverseState a)).map ((fun _ : State d => (0 : ℂ)) ∘ Prod.snd)).getD 0 = 0 := by
      cases terminalReadout _ _ _ <;> rfl
    rw [hz]
    unfold exitScore payoffPair
    simp
    ring
  · rename_i h
    simp only [ite_eq_right h, sub_zero, inner_zero_right, mul_zero]


end

end LorentzMirror.Homogenization
