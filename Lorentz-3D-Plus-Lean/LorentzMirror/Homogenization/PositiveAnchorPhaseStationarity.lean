import LorentzMirror.Homogenization.SpatialAnchorValue
import LorentzMirror.Homogenization.PositiveObservedGradientShift
import LorentzMirror.Homogenization.ActualAnchorTranslation

open Filter MeasureTheory
open LorentzMirror.Retention LorentzMirror.Moments
open scoped Classical unitInterval InnerProductSpace

namespace LorentzMirror.Homogenization

variable {b d B : ℕ} [NeZero b] [NeZero B]

/-- Decode the physical anchor value directly from the actual observed
positive graph. The observed law retains geometry and the complete
physical outgoing signs. -/
noncomputable def positiveObservedAnchorValue (L M K h : ℝ)
    (f : State d → ℂ) (ref : Port d) (q : Site d) (z : RootedSignedSample b d) : ℂ :=
  match zeroCutAnchor (B := B) L M K h (sampleMark z.1) (sampleMatching z.1) (sampleDigits z.1) q with
  | none => 0
  | some (_,a) =>
    chartWalkMean (reportedWalkChart (positiveObservedReport (B := B) L M K h z)) (.inl (a,ref)) f

local instance positiveAnchorGraphReadoutSpace : MeasurableSpace (RootedGraphReadout d) := ⊤
local instance positiveAnchorOptionSpace : MeasurableSpace (Option (ℕ × Site d)) := ⊤
local instance positiveAnchorOptionSingleton : MeasurableSingletonClass (Option (ℕ × Site d)) :=
  ⟨fun _ => trivial⟩

set_option maxHeartbeats 400000 in
theorem measurable_positiveObservedAnchorValue (L M K h : ℝ)
    (f : State d → ℂ) (ref : Port d) (q : Site d) :
    Measurable (positiveObservedAnchorValue (B := B) (b := b) L M K h f ref q) := by
  let g (z : RootedSignedSample b d) : RootedZeroCutSample b d := (z.1.1,z.1.2.1)
  let gate (z : RootedZeroCutSample b d) := zeroCutAnchor (B := B) L M K h
    (fun y => (z.2 y).1) (fun y => (z.2 y).2) (fun i m => z.1 (i,m)) q
  let a := gate ∘ g
  have hg : Measurable g := (measurable_fst.comp measurable_fst).prodMk
    (measurable_fst.comp (measurable_snd.comp measurable_fst))
  have hgate : Measurable gate := measurable_zeroCutAnchor (B := B) (b := b) L M K h q
  have ha : Measurable a := hgate.comp hg
  let F (z : RootedSignedSample b d × Option (ℕ × Site d)) : ℂ :=
    match z.2 with
    | none => 0
    | some (_,a) => chartWalkMean
        (reportedWalkChart (positiveObservedReport (B := B) L M K h z.1)) (.inl (a,ref)) f
  have hF : Measurable F := by
    apply measurable_from_prod_countable_left (f := F)
    rintro (_ | ⟨m,x⟩)
    · exact measurable_const
    · change Measurable (fun z : RootedSignedSample b d => chartWalkMean
        (reportedWalkChart (positiveObservedReport (B := B) L M K h z)) (.inl (x,ref)) f)
      have hmean : Measurable (fun g : RootedGraphReport d =>
          chartWalkMean (reportedWalkChart g) (.inl (x,ref)) f) :=
        measurable_reportedWalkMean_from (fun _ => .inl (x,ref)) measurable_const f
      exact hmean.comp (measurable_positiveObservedReport (B := B) (b := b) L M K h)
  let Pair (z : RootedSignedSample b d) : RootedSignedSample b d × Option (ℕ × Site d) := (z,a z)
  have hI : Measurable Pair := measurable_id.prodMk ha
  change Measurable (F ∘ Pair)
  exact hF.comp hI

theorem ae_positiveObservedAnchorValue_eq_spatialAnchorValue (L M K h : ℝ)
    (f : State d → ℂ) (ref : Port d) (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ))
    (hb : 1 < b) (rank : State d → ℕ) :
    ∀ᵐ z ∂rootedSignedLaw b d p rate, ∀ q,
      positiveObservedAnchorValue (B := B) L M K h f ref q (observePositiveSigns rank z) =
        spatialAnchorValue (B := B) L M K h rank f ref q z := by
  let O := observePositiveSigns (b := b) rank
  have hm := measurable_observePositiveSigns (b := b) rank
  have hE := ae_positiveObservedReport_chart (B := B) L M K h p rate hpos rank hb ref
  have hmp : MeasurePreserving O (rootedSignedLaw b d p rate) (positiveObservedLaw b d p rate rank) :=
    ⟨hm,rfl⟩
  filter_upwards [hmp.quasiMeasurePreserving.ae hE,
    ae_positiveObservedChart_eq_rooted (B := B) L M K h p rate hb hpos rank] with z he hw
  intro q
  have hc : reportedWalkChart (positiveObservedReport (B := B) L M K h (O z)) =
      reportedWalkChart (rootedGraphReport (B := B) L M K h rank z) :=
    he.trans (hw.trans (reportedWalkChart_eq_rootedInfiniteChart L M K h rank z ref).symm)
  unfold positiveObservedAnchorValue spatialAnchorValue
  change (match zeroCutAnchor (B := B) L M K h (sampleMark z.1) (sampleMatching z.1)
      (sampleDigits z.1) q with
    | none => 0
    | some (_,a) => chartWalkMean (reportedWalkChart (positiveObservedReport (B := B) L M K h (O z)))
        (.inl (a,ref)) f) =
    (match zeroCutAnchor (B := B) L M K h (sampleMark z.1) (sampleMatching z.1) (sampleDigits z.1) q with
    | none => 0
    | some (_,a) => chartWalkMean (reportedWalkChart (rootedGraphReport (B := B) L M K h rank z))
        (.inl (a,ref)) f)
  rw [hc]

theorem chartWalkMean_phase (A : PortWalkChart d) (f : State d → ℂ)
    (c : ℂ) (a : PhysicalDart d) :
    chartWalkMean A a (fun s => c * f s) = c * chartWalkMean A a f := by
  unfold chartWalkMean
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun tape => ?_
  by_cases h : ∃ (n : ℕ) (t : State d), A.headAt a tape n = .inr t
  · simp only [chartExitPayoff,dite_eq_left h,chartExitPrefix]
    cases A.headAt a tape (Nat.find h) <;> simp only [Sum.elim_inl,Sum.elim_inr,mul_zero]
  · simp only [chartExitPayoff,dite_eq_right h,mul_zero]

noncomputable def positiveAnchorShiftPhase (B : ℕ) (k : Space d) (ε : ℝ) (q : Site d) : ℂ :=
  Complex.exp ((ε * ⟪k, realSite (cellOffset B q)⟫_ℝ : ℝ) * Complex.I)

theorem norm_positiveAnchorShiftPhase (B : ℕ) (k : Space d) (ε : ℝ) (q : Site d) :
    ‖positiveAnchorShiftPhase B k ε q‖ = 1 := by
  simp [positiveAnchorShiftPhase,Complex.norm_exp]

/-- Centering the positive physical anchor amplitude removes the exact
phase gained by a whole-cell translation of the observed graph. -/
theorem ae_positiveObservedAnchorValue_phase_shift (L M K h : ℝ) (p : ℝ) (rate : I)
    (hpos : 0 < (rate : ℝ)) (hb : 1 < b) (rank : State d → ℕ) (hr : Function.Injective rank)
    (q : Site d) (k : Space d) (ε : ℝ) (ref : Port d) :
    ∀ᵐ z ∂positiveObservedLaw b d p rate rank, ∀ x,
      positiveObservedAnchorValue (B := B) L M K h (midpointFourierPayoff k ε) ref (q+x) z =
        positiveAnchorShiftPhase B k ε q *
          positiveObservedAnchorValue (B := B) L M K h (midpointFourierPayoff k ε) ref x
            (shiftPositiveObserved (B := B) q z) := by
  let T := shiftPositiveObserved (B := B) (b := b) q
  let f := midpointFourierPayoff k ε
  let c := positiveAnchorShiftPhase B k ε q
  let s := cellOffset B q
  have hT := shiftPositiveObserved_preserves (B := B) (b := b) p rate hpos hb q rank hr
  have hreport := ae_positiveObservedReport_chart (B := B) L M K h p rate hpos rank hb ref
  filter_upwards [hreport,hT.quasiMeasurePreserving.ae hreport,
    ae_positiveObservedChart_shift (B := B) L M K h p rate hb rank] with z hA hC hchart
  intro x
  let a (y : Site d) (ζ : RootedSignedSample b d) :=
    zeroCutAnchor (B := B) L M K h (sampleMark ζ.1) (sampleMatching ζ.1) (sampleDigits ζ.1) y
  have hax : (a x (T z)).map (fun t => (t.1,s+t.2)) = a (q+x) z :=
    zeroCutAnchor_cellTranslate (b := b) (B := B) L M K h q x (z.1.1,z.1.2.1)
  have hphase : f ∘ shiftState s = fun t => c * f t :=
    funext (midpointFourierPayoff_shift k ε s)
  unfold positiveObservedAnchorValue
  rw [hA,hC]
  change (match a (q+x) z with
    | none => 0
    | some (_,a) => chartWalkMean (positiveObservedChart (B := B) L M K h z) (.inl (a,ref)) f) =
    c * (match a x (T z) with
    | none => 0
    | some (_,a) => chartWalkMean (positiveObservedChart (B := B) L M K h (T z)) (.inl (a,ref)) f)
  rw [← hax]
  cases a x (T z) with
  | none => simp
  | some v =>
    obtain ⟨m,y⟩ := v
    dsimp only [Option.map_some]
    have hcov := chartWalkMean_shift
      (positiveObservedChart (B := B) L M K h z)
      (positiveObservedChart (B := B) L M K h (T z)) s
      (hchart q).1 (hchart q).2 f (fun t => (norm_midpointFourierPayoff k ε t).le) (.inl (y,ref))
    rw [hphase,chartWalkMean_phase] at hcov
    exact hcov.symm

theorem positiveAnchorShiftPhase_add (B : ℕ) [NeZero B] (k : Space d) (ε : ℝ) (q x : Site d) :
    positiveAnchorShiftPhase B k ε (q+x) =
      positiveAnchorShiftPhase B k ε q * positiveAnchorShiftPhase B k ε x := by
  unfold positiveAnchorShiftPhase
  rw [cellOffset_add,realSite_add,inner_add_right,← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem ae_positiveObservedAnchorCenteredNorm_shift (L M K h : ℝ) (p : ℝ) (rate : I)
    (hpos : 0 < (rate : ℝ)) (hb : 1 < b) (rank : State d → ℕ) (hr : Function.Injective rank)
    (q : Site d) (k : Space d) (ε : ℝ) (ref : Port d) (c : ℂ) :
    ∀ᵐ z ∂positiveObservedLaw b d p rate rank, ∀ x,
      ‖positiveObservedAnchorValue (B := B) L M K h (midpointFourierPayoff k ε) ref (q+x) z -
        c * positiveAnchorShiftPhase B k ε (q+x)‖ =
      ‖positiveObservedAnchorValue (B := B) L M K h (midpointFourierPayoff k ε) ref x
          (shiftPositiveObserved (B := B) q z) - c * positiveAnchorShiftPhase B k ε x‖ := by
  filter_upwards [ae_positiveObservedAnchorValue_phase_shift (B := B) L M K h p rate hpos hb rank hr
    q k ε ref] with z hz
  intro x
  rw [hz x,positiveAnchorShiftPhase_add,← mul_assoc,mul_comm c (positiveAnchorShiftPhase B k ε q),
    mul_assoc,← mul_sub,norm_mul,norm_positiveAnchorShiftPhase,one_mul]

end LorentzMirror.Homogenization
