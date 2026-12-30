import LorentzMirror.Homogenization.PositiveObservedCore
import LorentzMirror.Homogenization.SpatialHarmonicSlots
import LorentzMirror.Homogenization.SpatialPrefixHarmonic

open Filter MeasureTheory
open scoped Classical Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b d B : ℕ} [NeZero b] [NeZero B]

/-- Read the walk chart from its actual positive-rate observed sign field. -/
noncomputable def positiveObservedChart (L M K slope : ℝ) (z : RootedSignedSample b d) :
    PortWalkChart d :=
  infinitePhysicalPortWalkChart (sampleMatching z.1) (sampleCut z.1)
    (positiveSampleCore (B := B) L M K slope z.1) z.2

theorem ae_positiveObservedChart_eq_rooted (L M K slope : ℝ) (p : ℝ) (rate : I)
    (hb : 1 < b) (hpos : 0 < (rate : ℝ)) (rank : State d → ℕ) :
    ∀ᵐ z ∂rootedSignedLaw b d p rate,
      positiveObservedChart (B := B) L M K slope (observePositiveSigns rank z) =
        rootedInfiniteChart (B := B) L M K slope rank z := by
  let ν := (gridDigitLaw b d).prod (markedCutSampleLaw d p rate)
  have hc := (Measure.quasiMeasurePreserving_fst (μ := ν) (ν := commonSignLaw d)).ae
    (ae_positiveSampleCore_eq (B := B) L M K slope p rate hb hpos)
  filter_upwards [hc] with z hz
  let O := positiveObservedChart (B := B) L M K slope (observePositiveSigns rank z)
  unfold rootedInfiniteChart positiveObservedChart
  change infinitePhysicalPortWalkChart (sampleMatching z.1) (sampleCut z.1)
      (positiveSampleCore (B := B) L M K slope z.1) (positiveForward rank z) = _
  rw [hz]
  unfold infinitePhysicalPortWalkChart
  congr
  funext x
  apply Finset.filter_congr
  intro q _
  simp only [positiveForward,decide_eq_true_eq]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.2⟩,fun h => ⟨h.1,h.2.1,h.2⟩⟩

private theorem namedReturnHead_shift (ω : Environment d) (cut : PhysicalBond d → Bool)
    (K : Set (Site d)) (x : Site d) (a : PhysicalDart d) :
    shiftDart x (((namedReturn (translate x ω) (cut ∘ shiftBond x) ((x + ·) ⁻¹' K) a).map Prod.snd).getD a) =
      ((namedReturn ω cut K (shiftDart x a)).map Prod.snd).getD (shiftDart x a) := by
  rw [namedReturn_cellTranslate]
  cases namedReturn (translate x ω) (cut ∘ shiftBond x) ((x + ·) ⁻¹' K) a <;> rfl

private theorem positiveChart_cov (ω : Environment d) (cut : PhysicalBond d → Bool)
    (K : Set (Site d)) (x : Site d) (bit : State d → Bool) :
    let A := infinitePhysicalPortWalkChart ω cut K bit
    let C := infinitePhysicalPortWalkChart (translate x ω) (cut ∘ shiftBond x)
      ((x + ·) ⁻¹' K) (bit ∘ shiftState x)
    (∀ y, C.outgoing y = A.outgoing (x+y)) ∧
    ∀ a, shiftDart x (C.jumpEnd a) = A.jumpEnd (shiftState x a) := by
  intro A C
  constructor
  · intro y
    ext q
    rw [mem_infinitePhysicalOutgoingPorts_iff,mem_infinitePhysicalOutgoingPorts_iff]
    exact and_congr Iff.rfl (and_congr (active_shift_infiniteKept ω cut x (y,q)) Iff.rfl)
  · intro a
    exact namedReturnHead_shift ω cut K x (.inl a)

private theorem chart_headAt_shift (A C : PortWalkChart d) (x : Site d)
    (hout : ∀ y, C.outgoing y = A.outgoing (x+y))
    (hend : ∀ a, shiftDart x (C.jumpEnd a) = A.jumpEnd (shiftState x a))
    (a : PhysicalDart d) (tape : ℕ → PortCoin d) (n : ℕ) :
    shiftDart x (C.headAt a tape n) = A.headAt (shiftDart x a) tape n := by
  have hstep (q : PortCoin d) (t : PhysicalDart d) :
      shiftDart x (C.nextHead t q) = A.nextHead (shiftDart x t) q := by
    cases t with
    | inr s => rfl
    | inl s =>
      change shiftDart x (C.nextHead (.inl s) q) = A.nextHead (.inl (shiftState x s)) q
      dsimp only [PortWalkChart.nextHead]
      rw [hout]
      change shiftDart x (match selectPhysicalPort (A.outgoing (x+s.1)) q with
        | none => Sum.inl s
        | some p => C.jumpEnd (s.1,p)) =
        (match selectPhysicalPort (A.outgoing (x+s.1)) q with
        | none => Sum.inl (shiftState x s)
        | some p => A.jumpEnd (x+s.1,p))
      cases (selectPhysicalPort (A.outgoing (x+s.1)) q) with
      | none => rfl
      | some p => exact hend (s.1,p)
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [PortWalkChart.headAt,PortWalkChart.headAt,← ih]
    exact hstep _ _

theorem chartWalkMean_shift (A C : PortWalkChart d) (x : Site d)
    (hout : ∀ y, C.outgoing y = A.outgoing (x+y))
    (hend : ∀ a, shiftDart x (C.jumpEnd a) = A.jumpEnd (shiftState x a))
    (f : State d → ℂ) (hf : ∀ a, ‖f a‖ ≤ 1) (a : PhysicalDart d) :
    chartWalkMean C a (f ∘ shiftState x) = chartWalkMean A (shiftDart x a) f := by
  have hl := chartWalkMean_tendsto_prefix C a (f ∘ shiftState x) zero_le_one (fun s => hf _)
  have hr := chartWalkMean_tendsto_prefix A (shiftDart x a) f zero_le_one hf
  refine tendsto_nhds_unique hl (hr.congr fun n => ?_)
  apply integral_congr_ae
  refine Eventually.of_forall fun tape => ?_
  unfold chartExitPrefix
  rw [← chart_headAt_shift A C x hout hend a tape n]
  cases C.headAt a tape n <;> rfl

/-- The original positive observed chart, with actual labeled heads,
translates in every entire cell on a common full-measure event. -/
theorem ae_positiveObservedChart_shift (L M K slope : ℝ) (p : ℝ) (rate : I)
    (hb : 1 < b) (rank : State d → ℕ) :
    ∀ᵐ z ∂positiveObservedLaw b d p rate rank, ∀ q,
      let x := cellOffset B q
      let A := positiveObservedChart (B := B) L M K slope z
      let C := positiveObservedChart (B := B) L M K slope (shiftPositiveObserved (B := B) q z)
      (∀ y, C.outgoing y = A.outgoing (x+y)) ∧
        ∀ a, shiftDart x (C.jumpEnd a) = A.jumpEnd (shiftState x a) := by
  let ν := (gridDigitLaw b d).prod (markedCutSampleLaw d p rate)
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  have hp : MeasurePreserving (Prod.fst : RootedSignedSample b d → RootedGridSample b d)
      (positiveObservedLaw b d p rate rank) ν := by
    refine ⟨measurable_fst,?_⟩
    rw [positiveObservedLaw,Measure.map_map measurable_fst (measurable_observePositiveSigns rank)]
    exact (measurePreserving_fst (μ := ν) (ν := commonSignLaw d)).map_eq
  filter_upwards [hp.quasiMeasurePreserving.ae (ae_positiveSampleCore_translate (B := B) L M K slope p rate hb)]
    with z hz
  intro q
  let x := cellOffset B q
  let S := positiveSampleCore (B := B) L M K slope z.1
  have hS : positiveSampleCore (B := B) L M K slope (shiftPositiveGeometry (B := B) q z.1) =
      (x + ·) ⁻¹' S := Set.ext (hz q)
  simp only [positiveObservedChart]
  change let A := infinitePhysicalPortWalkChart (sampleMatching z.1) (sampleCut z.1) S z.2
    let C := infinitePhysicalPortWalkChart (translate x (sampleMatching z.1))
      (sampleCut z.1 ∘ shiftBond x)
      (positiveSampleCore (B := B) L M K slope (shiftPositiveGeometry (B := B) q z.1)) (z.2 ∘ shiftState x)
    (∀ y, C.outgoing y = A.outgoing (x+y)) ∧
      ∀ a, shiftDart x (C.jumpEnd a) = A.jumpEnd (shiftState x a)
  rw [hS]
  exact positiveChart_cov (sampleMatching z.1) (sampleCut z.1) S x z.2

end LorentzMirror.Homogenization
