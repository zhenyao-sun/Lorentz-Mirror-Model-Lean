import LorentzMirror.Homogenization.TerminalMassObservedPalm
import LorentzMirror.Homogenization.TerminalMassAnchorChart
import LorentzMirror.Homogenization.PhysicalSourceCellShift

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical BigOperators Topology unitInterval

namespace LorentzMirror.Homogenization
open Moments Retention
noncomputable section
set_option maxHeartbeats 1000000
variable {d b B : ℕ} [NeZero b] [NeZero B]

private def terminalObservedAnchorMean (L M K h : ℝ)
    (f : State d → ℂ) (ref : Port d) (q : Site d) (R : ℕ) (z : RootedSignedSample b d) : ℂ :=
  exclusionCubeMean (fun y => positiveObservedAnchorValue (B := B) L M K h f ref y z) q R

private theorem measurable_terminalObservedAnchorMean (L M K h : ℝ)
    (f : State d → ℂ) (ref : Port d) (q : Site d) (R : ℕ) :
    Measurable (terminalObservedAnchorMean (B := B) (b := b) L M K h f ref q R) := by
  unfold terminalObservedAnchorMean exclusionCubeMean
  exact (Finset.measurable_sum _ (fun _ _ =>
    measurable_positiveObservedAnchorValue L M K h f ref _)).div_const _

private def terminalObservedError (L M K h : ℝ)
    (f : State d → ℂ) (ref : Port d) (q : Site d) (R : ℕ) (a : State d)
    (z : RootedSignedSample b d) : ℝ :=
  let U t := reportedWalkMean t f (positiveObservedReport (B := B) L M K h z)
  let C := terminalObservedAnchorMean (B := B) L M K h f ref q R z
  ‖U a - C‖ + ‖U (reverseState a) - C‖

private theorem measurable_terminalObservedError (L M K h : ℝ)
    (f : State d → ℂ) (ref : Port d) (q : Site d) (R : ℕ) (a : State d) :
    Measurable (terminalObservedError (B := B) (b := b) L M K h f ref q R a) := by
  have hU (t : State d) := (measurable_reportedWalkMean t f).comp
    (measurable_positiveObservedReport (B := B) (b := b) L M K h)
  have hC := measurable_terminalObservedAnchorMean (B := B) (b := b) L M K h f ref q R
  exact ((hU a).sub hC).norm.add (((hU (reverseState a)).sub hC).norm)

private theorem terminalMassPalmError_eq_observed (L M K h p : ℝ) (rate : I)
    (hpos : 0 < (rate:ℝ)) (hb : 1 < b) (rank : State d → ℕ) (hr : Function.Injective rank)
    (boxes : ℕ → Finset (Site d)) (hex : ∀ x, ∀ᶠ n in atTop, x ∈ boxes n)
    (f : State d → ℂ) (ref : Port d) (q : Site d) (R : ℕ) (a : State d) :
    terminalMassPalmError (b := b) p rate rank a
        (fun t z => reportedWalkMean t f (rootedGraphReport (B := B) L M K h rank z))
        (rootedAnchorMean (B := B) L M K h rank f ref q R) =
      ∫ z, terminalObservedError (B := B) L M K h f ref q R a z
        ∂cond (positiveObservedLaw b d p rate rank) (terminalObservedPair a) := by
  let O := observePositiveSigns (b := b) rank
  let G := terminalObservedError (B := B) (b := b) L M K h f ref q R a
  have hO := observePositiveSigns_terminalPalm_preserves (b := b) p rate hpos rank hr a boxes hex
  have hG := measurable_terminalObservedError (B := B) (b := b) L M K h f ref q R a
  change _ = ∫ z, G z ∂_
  rw [← hO.map_eq,integral_map hO.measurable.aemeasurable hG.aestronglyMeasurable]
  unfold terminalMassPalmError
  apply integral_congr_ae
  filter_upwards [cond_absolutelyContinuous.ae_le
    (ae_positiveObservedAnchorValue_eq_spatialAnchorValue (B := B) (b := b)
      L M K h f ref p rate hpos hb rank)] with z hz
  have hmean : terminalObservedAnchorMean (B := B) L M K h f ref q R (O z) =
      rootedAnchorMean (B := B) L M K h rank f ref q R z := by
    unfold terminalObservedAnchorMean rootedAnchorMean exclusionCubeMean
    simp only [O,hz,rootedAnchorWalkValue_eq_spatialAnchorValue]
  simp only [G,terminalObservedError,O,positiveObservedReport_pullback,hmean]

/-- The absolute Palm error of both physical halves is exactly the
origin-cell error of their translated positive representative. This
uses stationarity of the full signed graph and the common Fourier phase. -/
theorem terminalMassPalmError_fourier_shift (L M K h p : ℝ) (rate : I)
    (hpos : 0 < (rate:ℝ)) (hb : 1 < b) (rank : State d → ℕ) (hr : Function.Injective rank)
    (boxes : ℕ → Finset (Site d)) (hex : ∀ x, ∀ᶠ n in atTop, x ∈ boxes n)
    (k : Space d) (ε : ℝ) (ref : Port d) (q : Site d) (R : ℕ) (a : State d) :
    let f := midpointFourierPayoff k ε
    let U (t : State d) (z : RootedSignedSample b d) :=
      reportedWalkMean t f (rootedGraphReport (B := B) L M K h rank z)
    terminalMassPalmError p rate rank (shiftState (cellOffset B q) a) U
      (rootedAnchorMean (B := B) L M K h rank f ref q R) =
    terminalMassPalmError p rate rank a U
      (rootedAnchorMean (B := B) L M K h rank f ref 0 R) := by
  intro f U
  let x := cellOffset B q
  let T := shiftPositiveObserved (B := B) (b := b) q
  let c := positiveAnchorShiftPhase B k ε q
  let G (q : Site d) (a : State d) := terminalObservedError (B := B) (b := b) L M K h f ref q R a
  have hT := shiftPositiveObserved_terminalPalm_preserves (B := B) (b := b)
    p rate hpos hb rank hr q a
  rw [terminalMassPalmError_eq_observed L M K h p rate hpos hb rank hr boxes hex,
    terminalMassPalmError_eq_observed L M K h p rate hpos hb rank hr boxes hex]
  change (∫ z, G q (shiftState x a) z ∂_) = ∫ z, G 0 a z ∂_
  rw [← hT.map_eq,integral_map hT.measurable.aemeasurable
    (measurable_terminalObservedError (B := B) (b := b) L M K h f ref 0 R a).aestronglyMeasurable]
  apply integral_congr_ae
  apply cond_absolutelyContinuous.ae_le
  have hs (t : State d) := ae_observedSourceFourier_translate (B := B) (b := b)
    L M K h p rate hpos hb rank hr q k ε t
  have ha := ae_positiveObservedAnchorValue_phase_shift (B := B) (b := b)
    L M K h p rate hpos hb rank hr q k ε ref
  filter_upwards [hs a,hs (reverseState a),ha] with z h₁ h₂ ha
  change reportedWalkMean (shiftState x a) f (positiveObservedReport (B := B) L M K h z) =
    c * reportedWalkMean a f (positiveObservedReport (B := B) L M K h (T z)) at h₁
  change reportedWalkMean (shiftState x (reverseState a)) f (positiveObservedReport (B := B) L M K h z) =
    c * reportedWalkMean (reverseState a) f (positiveObservedReport (B := B) L M K h (T z)) at h₂
  have hmean : terminalObservedAnchorMean (B := B) L M K h f ref q R z =
      c * terminalObservedAnchorMean (B := B) L M K h f ref 0 R (T z) := by
    unfold terminalObservedAnchorMean exclusionCubeMean
    have hx (v : Fin d → Fin (2*R+1)) :
        exclusionCubeSite q R v = q + exclusionCubeSite 0 R v := by
      funext i
      change q i - (R:ℤ) + (v i:ℤ) = q i + (0 - (R:ℤ) + (v i:ℤ))
      omega
    have he (v : Fin d → Fin (2*R+1)) :
        positiveObservedAnchorValue (B := B) L M K h f ref (exclusionCubeSite q R v) z =
          c * positiveObservedAnchorValue (B := B) L M K h f ref (exclusionCubeSite 0 R v) (T z) := by
      rw [hx]
      exact ha (exclusionCubeSite 0 R v)
    simp_rw [he]
    rw [← Finset.mul_sum,mul_div_assoc]
  dsimp only [G,terminalObservedError]
  rw [reverseState_shiftState,h₁,h₂,hmean]
  have hc : ‖c‖ = 1 := norm_positiveAnchorShiftPhase B k ε q
  simp only [← mul_sub,norm_mul,hc,one_mul]
  rfl

end
end LorentzMirror.Homogenization
