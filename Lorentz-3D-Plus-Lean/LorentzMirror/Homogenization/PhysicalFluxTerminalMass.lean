import LorentzMirror.Homogenization.PhysicalFluxNormalizedIdentity

open MeasureTheory Filter
open scoped Classical BigOperators ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]

/-- The original compact terminal imbalance, explicitly measurable
in the full signed physical graph report. -/
noncomputable def rootedTestedTerminalMass (L M K h : ℝ) (rank : State d → ℕ)
    (W : Finset (Site d)) (ε : ℝ) (f : State d → ℂ) (φ : Space d → ℝ)
    (z : RootedSignedSample b d) : ℂ :=
  (ε^(d-2) : ℝ) • ∑ a ∈ W ×ˢ (Finset.univ : Finset (Port d)),
    if sampleCut z.1 (physicalBond a) = true then
      let v : ℂ := φ (ε • rootedDartPosition (.inr a))
      if rootedOutgoingCutSource rank a z then
        -(v * reportedWalkMean a f (rootedGraphReport (B := B) L M K h rank z))
      else v * f a
    else 0

theorem measurable_rootedTestedTerminalMass (L M K h : ℝ) (rank : State d → ℕ)
    (W : Finset (Site d)) (ε : ℝ) (f : State d → ℂ) (φ : Space d → ℝ) :
    Measurable (rootedTestedTerminalMass (B := B) (b := b) L M K h rank W ε f φ) := by
  unfold rootedTestedTerminalMass
  simp only [Complex.real_smul]
  apply measurable_const.mul
  apply Finset.measurable_sum _
  intro a _
  have hS := measurableSet_rootedFluxArrowName (B := B) (b := b) L M K h rank (.inr a)
  have hC : MeasurableSet {z : RootedSignedSample b d | sampleCut z.1 (physicalBond a) = true} :=
    (measurable_sampleCut.comp measurable_fst |> (measurable_pi_apply (physicalBond a)).comp)
      (measurableSet_singleton true)
  exact ((measurable_const.mul ((measurable_reportedWalkMean a f).comp
    (measurable_rootedGraphReport (B := B) L M K h rank))).neg.ite hS measurable_const).ite hC measurable_const

theorem rootedTestedTerminalMass_eq (L M K h : ℝ) (rank : State d → ℕ)
    (W : Finset (Site d)) (ε : ℝ) (f : State d → ℂ) (φ : Space d → ℝ) (ref : Port d)
    (z : RootedSignedSample b d) (P : RootedFluxPairing (B := B) L M K h rank z) :
    rootedTestedTerminalMass (B := B) L M K h rank W ε f φ z =
      (ε^(d-2) : ℝ) • ∑ v ∈ fluxVertexWindow W, v.elim (fun _ => 0)
        (P.terminalImbalance (fun x => (φ (ε • RootedFluxPairing.vertexPosition x) : ℂ)) f ref) := by
  unfold rootedTestedTerminalMass fluxVertexWindow
  rw [Finset.sum_disjSum]
  simp only [Sum.elim_inl,Finset.sum_const_zero,zero_add,Sum.elim_inr]
  apply congrArg (fun w : ℂ => (ε^(d-2) : ℝ) • w)
  apply Finset.sum_congr rfl
  intro a _
  unfold RootedFluxPairing.terminalImbalance
  change _ = if sampleCut z.1 (physicalBond a) = true then
    if rootedOutgoingCutSource rank a z then
      -((φ (ε • RootedFluxPairing.vertexPosition (.inr a)) : ℂ) * P.harmonicValue f ref (.inr a))
    else (φ (ε • RootedFluxPairing.vertexPosition (.inr a)) : ℂ) * f a else 0
  have hpos : RootedFluxPairing.vertexPosition (.inr a) = rootedDartPosition (.inr a) :=
    RootedFluxPairing.vertexPosition_namedCurrentVertex (.inr a)
  rw [hpos]
  by_cases hc : sampleCut z.1 (physicalBond a) = true
  · by_cases hs : rootedOutgoingCutSource rank a z
    · simp only [hc,hs,if_true,RootedFluxPairing.harmonicValue,Sum.elim_inr]
      unfold reportedWalkMean
      rw [reportedWalkChart_eq_rootedInfiniteChart L M K h rank z ref,
        reportedSourceHead_eq_rootedSourceHead L M K h rank z a]
      rfl
    · simp only [hc,if_true,if_neg hs]
  · simp only [if_neg hc]

end LorentzMirror.Homogenization
