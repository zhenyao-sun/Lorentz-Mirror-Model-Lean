import LorentzMirror.Escape.RootLate.ActualRootPorts
import LorentzMirror.Escape.RootLate.ActualRootExpansion

namespace LorentzMirror.Escape.RootLate

open LorentzMirror.Retention LorentzMirror.Moments LorentzMirror.Moments.CutVolume
open LorentzMirror.Escape.Coefficient
open scoped Classical

variable {d width : ℕ} [NeZero width] (V : CutVolume d) (origin : Site d)

/-- The deterministic base-cell tests used by the root face mean.
They are stated in terms of the literal flags, complete lines, and
ordered marked contact labels, before orienting any active paths. -/
def rootCellGood (η : MarkedEnvironment d) (M loss : ℕ) (h : ℝ) (x : Site d) : Prop :=
  let c := scaledCellCorner origin width x
  ∃ hc : cellSites c width ⊆ V.sites,
  let complete := V.actualCompleteLines c hc (matchingField η)
  2 ≤ complete.card ∧
  (∀ L : CellLine d width, (lineMarks (c := c) L (fun y => (η y).1)).card ≤ M) ∧
  (∀ a, (Finset.univ \ V.completeFacePorts (matchingField η) hc a).card ≤ loss) ∧
  (∀ S : Finset (CellLine d width), S ⊆ complete → 2*S.card ≤ complete.card →
    h*(S.card : ℝ) ≤ (V.markedCompleteContactBoundary c hc (matchingField η) S
      (V.sites.restrict η)).card)

theorem rootCellGood_congr_report {η ξ : MarkedEnvironment d} (M loss : ℕ) (h : ℝ)
    (hcut : ∀ e, V.cut e = false)
    (hr : rootInactiveReport V.sites η = rootInactiveReport V.sites ξ) :
    rootCellGood (width := width) V origin η M loss h =
      rootCellGood (width := width) V origin ξ M loss h := by
  funext x
  apply propext
  simp only [rootCellGood]
  apply exists_congr
  intro hc
  have hl (L : CellLine d width) :
      lineMarks (c := scaledCellCorner origin width x) L (fun y => (η y).1) =
      lineMarks (c := scaledCellCorner origin width x) L (fun y => (ξ y).1) := by
    ext k
    rw [mem_lineMarks, mem_lineMarks]
    exact congrArg (· = true) (congrFun (congrArg Prod.fst hr)
      ⟨L.site _ k, hc (L.site_mem_cell _ k)⟩) |>.to_iff
  have hface (a : Fin d) : V.completeFacePorts (matchingField η) hc a =
      V.completeFacePorts (matchingField ξ) hc a := by
    rw [V.completeFacePorts_eq_report_filter hc η hcut, V.completeFacePorts_eq_report_filter hc ξ hcut, hr]
  simp only [V.actualCompleteLines_eq_of_rootReport_eq hc hcut hr, hl,
    V.markedCompleteContactBoundary_eq_of_rootReport_eq hc hcut hr, hface]

end LorentzMirror.Escape.RootLate
