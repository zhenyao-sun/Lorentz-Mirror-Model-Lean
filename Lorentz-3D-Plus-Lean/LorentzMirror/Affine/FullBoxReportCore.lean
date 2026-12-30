import LorentzMirror.Affine.UnsignedReportAveraging
import LorentzMirror.Moments.FullBoxWitnessTransfer

open scoped Classical BigOperators

namespace LorentzMirror.Affine

open Moments Homogenization Retention CutVolume
open _root_.LorentzMirror.Moments.CutVolume.RouteSection

noncomputable section

variable {d B b top : ℕ} [NeZero B]

/-- Reconstruct the post-cut hierarchy before revealing any of the
unobserved directional matchings inside its selected core. -/
def fullBoxReportBase (V : Moments.CutVolume d) (anchor : Site d)
    (L K M : ℕ) (h : ℝ) (flags : BoxFlags V) (act : BoxBits V) (x : Site d) : Prop :=
  let corner := tileLower anchor B x
  let mark (y : Site d) := if hy : y ∈ V.sites then flags ⟨y,hy⟩ else false
  ∃ inside : cellSites corner B ⊆ V.sites,
    MomentCellGoodOnLines V.sites mark corner
      (Finset.univ.filter (fun line : CellLine d B =>
        ∀ i port, act (V.lineDart inside line i port).1 (line.axis,port) = true)) L K M h

/-- The post-cut local tests and full hierarchy used by the moments
estimate depend only on the recorded flags and activity. -/
theorem fullBoxReportBase_eq (sites : Finset (Site d)) (c : CutSample sites)
    (anchor : Site d) (L K M : ℕ) (h : ℝ)
    (u : FairProfile (sampleVolume sites c).sites (sampleVolume sites c).cuts) :
    fullBoxReportBase (B := B) (sampleVolume sites c) anchor L K M h
      (fun i => (u.1 i).1) (observedActiveBits (sampleVolume sites c) u) =
      sampledCellBase sites anchor B L K M h true (u.1,c) := by
  let V := sampleVolume sites c
  let ω := profileEnvironment V.sites u.1
  have hω : extendSample sites (fun i => (u.1 i).2) = ω := rfl
  funext x
  apply propext
  unfold fullBoxReportBase sampledCellBase momentCellBase
  simp only [if_true,hω]
  apply exists_congr
  intro inside
  have hlines : (Finset.univ.filter (fun line : CellLine d B =>
      ∀ i port, observedActiveBits V u (V.lineDart inside line i port).1 (line.axis,port) = true)) =
      V.actualCompleteLines (tileLower anchor B x) inside ω := by
    ext line
    simp only [actualCompleteLines,Finset.mem_filter,Finset.mem_univ,true_and]
    unfold CompleteLine
    apply forall_congr'
    intro i
    apply forall_congr'
    intro port
    exact ⟨fun h => (V.active_iff_retention ω (V.lineDart inside line i port)).2
      (of_decide_eq_true h).2, fun h => decide_eq_true
        ⟨(V.lineDart inside line i port).1.property,
          (V.active_iff_retention ω (V.lineDart inside line i port)).1 h⟩⟩
  rw [hlines]
  rfl

def fullBoxReportCore (anchor : Site d) (hb : 0 < b) (L K M : ℕ) (h : ℝ)
    (c : CutSample (cellSites anchor (B*b^top))) :
    BoxFlags (sampleVolume (cellSites anchor (B*b^top)) c) →
      BoxBits (sampleVolume (cellSites anchor (B*b^top)) c) → Finset (Site d) :=
  let V := sampleVolume (cellSites anchor (B*b^top)) c
  V.retainedCellRule (B := B)
    (fun f t => frontierCorners anchor B b top (fullBoxReportBase (B := B) V anchor L K M h f t))
    (fun f t => frontierCorners_inside (B := B) (b := b) (top := top) anchor hb (fullBoxReportBase (B := B) V anchor L K M h f t))

theorem fullBoxReportCore_eq (anchor : Site d) (hb : 0 < b) (L K M : ℕ) (h : ℝ)
    (c : CutSample (cellSites anchor (B*b^top)))
    (u : FairProfile (sampleVolume (cellSites anchor (B*b^top)) c).sites
      (sampleVolume (cellSites anchor (B*b^top)) c).cuts) :
    let sites := cellSites anchor (B*b^top)
    let V := sampleVolume sites c
    let base := sampledCellBase sites anchor B L K M h true (u.1,c)
    fullBoxReportCore (B := B) (top := top) anchor hb L K M h c
      (fun i => (u.1 i).1) (observedActiveBits V u) =
      V.retainedCore (profileEnvironment sites u.1) (sampleMark u.1) (frontierCorners anchor B b top base)
        (frontierCorners_inside (B := B) (b := b) (top := top) anchor hb base) := by
  intro sites V base
  let f (base : Site d → Prop) :=
    V.retainedCoreOfTables (fun i => (u.1 i).1) (observedActiveBits V u)
      (frontierCorners anchor B b top base)
      (frontierCorners_inside (B := B) (b := b) (top := top) anchor hb base)
  calc
    _ = f (fullBoxReportBase (B := B) V anchor L K M h
      (fun i => (u.1 i).1) (observedActiveBits V u)) := rfl
    _ = f base := congrArg f (fullBoxReportBase_eq sites c anchor L K M h u)
    _ = _ := V.retainedCoreOfTables_eq u _ _ (sampleMark u.1)
      (fun i => by simp [sampleMark])

/-- Apply the exact annealed affine comparison to the same post-cut
full-box core as the conditional jump and depth bounds. -/
theorem fullBox_annealed_trial_comparison
    (anchor : Site d) (hb : 0 < b) (L K M : ℕ) (h : ℝ)
    (axis : Fin d) (p : ℝ) (hp : 0 < p) (rate : unitInterval) (depth : ℕ) :
    let sites := cellSites anchor (B*b^top)
    let keep := fullBoxReportCore (B := B) (top := top) anchor hb L K M h
    |√(terminalAffineEnergy axis sites p rate) -
      √(PositiveMomentReport.annealedTrial (p := p) (selectCore := keep) axis rate depth)| ≤
      2 * √(PositiveMomentReport.annealedDual (p := p) (selectCore := keep) axis rate depth) := by
  intro sites keep
  apply PositiveMomentReport.annealed_trial_comparison axis rate depth hp
  intro c f t x hx
  let V := sampleVolume sites c
  exact V.retainedCellRule_isMarked
    (fun f t => frontierCorners anchor B b top (fullBoxReportBase (B := B) V anchor L K M h f t))
    (fun f t => frontierCorners_inside (B := B) (b := b) (top := top) anchor hb
      (fullBoxReportBase (B := B) V anchor L K M h f t)) f t x hx

end
end LorentzMirror.Affine
