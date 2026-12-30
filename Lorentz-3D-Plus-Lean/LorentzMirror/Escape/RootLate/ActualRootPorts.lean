import LorentzMirror.Escape.RootLate.ContactCutVolumeActivity
import LorentzMirror.Escape.RootLate.InactiveReportRelease
import LorentzMirror.Escape.Retention.IncompletePhysicalLine
import LorentzMirror.Moments.PhysicalFaceDensity
import LorentzMirror.Moments.RetainedCellExpansionLaw

namespace LorentzMirror.Moments.CutVolume

open LorentzMirror.Escape.RootLate LorentzMirror.Escape.Coefficient LorentzMirror.Retention
open scoped Classical BigOperators

variable {d width : ℕ} [NeZero width] (V : CutVolume d)
    {c : Site d} (hc : cellSites c width ⊆ V.sites)

private theorem lineBond_forward (L : CellLine d width) (k : Fin width) :
    lineBond (L.site c 0) (L.axis, true) k.val = (L.site c k, L.axis, true) := by
  refine Prod.ext (funext fun j => ?_) rfl
  by_cases hj : j = L.axis
  · subst j
    simp [lineBond, CellLine.site, Port.displacement]
  · simp [lineBond, CellLine.site, Port.displacement, hj]

/-- The positive probes on a row and on its one-step left translate
test all its complete-line darts, including both boundary bonds. -/
theorem completeLine_iff_two_positive_rows (L : CellLine d width)
    (ω : Environment d) (hcut : ∀ b, V.cut b = false) :
    let start := L.site c 0
    let left := start - Port.displacement (L.axis, true)
    V.CompleteLine ω hc L ↔
      (∀ k : Fin width, Retention.Active ω (keptBonds V.sites ∅) (lineBond start (L.axis, true) k.val)) ∧
      (∀ k : Fin width, Retention.Active ω (keptBonds V.sites ∅) (lineBond left (L.axis, true) k.val)) := by
  intro start left
  rw [V.completeLine_iff_report_forward_and_lower hc L ω hcut]
  simp only [start, lineBond_forward]
  have hlo : reverseState (lineBond left (L.axis, true) 0) = (L.site c 0, L.axis, false) := by
    refine Prod.ext ?_ rfl
    simp [lineBond, reverseState, left, start]
  constructor
  · rintro ⟨hpos, hl⟩
    refine ⟨hpos, fun k => ?_⟩
    by_cases hk : k.val = 0
    · rw [hk]
      apply (active_reverseState _ _ _).mp
      rwa [hlo]
    · let j : Fin width := ⟨k.val-1, by have := k.isLt; omega⟩
      have hj : (k.val : ℤ) = j.val + 1 := by dsimp [j]; omega
      have he : lineBond left (L.axis, true) k.val = lineBond start (L.axis, true) j.val := by
        refine Prod.ext ?_ rfl
        change (start - Port.displacement (L.axis, true)) +
          (k.val : ℤ) • Port.displacement (L.axis, true) =
            start + (j.val : ℤ) • Port.displacement (L.axis, true)
        rw [hj, add_smul, one_smul]
        abel
      rw [he]
      exact (lineBond_forward (c := c) L j).symm ▸ hpos j
  · rintro ⟨hpos, hl⟩
    refine ⟨hpos, ?_⟩
    rw [← hlo]
    exact (active_reverseState _ _ _).mpr (hl 0)

omit [NeZero width] in
/-- The ports used in the physical face means are exactly the finite
transverse labels passing the original activity report at every dart. -/
theorem completeFacePorts_eq_report_filter (η : MarkedEnvironment d)
    (hcut : ∀ b, V.cut b = false) (axis : Fin d) :
    V.completeFacePorts (matchingField η) hc axis =
      Finset.univ.filter (fun L : FacePort axis width =>
        ∀ (k : Fin width) (side : Bool),
          (rootInactiveReport V.sites η).2
            (⟨L.val.site c k, hc (L.val.site_mem_cell c k)⟩, L.val.axis, side) = none) := by
  ext L
  rw [V.mem_completeFacePorts, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, CompleteLine,
    V.cutVolume_active_iff_report_active (matchingField η) hcut, lineDart, PortAt.state]
  refine forall_congr' fun k => forall_congr' fun side => ?_
  simp [rootInactiveReport]

/-- Every base-cell expansion test is performed on the same complete
lines throughout one original report atom. -/
theorem actualCompleteLines_eq_of_rootReport_eq {η ξ : MarkedEnvironment d}
    (hcut : ∀ b, V.cut b = false)
    (hr : rootInactiveReport V.sites η = rootInactiveReport V.sites ξ) :
    V.actualCompleteLines c hc (matchingField η) = V.actualCompleteLines c hc (matchingField ξ) := by
  have hs := sameInactiveReport_of_rootReport_eq hr
  ext L
  simp only [actualCompleteLines, Finset.mem_filter, Finset.mem_univ, true_and,
    CompleteLine, V.cutVolume_active_iff_report_active _ hcut]
  exact forall_congr' fun k => forall_congr' fun side => hs.1 _ (V.lineDart hc L k side).1.property

/-- Original report equality fixes the physical marked boundary, with
its ordered axis-pair labels, for every specified set of lines. -/
theorem markedCompleteContactBoundary_eq_of_rootReport_eq {η ξ : MarkedEnvironment d}
    (hcut : ∀ b, V.cut b = false)
    (hr : rootInactiveReport V.sites η = rootInactiveReport V.sites ξ)
    (S : Finset (CellLine d width)) :
    V.markedCompleteContactBoundary c hc (matchingField η) S (V.sites.restrict η) =
      V.markedCompleteContactBoundary c hc (matchingField ξ) S (V.sites.restrict ξ) := by
  have hflags (i : ↥V.sites) : (η i.val).1 = (ξ i.val).1 :=
    congrFun (congrArg Prod.fst hr) i
  unfold markedCompleteContactBoundary
  rw [V.actualCompleteLines_eq_of_rootReport_eq hc hcut hr]
  ext e
  constructor
  · intro he
    obtain ⟨hc', hm⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨hc', (hflags (V.cellOffsetSite c hc e.2)) ▸ hm⟩
  · intro he
    obtain ⟨hc', hm⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨hc', (hflags (V.cellOffsetSite c hc e.2)).symm ▸ hm⟩

/-- A two-plane fixes every transverse coordinate except for the two
spanning axes. This partitions the physical ports into actual rows in
the parallel coordinate two-planes of the cell. -/
def facePlaneIndex {axis : Fin d} (transverse : Fin d) (L : FacePort axis width) :
    {j : Fin d // j ≠ axis ∧ j ≠ transverse} → Fin width :=
  fun j => L.val.base j.val

omit [NeZero width] in
private theorem card_facePlaneIndex {a t : Fin d} (hat : a ≠ t) :
    Fintype.card ({j : Fin d // j ≠ a ∧ j ≠ t} → Fin width) = width^(d-2) := by
  let P : Finset (Fin d) := {a,t}
  have hP : P.card = 2 := Finset.card_pair hat
  have he : {j : Fin d // j ≠ a ∧ j ≠ t} ≃ ↥(Pᶜ) :=
    Equiv.subtypeEquivRight (fun j => by simp [P])
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_congr he, Fintype.card_coe,
    Finset.card_compl, hP, Fintype.card_fin]

omit [NeZero width] in
/-- A loss of at most `loss` rows in any one of the transverse
two-planes costs at most `width^(d-2) * loss` ports on the whole face. -/
theorem completeFacePorts_loss_le_of_plane_loss (ω : Environment d)
    (axis transverse : Fin d) (hat : axis ≠ transverse) (loss : ℕ)
    (hplane : ∀ q, ((Finset.univ \ V.completeFacePorts ω hc axis).filter
      (fun L => facePlaneIndex transverse L = q)).card ≤ loss) :
    (Finset.univ \ V.completeFacePorts ω hc axis).card ≤ width^(d-2)*loss := by
  rw [Finset.card_eq_sum_card_fiberwise (f := facePlaneIndex transverse)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  calc
    _ ≤ ∑ _q : {j : Fin d // j ≠ axis ∧ j ≠ transverse} → Fin width, loss :=
      Finset.sum_le_sum fun q _ => hplane q
    _ = _ := by
      simp [card_facePlaneIndex (width := width) hat]

/-- Sum the physical row-test failures over both positive row windows.
The shifted window explicitly pays for the lower face bond. -/
theorem completeFacePorts_loss_le_of_report_rows (ω : Environment d)
    (hcut : ∀ b, V.cut b = false) (axis transverse : Fin d) (hat : axis ≠ transverse)
    (nearLoss leftLoss : ℕ)
    (hrows : ∀ q (side : Bool),
      ((Finset.univ : Finset (FacePort axis width)).filter (fun L =>
        facePlaneIndex transverse L = q ∧ ∃ k : Fin width,
          ¬ Retention.Active ω (keptBonds V.sites ∅)
            (lineBond (if side then L.val.site c 0 else
              L.val.site c 0 - Port.displacement (axis, true)) (axis, true) k.val))).card ≤
        if side then nearLoss else leftLoss) :
    (Finset.univ \ V.completeFacePorts ω hc axis).card ≤ width^(d-2)*(nearLoss+leftLoss) := by
  classical
  apply V.completeFacePorts_loss_le_of_plane_loss hc ω axis transverse hat
  intro q
  let lost (side : Bool) := (Finset.univ : Finset (FacePort axis width)).filter (fun L =>
    facePlaneIndex transverse L = q ∧ ∃ k : Fin width,
      ¬ Retention.Active ω (keptBonds V.sites ∅)
        (lineBond (if side then L.val.site c 0 else
          L.val.site c 0 - Port.displacement (axis, true)) (axis, true) k.val))
  have hsub : ((Finset.univ \ V.completeFacePorts ω hc axis).filter
      (fun L => facePlaneIndex transverse L = q)) ⊆ lost true ∪ lost false := by
    intro L hL
    have hnot := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hL).1).2
    have he := (V.completeLine_iff_two_positive_rows hc L.val ω hcut)
    simp only [L.property] at he
    rw [V.mem_completeFacePorts, he, not_and_or] at hnot
    simp only [not_forall] at hnot
    exact hnot.elim
      (fun h => Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hL).2, h⟩))
      (fun h => Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hL).2, h⟩))
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (hrows q true) (hrows q false)))

end LorentzMirror.Moments.CutVolume
