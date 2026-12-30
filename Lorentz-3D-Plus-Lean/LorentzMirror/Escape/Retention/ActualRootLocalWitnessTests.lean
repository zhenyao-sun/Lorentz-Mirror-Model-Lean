import LorentzMirror.Escape.Retention.PhysicalFirstLocalWitness
import LorentzMirror.Escape.Retention.PhysicalSliceFaceLoss
import LorentzMirror.Escape.Retention.ActualWitnessEligibleSelection
import LorentzMirror.Escape.RootLate.OriginalRetainedReports
import LorentzMirror.Escape.RootLate.LeastOddRetainedConstants

namespace LorentzMirror.Retention.ClippedProbeScale

open MeasureTheory ProbabilityTheory
open LorentzMirror.Moments LorentzMirror.Moments.CutVolume LorentzMirror.Escape.RootLate
open LorentzMirror.Escape.Coefficient
open scoped Classical ENNReal

variable {n : ℕ}

local instance (p : ℝ) : NeZero (box p) := ⟨by obtain ⟨j,hj⟩ := odd_box p; omega⟩

/-- The row mark cap failure only uses the original flags.
Its event is contained in the actual first local failure. -/
noncomputable def rootLineCapFails (p : ℝ) (origin cell : Site (n+3))
    (η : Escape.Coefficient.MarkedEnvironment (n+3)) : Prop :=
  ∃ L : CellLine (n+3) (box p), 2*p*(box p:ℝ) <
    ((lineMarks (c := scaledCellCorner origin (box p) cell) L (fun x => (η x).1)).card:ℝ)

theorem rootLineCapFails_mem_physicalFirstLocalFailure (p : ℝ)
    (V : CutVolume (n+3)) (origin cell : Site (n+3)) (η : Escape.Coefficient.MarkedEnvironment (n+3))
    (h : rootLineCapFails p origin cell η) : η ∈ physicalFirstLocalFailure V.sites origin cell p := by
  exact Or.inl h

/-- A bad physical root-test cell is explained by the actual first
test, a specific physical plane, or the actual marked-cut exception.
No independent estimate for the number of complete lines is needed. -/
theorem rootCellBad_local_cover (p c₀ : ℝ) (V : CutVolume (n+3))
    (origin cell : Site (n+3)) (η : Escape.Coefficient.MarkedEnvironment (n+3))
    (hc : cellSites (scaledCellCorner origin (box p) cell) (box p) ⊆ V.sites)
    (hp : 0 ≤ p) (hloss : leastOddFaceLoss n p < (box p)^(n+2))
    (hbad : ¬rootCellGood (width := box p) V origin η
      (leastOddLineMarkCap p) (leastOddFaceLoss n p) (c₀*(p*(box p:ℝ))) cell) :
    rootLineCapFails p origin cell η ∨
    (∃ row j, rootSliceFails p V (Escape.Coefficient.matchingField η) _ hc row j) ∨
    markedExpansionException p c₀ V _ hc (Escape.Coefficient.matchingField η) (V.sites.restrict η) := by
  classical
  by_contra hnone
  let B := box p
  let corner := scaledCellCorner origin B cell
  let ω := Escape.Coefficient.matchingField η
  let complete := V.actualCompleteLines corner hc ω
  have hfirst : ¬rootLineCapFails p origin cell η :=
    fun h => hnone (Or.inl h)
  have hslices (row : CellLine (n+3) B) (j : Fin (n+3)) (hj : j ≠ row.axis) :
      (Finset.univ.filter (fun k : Fin B =>
        CellLine.atOffset j (Function.update row.base row.axis k) ∉ complete)).card ≤ expansionSliceQuota p := by
    by_contra! h
    exact hnone (Or.inr (Or.inl ⟨row,j,hj,h⟩))
  have hcap (L : CellLine (n+3) B) :
      (lineMarks (c := corner) L (fun x => (η x).1)).card ≤ leastOddLineMarkCap p := by
    have hq : 0 ≤ 2*p*(B:ℝ) := by positivity
    change (lineMarks (c := corner) L (fun x => (η x).1)).card ≤ ⌊2*p*(B:ℝ)⌋₊
    rw [Nat.le_floor_iff hq]
    exact le_of_not_gt fun h => hfirst ⟨L,h⟩
  apply hbad
  refine rootCellGood_of_faceTests V origin (by omega) η _ _ _ cell hc
    (by simpa [B] using hloss) ?_ ?_ ?_
  · exact hcap
  · intro a
    let t := transverseAxis (show 2 ≤ n+3 by omega) a
    have hta : t ≠ a := transverseAxis_ne (show 2 ≤ n+3 by omega) a
    have he := completeFacePorts_loss_le_of_slice_quota V ω corner hc a t hta.symm
      (expansionSliceQuota p) hslices
    refine he.trans ?_
    change B^(n+3-2)*expansionSliceQuota p ≤ 2*expansionSliceQuota p*B^(n+1)
    rw [show n+3-2 = n+1 by omega]
    exact (le_mul_of_one_le_left (Nat.zero_le _) (by decide : (1:ℕ) ≤ 2)).trans_eq (by ring)
  · intro S hS hhalf
    by_contra! h
    apply hnone
    refine Or.inr (Or.inr ⟨hslices,?_,complete,S,Finset.Subset.refl _,hS,hhalf,?_⟩)
    · intro L _
      change (lineMarks (c := corner) L (fun x => (η x).1)).card ≤ leastOddLineMarkCap p
      exact hcap L
    · have he : contactsCut (V.physicalMarkedContacts corner hc (V.sites.restrict η))
          CellLine.fullContactTail CellLine.fullContactHead complete S =
          V.markedCompleteContactBoundary corner hc ω S (V.sites.restrict η) := by
        ext e
        simp only [contactsCut,physicalMarkedContacts,markedCompleteContactBoundary,
          CellLine.completeContactBoundary,contactBoundary,Finset.mem_filter,Finset.mem_univ,true_and]
        tauto
      rw [he]
      simpa only [mul_assoc] using h

theorem sourceWitnessCellGood_implies_rootCellGood (p c : ℝ) (V : CutVolume (n+3))
    (origin : Site (n+3)) (η : MarkedEnvironment (n+3)) (y : Site (n+3))
    (hp : 0 ≤ p) (hloss : leastOddFaceLoss n p < (box p)^(n+2)) :
    sourceWitnessCellGood p c V origin η y →
    rootCellGood (width := box p) V origin η (leastOddLineMarkCap p)
      (leastOddFaceLoss n p) (c*(p*(box p:ℝ))) y := by
  rintro ⟨hc,hfirst,hslice,hmark⟩
  by_contra hb
  obtain hline | ⟨L,a,ha,hquota⟩ | hcut := rootCellBad_local_cover p c V origin y η hc hp hloss hb
  · exact hfirst (rootLineCapFails_mem_physicalFirstLocalFailure p V origin y η hline)
  · exact hslice ⟨(L,a),ha.symm⟩ ⟨ha,hquota⟩
  · exact hmark hcut

end LorentzMirror.Retention.ClippedProbeScale
