import LorentzMirror.Escape.RootLate.RefinedStraightJump
import LorentzMirror.Moments.PhysicalCellMeans

namespace LorentzMirror.Moments.CutVolume.PhysicalCellMeans

open LorentzMirror.Retention
open scoped Classical

variable {d width : ℕ} [NeZero width] {V : CutVolume d}
    (B : BoxOrientation V.sites (∅ : Set (PhysicalBond d))) (hcut : ∀ b, V.cut b = false)
    {mark : Site d → Bool} (flags : ↥V.sites → Bool) (known : ↥V.sites → Port d → Option (Port d))
    (hW : Nonempty (B.ActiveCompletions flags known))
    (A : B.ActiveCompletions flags known) (J : B.InactiveCompletions flags known)
    {real : Finset (Site d)}
    (X : PhysicalCellMeans V (B.extendField (B.complete A.val J.val)) mark width real)

local notation "ω" => B.extendField (B.complete A.val J.val)
local notation "Paid" => V.RefinedPaidJump B hcut flags known hW X.origin width

/-- Both signed jumps of every consecutive marked interval of a
retained complete line are paid by the physical refined route.
The orientation is chosen by the actual fair assignment. -/
theorem refinedPaid_consecutive
    (hmark : ∀ i : ↥V.sites, flags i = mark i.val)
    (hknown : ∀ i v, v ∈ B.portMask i → known i v = none)
    (c : Site d) (hc : c ∈ X.corners) (L : CellLine d width)
    (hL : V.CompleteLine ω (X.corners_inside c hc) L) (N : ℕ) (idx : ℕ → Fin width)
    (h : MarkedInterval ω mark L N idx) :
    Paid (V.lineMarkJump ω mark X.corners X.corners_inside hc L hL (idx 0) true h.first_mark) ∧
    Paid (V.lineMarkJump ω mark X.corners X.corners_inside hc L hL (idx (N+1)) false h.last_mark) := by
  let x := fun j => L.site c (idx j)
  let ins (j : ℕ) : x j ∈ V.sites := X.corners_inside c hc (L.site_mem_cell c (idx j))
  let e := V.lineMarkJump ω mark X.corners X.corners_inside hc L hL (idx 0) true h.first_mark
  let f := V.lineMarkJump ω mark X.corners X.corners_inside hc L hL (idx (N+1)) false h.last_mark
  have hstep (j : ℕ) (hj : j ≤ N) : x (j+1) = x j + Port.displacement (L.axis,true) :=
    (L.succ_site c (idx j) (idx (j+1)) (h.next j hj)).symm
  have hclear (j : ℕ) (hj : j ≤ N) : ¬ V.IsTerminated (⟨x j,ins j⟩,(L.axis,true)) := by
    apply (V.terminated_iff_not_kept_uncut hcut _).not.mpr
    apply not_not_intro
    refine physicalBond_mem_keptBonds.mpr ⟨Set.notMem_empty _,ins j,?_⟩
    change x j + Port.displacement (L.axis,true) ∈ V.sites
    rw [← hstep j hj]
    exact ins _
  have hjoin : V.reverseJump ω X.core e = f :=
    (V.lineMarked_axial_jump_to_next_mark ω mark X.corners X.corners_inside hc L hL true N idx
      h.first_mark h.last_mark h.next hclear h.blank h.straight).2
  obtain ⟨z,hz,hzc⟩ := Finset.mem_image.mp hc
  have hcells : cellSites (scaledCellCorner X.origin width z) width = cellSites c width :=
    congrArg (fun x => cellSites x width) hzc
  have hpaid : Paid e := by
    refine V.refinedPaidJump_of_cell_interval B hcut flags known hW X.origin width A J e x
      (L.axis,true) N z (NeZero.pos width)
      (fun j _ => hcells.symm ▸ L.site_mem_cell c (idx j))
      (fun _ hmem => X.corners_inside c hc (hcells ▸ hmem)) hstep ?_ ?_ hknown ?_ ?_ ?_ ?_
    · intro j hj hk
      rw [hmark]
      have ht : j-1+1 = j := by omega
      simpa only [ht] using h.blank (j-1) (by omega)
    · intro i hi
      exact X.blank _ ((hmark i).symm.trans hi)
    · rw [hmark]
      exact h.first_mark
    · rw [hmark]
      exact h.last_mark
    · rfl
    · change (V.reverseJump ω X.core e).val.val = _
      rw [hjoin]
      rfl
  refine ⟨hpaid,?_⟩
  change Paid f
  rw [← hjoin]
  exact hpaid.reverse

/-- The marked jump on a shared complete port has at most one
refined contact, at the physical crossing between its two cells. -/
theorem refinedPaid_shared
    (hmark : ∀ i : ↥V.sites, flags i = mark i.val)
    (hknown : ∀ i v, v ∈ B.portMask i → known i v = none)
    (c : Site d) (L : CellLine d width) (hc : c ∈ X.corners)
    (hc' : faceNeighbor c L.axis width ∈ X.corners)
    (hL : V.CompleteLine ω (X.corners_inside c hc) L)
    (hR : V.CompleteLine ω (X.corners_inside _ hc') L)
    (l r : Fin width) (hl : mark (L.site c l) = true)
    (hr : mark (L.site (faceNeighbor c L.axis width) r) = true)
    (leftBlank : ∀ k : Fin width, l < k → mark (L.site c k) = false)
    (rightBlank : ∀ k : Fin width, k < r → mark (L.site (faceNeighbor c L.axis width) k) = false) :
    Paid (V.lineMarkJump ω mark X.corners X.corners_inside hc L hL l true hl) ∧
    Paid (V.lineMarkJump ω mark X.corners X.corners_inside hc' L hR r false hr) := by
  classical
  let c' := faceNeighbor c L.axis width
  let e := V.lineMarkJump ω mark X.corners X.corners_inside hc L hL l true hl
  let f := V.lineMarkJump ω mark X.corners X.corners_inside hc' L hR r false hr
  obtain ⟨N,y,h₀,h₁,hstep,hm⟩ := V.sharedFace_axial_points mark X.corners X.corners_inside
    c L hc hc' l r leftBlank rightBlank
  let x (j : ℕ) := (y j).val
  have he : e.val.val = .inl (y 0,(L.axis,true)) :=
    congrArg Sum.inl (Prod.ext (Subtype.ext h₀.symm) rfl)
  have hf : f.val.val = .inl (y (N+1),Port.opposite (L.axis,true)) :=
    congrArg Sum.inl (Prod.ext (Subtype.ext h₁.symm) rfl)
  have hclear (j : ℕ) (hj : j ≤ N) : ¬ V.IsTerminated (y j,(L.axis,true)) := by
    rintro (hout | hflag)
    · apply hout
      change (y j).val + Port.displacement (L.axis,true) ∈ V.sites
      rw [← hstep j hj]
      exact (y (j+1)).property
    · rw [hcut] at hflag
      contradiction
  have hjoin : V.reverseJump ω X.core e = f := V.axial_interval_uncut ω X.core e f y
    (L.axis,true) N he hf hstep hclear (by
      intro j hj
      refine ⟨?_,X.blank _ (hm j hj)⟩
      intro ht
      unfold PhysicalCellMeans.core retainedCore at ht
      simp only [Finset.mem_filter] at ht
      exact Bool.false_ne_true ((hm j hj).symm.trans ht.2.1))
  have hx (j : ℕ) (hj : j ≤ N+1) : x j = L.faceRowSite c (l.val+j) := by
    induction j with
    | zero => exact h₀.trans (L.faceRowSite_left c l).symm
    | succ j ih =>
      change (y (j+1)).val = _
      rw [hstep j (by omega)]
      change x j + Port.displacement (L.axis,true) = _
      rw [ih (by omega),← L.faceRowSite_succ c]
      rfl
  have hspan : l.val+(N+1) = width+r.val := by
    have h := (hx (N+1) le_rfl).symm.trans (h₁.trans (L.faceRowSite_right c r).symm)
    have ha := congrFun h L.axis
    simp only [CellLine.faceRowSite,ite_true] at ha
    exact_mod_cast add_left_cancel ha
  obtain ⟨z,_,hz⟩ := Finset.mem_image.mp hc
  obtain ⟨z',_,hz'⟩ := Finset.mem_image.mp hc'
  have hleft (j : ℕ) (hj : j ≤ N+1) (ht : l.val+j < width) :
      BoxOrientation.faceCellIndex X.origin width (x j) = z := by
    apply BoxOrientation.faceCellIndex_of_mem_cell _ _ _ (NeZero.pos width)
    rw [hz,hx j hj,L.faceRowSite_left c ⟨l.val+j,ht⟩]
    exact L.site_mem_cell c _
  have hright (j : ℕ) (hj : j ≤ N+1) (ht : width ≤ l.val+j) :
      BoxOrientation.faceCellIndex X.origin width (x j) = z' := by
    let i : Fin width := ⟨l.val+j-width,by have := r.isLt; omega⟩
    have hi : width+i.val = l.val+j := by dsimp [i]; omega
    apply BoxOrientation.faceCellIndex_of_mem_cell _ _ _ (NeZero.pos width)
    rw [hz',hx j hj,← hi,L.faceRowSite_right c i]
    exact L.site_mem_cell c' i
  have hat (j : ℕ) (hj : j ≤ N)
      (hn : BoxOrientation.faceCellIndex X.origin width (x j) ≠
        BoxOrientation.faceCellIndex X.origin width (x (j+1))) : l.val+j+1 = width := by
    by_contra h
    by_cases hb : l.val+j+1 < width
    · exact hn ((hleft j (by omega) (by omega)).trans (hleft (j+1) (by omega) (by omega)).symm)
    · exact hn ((hright j (by omega) (by omega)).trans (hright (j+1) (by omega) (by omega)).symm)
  have hp : Paid e := by
    refine V.refinedPaidJump_of_marked_run B hcut flags known hW X.origin width A J e x
      (L.axis,true) N (fun j _ => (y j).property) ?_ hstep ?_ ?_ hknown ?_ ?_ he ?_
    · intro j k hj hk hj' hk'
      have hj₀ := hat j hj hj'
      have hk₀ := hat k hk hk'
      omega
    · intro j hj hk
      rw [hmark]
      simpa only [show j-1+1 = j by omega] using hm (j-1) (by omega)
    · intro i hi
      exact X.blank _ ((hmark i).symm.trans hi)
    · rw [hmark,h₀]
      exact hl
    · rw [hmark,h₁]
      exact hr
    · change (V.reverseJump ω X.core e).val.val = _
      rw [hjoin]
      exact hf
  refine ⟨hp,?_⟩
  change Paid f
  rw [← hjoin]
  exact hp.reverse

end LorentzMirror.Moments.CutVolume.PhysicalCellMeans
