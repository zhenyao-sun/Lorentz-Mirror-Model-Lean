import LorentzMirror.Homogenization.RareRoot.AxialLineRoutes

open scoped Classical

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments LorentzMirror.Moments.CutVolume

variable {d B : ℕ} [NeZero B]

/-- The last and first marks on adjacent complete lines determine a
physical jump whenever the internal bonds of the two-cell interval
remain uncut. -/
theorem sharedFace_marks_axialCoreStep
    (V : CutVolume d) (ω : Environment d) (mark : Site d → Bool)
    (corners : Finset (Site d)) (hcell : ∀ c ∈ corners, cellSites c B ⊆ V.sites)
    (c : Site d) (L : CellLine d B)
    (hc : c ∈ corners) (hc' : faceNeighbor c L.axis B ∈ corners)
    (hL : V.CompleteLine ω (hcell c hc) L)
    (hR : V.CompleteLine ω (hcell _ hc') L)
    (l r : Fin B) (hl : mark (L.site c l) = true)
    (hr : mark (L.site (faceNeighbor c L.axis B) r) = true)
    (leftBlank : ∀ k : Fin B, l < k → mark (L.site c k) = false)
    (rightBlank : ∀ k : Fin B, k < r → mark (L.site (faceNeighbor c L.axis B) k) = false)
    (blank : ∀ x, mark x = false → ω x = Matching.straight d)
    (uncut : ∀ a : PhysicalBond d, V.cut a = false) :
    axialCoreStep V ω (V.retainedCore ω mark corners hcell) mark (L.site c l)
      (L.site (faceNeighbor c L.axis B) r) := by
  classical
  let C := V.retainedCore ω mark corners hcell
  let e := V.lineMarkJump ω mark corners hcell hc L hL l true hl
  let f := V.lineMarkJump ω mark corners hcell hc' L hR r false hr
  obtain ⟨N, x, h₀, h₁, hstep, hb⟩ :=
    V.sharedFace_axial_points mark corners hcell c L hc hc' l r leftBlank rightBlank
  have hrev : V.reverseJump ω C e = f := by
    apply V.axial_interval_uncut ω C e f x (L.axis, true) N
    · exact congrArg Sum.inl (Prod.ext (Subtype.ext h₀.symm) rfl)
    · exact congrArg Sum.inl (Prod.ext (Subtype.ext h₁.symm) rfl)
    · exact hstep
    · intro j hj
      rintro (hout | hcut)
      · apply hout
        change (x j).val + Port.displacement (L.axis,true) ∈ V.sites
        rw [← hstep j hj]
        exact (x (j+1)).property
      · simp [uncut] at hcut
    · intro j hj
      refine ⟨?_, blank _ (hb j hj)⟩
      intro hm
      unfold C CutVolume.retainedCore at hm
      simp only [Finset.mem_filter] at hm
      have hmark := hm.2.1
      rw [hb j hj] at hmark
      contradiction
  have hh := axialCoreStep_of_trace (mark := mark) e f x L.axis N
    (congrArg Sum.inl (Prod.ext (Subtype.ext h₀.symm) rfl))
    (congrArg Sum.inl (Prod.ext (Subtype.ext h₁.symm) rfl))
    hstep (h₀.symm ▸ hl) (h₁.symm ▸ hr) hb hrev
  rwa [h₀,h₁] at hh

/-- Physical shared-face and complete-line jumps connect any two
specified marked points on complete lines of neighboring good cells. -/
theorem neighboringRetainedCells_axialCoreReachable
    (V : CutVolume d) (ω : Environment d) (mark : Site d → Bool)
    (corners : Finset (Site d)) (hcell : ∀ c ∈ corners, cellSites c B ⊆ V.sites)
    (L M K slope : ℝ) (hcap : 2*K < B) (hsize : K+1 < B) (hslope : 0 < slope)
    (c : Site d) (i j : Fin d) (hij : i ≠ j) (hc : c ∈ corners)
    (hc' : faceNeighbor c i B ∈ corners)
    (hstraight : ∀ x, mark x = false → ω x = Matching.straight d)
    (hcut : ∀ a : PhysicalBond d, V.cut a = false)
    (hg : MarkedCellGood B L M K slope mark V.sites c (Active ω (keptBonds V.sites V.cuts)))
    (hg' : MarkedCellGood B L M K slope mark V.sites (faceNeighbor c i B)
      (Active ω (keptBonds V.sites V.cuts)))
    (ℓ₁ : completeMarkedLines B c (Active ω (keptBonds V.sites V.cuts)))
    (ℓ₂ : completeMarkedLines B (faceNeighbor c i B) (Active ω (keptBonds V.sites V.cuts)))
    (a b : Fin B) (ha : mark (ℓ₁.val.site c a) = true)
    (hb : mark (ℓ₂.val.site (faceNeighbor c i B) b) = true) :
    Relation.ReflTransGen (axialCoreStep V ω (V.retainedCore ω mark corners hcell) mark)
      (ℓ₁.val.site c a) (ℓ₂.val.site (faceNeighbor c i B) b) := by
  let activity := Active ω (keptBonds V.sites V.cuts)
  let C := V.retainedCore ω mark corners hcell
  let c' := faceNeighbor c i B
  obtain ⟨ℓ,haxis,hleft,hright⟩ :=
    markedCells_common_complete_line L M K slope hcap mark V.sites c activity i j hij hg hg'
  have leftN := markedCellGood_two_complete i j hij L M K slope hsize mark V.sites c activity hg
  have rightN := markedCellGood_two_complete i j hij L M K slope hsize mark V.sites c' activity hg'
  obtain ⟨l₀,hl₀⟩ := completeMarkedLine_has_mark L M K slope hslope mark V.sites c
    activity hg leftN ⟨ℓ,hleft⟩
  obtain ⟨r₀,hr₀⟩ := completeMarkedLine_has_mark L M K slope hslope mark V.sites c'
    activity hg' rightN ⟨ℓ,hright⟩
  let left := Finset.univ.filter fun k : Fin B => mark (ℓ.site c k) = true
  let right := Finset.univ.filter fun k : Fin B => mark (ℓ.site c' k) = true
  have leftNE : left.Nonempty := ⟨l₀,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl₀⟩⟩
  have rightNE : right.Nonempty := ⟨r₀,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr₀⟩⟩
  let l := left.max' leftNE
  let r := right.min' rightNE
  have hl := (Finset.mem_filter.mp (left.max'_mem leftNE)).2
  have hr := (Finset.mem_filter.mp (right.min'_mem rightNE)).2
  have leftBlank (k : Fin B) (hk : l < k) : mark (ℓ.site c k) = false := by
    by_contra! hm
    exact (not_le_of_gt hk) (left.le_max' k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa using hm⟩))
  have rightBlank (k : Fin B) (hk : k < r) : mark (ℓ.site c' k) = false := by
    by_contra! hm
    exact (not_le_of_gt hk) (right.min'_le k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa using hm⟩))
  have hcomplete {x : Site d} (hx : x ∈ corners) {m : CellLine d B}
      (hm : m ∈ completeMarkedLines B x activity) : V.CompleteLine ω (hcell x hx) m := by
    intro k side
    exact (V.active_iff_retention ω (V.lineDart (hcell x hx) m k side)).mpr
      ((Finset.mem_filter.mp hm).2 k side)
  have hkept {x : Site d} (hx : x ∈ corners) (m : CellLine d B) (k t : Fin B)
      (h : (t : ℕ) = k + 1) : ¬ V.IsTerminated (V.lineDart (hcell x hx) m k true) := by
    rintro (hout | hc)
    · apply hout
      change m.site x k + Port.displacement (m.axis,true) ∈ V.sites
      rw [m.succ_site x k t h]
      exact hcell x hx (m.site_mem_cell x t)
    · simp [hcut] at hc
  have hcross : axialCoreStep V ω C mark (ℓ.site c l) (ℓ.site c' r) := by
    have he : faceNeighbor c ℓ.axis B = c' := by rw [haxis]
    exact sharedFace_marks_axialCoreStep V ω mark corners hcell c ℓ hc (he.symm ▸ hc')
      (hcomplete hc hleft) (hcomplete (he.symm ▸ hc') (he.symm ▸ hright)) l r hl
      (he.symm ▸ hr) leftBlank (he.symm ▸ rightBlank) hstraight hcut |> fun h => he ▸ h
  have h₁ := retainedCell_marked_axialCoreReachable V ω mark corners hcell hc
    L M K slope hslope hg hstraight (hkept hc) ℓ₁ ⟨ℓ,hleft⟩ a l ha hl
  have h₂ := retainedCell_marked_axialCoreReachable V ω mark corners hcell hc'
    L M K slope hslope hg' hstraight (hkept hc') ⟨ℓ,hright⟩ ℓ₂ r b hr hb
  exact h₁.trans ((Relation.ReflTransGen.single hcross).trans h₂)

/-- Actual complete-line jump comparisons concatenate along any
specified retained grid path in a finite uncut volume. The chosen
points inside each intermediate cell are retained marks. -/
theorem retainedGridWalk_axialCoreReachable {n : ℕ}
    (V : CutVolume (n+3)) (ω : Environment (n+3)) (mark : Site (n+3) → Bool)
    (corners : Finset (Site (n+3))) (hcell : ∀ c ∈ corners, cellSites c B ⊆ V.sites)
    (L M K slope : ℝ) (hcap : 2*K < B) (hsize : K+1 < B) (hslope : 0 < slope)
    (hstraight : ∀ x, mark x = false → ω x = Matching.straight (n+3))
    (hcut : ∀ a : PhysicalBond (n+3), V.cut a = false)
    (cells : Finset (Site (n+3))) (offset : Site (n+3))
    (hc : ∀ z ∈ cells, gridCellCorner B (z-offset) ∈ corners)
    (hg : ∀ z ∈ cells, MarkedCellGood B L M K slope mark V.sites (gridCellCorner B (z-offset))
      (Active ω (keptBonds V.sites V.cuts)))
    {s t : cells} (walk : (finiteTileGrid cells).Walk s t)
    (x y : Site (n+3)) (hx : mark x = true) (hy : mark y = true)
    (hxl : completeLineAtSite (B := B) (gridCellCorner B (s.val-offset)) x
      (Active ω (keptBonds V.sites V.cuts)))
    (hyl : completeLineAtSite (B := B) (gridCellCorner B (t.val-offset)) y
      (Active ω (keptBonds V.sites V.cuts))) :
    Relation.ReflTransGen (axialCoreStep V ω (V.retainedCore ω mark corners hcell) mark) x y := by
  let C := V.retainedCore ω mark corners hcell
  let A := Active ω (keptBonds V.sites V.cuts)
  let corner (z : cells) := gridCellCorner B (z.val-offset)
  have hface (z z' : Site (n+3)) (i : Fin (n+3))
      (hz : z' = z + Port.displacement (i,true)) :
      gridCellCorner B (z'-offset) = faceNeighbor (gridCellCorner B (z-offset)) i B := by
    rw [hz,add_sub_right_comm]
    funext k
    by_cases h : k = i <;> simp [gridCellCorner,faceNeighbor,Port.displacement,h,mul_add]
  have hline {z : cells} {a : Site (n+3)} (ha : completeLineAtSite (B := B) (corner z) a A) :
      ∃ (line : completeMarkedLines B (corner z) A) (k : Fin B), line.val.site (corner z) k = a := by
    obtain ⟨line,k,hk,h⟩ := ha
    exact ⟨⟨line,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩,k,hk⟩
  have hfwd (u v : cells) (i : Fin (n+3)) (h : corner v = faceNeighbor (corner u) i B)
      {a b : Site (n+3)} (ha : mark a = true) (hb : mark b = true)
      (hal : completeLineAtSite (B := B) (corner u) a A)
      (hbl : completeLineAtSite (B := B) (corner v) b A) :
      Relation.ReflTransGen (axialCoreStep V ω C mark) a b := by
    obtain ⟨line₁,k,rfl⟩ := hline hal
    have h₂ := hline hbl
    rw [h] at h₂
    obtain ⟨line₂,j,rfl⟩ := h₂
    let j' : Fin (n+3) := if i = 0 then 1 else 0
    have hij : i ≠ j' := by
      intro he
      by_cases hi : i = 0
      · simp [j',hi] at he
      · exact hi (by simpa [j',hi] using he)
    have hv : corner v ∈ corners := hc _ v.property
    have hgv := hg _ v.property
    change corner v ∈ corners at hv
    change MarkedCellGood B L M K slope mark V.sites (corner v) A at hgv
    rw [h] at hv hgv
    exact neighboringRetainedCells_axialCoreReachable V ω mark corners hcell
      L M K slope hcap hsize hslope (corner u) i j' hij (hc _ u.property)
      hv hstraight hcut (hg _ u.property) hgv line₁ line₂ k j ha hb
  have within (u : cells) (a b : Site (n+3)) (ha : mark a = true) (hb : mark b = true)
      (hal : completeLineAtSite (B := B) (corner u) a A)
      (hbl : completeLineAtSite (B := B) (corner u) b A) :
      Relation.ReflTransGen (axialCoreStep V ω C mark) a b := by
    obtain ⟨line₁,k,rfl⟩ := hline hal
    obtain ⟨line₂,j,rfl⟩ := hline hbl
    have hkeep (line : CellLine (n+3) B) (l r : Fin B) (h : (r : ℕ) = l+1) :
        ¬ V.IsTerminated (V.lineDart (hcell _ (hc _ u.property)) line l true) := by
      rintro (hout | hflag)
      · apply hout
        change line.site (corner u) l + Port.displacement (line.axis,true) ∈ V.sites
        rw [line.succ_site (corner u) l r h]
        exact hcell _ (hc _ u.property) (line.site_mem_cell (corner u) r)
      · simp [hcut] at hflag
    exact retainedCell_marked_axialCoreReachable V ω mark corners hcell (hc _ u.property)
      L M K slope hslope (hg _ u.property) hstraight hkeep line₁ line₂ k j ha hb
  have lift {u v : cells} (p : (finiteTileGrid cells).Walk u v) :
      ∀ a b, mark a = true → mark b = true →
      completeLineAtSite (B := B) (corner u) a A → completeLineAtSite (B := B) (corner v) b A →
      Relation.ReflTransGen (axialCoreStep V ω C mark) a b := by
    induction p with
    | nil => exact within _
    | @cons u v w huv p ih =>
      intro a b ha hb hal hbl
      have hne : (0 : Fin (n+3)) ≠ 1 := by simp
      obtain ⟨m,_,hm,hml⟩ := markedCellGood_has_core_mark 0 1 hne L M K slope hsize hslope
        mark V.sites (corner v) A (hg _ v.property)
      obtain ⟨⟨i,side⟩,h⟩ := (tileGrid_adj_iff_port u.val v.val).mp huv
      cases side
      · have h' : u.val = v.val + Port.displacement (i,true) := by
          rw [h,add_assoc]
          rw [show Port.displacement (i,false) + Port.displacement (i,true) = 0 by
            rw [← show Port.opposite (i,true) = (i,false) from rfl,Port.displacement_opposite]
            exact neg_add_cancel _]
          exact (add_zero _).symm
        exact (axialCoreStep_reachable_symm (hfwd v u i (hface _ _ _ h') hm ha hml hal)).trans (ih m b hm hb hml hbl)
      · exact (hfwd u v i (hface _ _ _ h) ha hm hal hml).trans (ih m b hm hb hml hbl)
  exact lift walk x y hx hy hxl hyl

end LorentzMirror.Homogenization
