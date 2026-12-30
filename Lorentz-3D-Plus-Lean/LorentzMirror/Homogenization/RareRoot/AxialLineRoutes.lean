import LorentzMirror.Homogenization.RareRoot.AxialRouteTrace

open scoped Classical

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments LorentzMirror.Moments.CutVolume

variable {d B : ℕ} [NeZero B]

/-- Every pair of marked sites on a retained complete uncut line
is joined by actual jumps. Each successive comparison uses the first
subsequent mark, so it has the physical interval labels. -/
theorem completeLine_marked_axialCoreReachable
    (V : CutVolume d) (ω : Environment d) (mark : Site d → Bool)
    (corners : Finset (Site d)) (hcell : ∀ c ∈ corners, cellSites c B ⊆ V.sites)
    {corner : Site d} (hc : corner ∈ corners) (L : CellLine d B)
    (hcomplete : V.CompleteLine ω (hcell corner hc) L)
    (hstraight : ∀ x, mark x = false → ω x = Matching.straight d)
    (hkept : ∀ k l : Fin B, (l : ℕ) = k + 1 →
      ¬ V.IsTerminated (V.lineDart (hcell corner hc) L k true))
    (a b : Fin B) (ha : mark (L.site corner a) = true) (hb : mark (L.site corner b) = true) :
    Relation.ReflTransGen (axialCoreStep V ω (V.retainedCore ω mark corners hcell) mark)
      (L.site corner a) (L.site corner b) := by
  let C := V.retainedCore ω mark corners hcell
  have forward (gap : ℕ) :
      ∀ x y : Fin B, (x : ℕ) ≤ y → (y : ℕ) - x = gap →
        mark (L.site corner x) = true → mark (L.site corner y) = true →
        Relation.ReflTransGen (axialCoreStep V ω C mark) (L.site corner x) (L.site corner y) := by
    induction gap using Nat.strong_induction_on with
    | h gap ih =>
      intro x y hxy hgap hx hy
      by_cases hxy' : x = y
      · subst y
        exact .refl
      have hlt : x < y := lt_of_le_of_ne hxy hxy'
      let marks := Finset.univ.filter fun t : Fin B => x < t ∧ t ≤ y ∧ mark (L.site corner t) = true
      have hY : y ∈ marks := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hlt,le_rfl,hy⟩
      let next := marks.min' ⟨y,hY⟩
      obtain ⟨_,hxn,hny,hnmark⟩ := Finset.mem_filter.mp (marks.min'_mem ⟨y,hY⟩)
      let N := (next : ℕ) - x - 1
      have hN : (x : ℕ) + (N + 1) = next := by dsimp [N]; omega
      let idx (j : ℕ) : Fin B := if h : (x : ℕ) + j < B then ⟨x+j,h⟩ else next
      have hidx (j : ℕ) (hj : j ≤ N+1) : (idx j : ℕ) = x+j := by
        have h : (x : ℕ) + j < B := (Nat.add_le_add_left hj _).trans_lt (hN ▸ next.isLt)
        simp [idx,h]
      have hfirst : idx 0 = x := Fin.ext (by simpa using hidx 0 (Nat.zero_le _))
      have hlast : idx (N+1) = next := Fin.ext ((hidx _ le_rfl).trans hN)
      have hstep (j : ℕ) (hj : j ≤ N) : (idx (j+1) : ℕ) = idx j + 1 := by
        rw [hidx _ (by omega),hidx _ (by omega)]
        omega
      have hm (j : ℕ) (hj : j < N) : mark (L.site corner (idx (j+1))) = false := by
        by_contra! hm
        have hindex := hidx (j+1) (by omega)
        have hi : (idx (j+1) : ℕ) < next := by omega
        have hmem : idx (j+1) ∈ marks := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_,by simpa using hm⟩
          · change (x : ℕ) < (idx (j+1) : ℕ)
            omega
          · exact hi.le.trans hny
        exact (not_lt_of_ge (marks.min'_le _ hmem)) hi
      have hfirstMark : mark (L.site corner (idx 0)) = true := by rwa [hfirst]
      have hlastMark : mark (L.site corner (idx (N+1))) = true := by rwa [hlast]
      have he := V.lineMarked_jump_to_next_mark ω mark corners hcell hc L hcomplete N idx
        hfirstMark hlastMark hstep (fun j hj => hkept _ _ (hstep j hj)) hm
        (fun j hj => hstraight _ (hm j hj))
      let e := V.lineMarkJump ω mark corners hcell hc L hcomplete (idx 0) true hfirstMark
      let f := V.lineMarkJump ω mark corners hcell hc L hcomplete (idx (N+1)) false hlastMark
      let trace (j : ℕ) : {x : Site d // x ∈ V.sites} :=
        (V.lineDart (hcell corner hc) L (idx j) true).1
      have hJump : axialCoreStep V ω C mark (L.site corner x) (L.site corner next) := by
        have hh := axialCoreStep_of_trace (mark := mark) e f trace L.axis N rfl rfl
          (fun j hj => (L.succ_site corner (idx j) (idx (j+1)) (hstep j hj)).symm)
          hfirstMark hlastMark hm he.2
        change axialCoreStep V ω C mark (L.site corner (idx 0)) (L.site corner (idx (N+1))) at hh
        rwa [hfirst,hlast] at hh
      exact (Relation.ReflTransGen.single hJump).trans (ih ((y : ℕ)-next) (by omega) next y hny rfl hnmark hy)
  rcases le_total a b with h | h
  · exact forward ((b : ℕ)-a) a b h rfl ha hb
  · exact axialCoreStep_reachable_symm (forward ((a : ℕ)-b) b a h rfl hb ha)

/-- In a good uncut retained cell, the actual mark-to-mark
connections lift the complete-line contact walk to physical jumps. -/
theorem retainedCell_marked_axialCoreReachable
    (V : CutVolume d) (ω : Environment d) (mark : Site d → Bool)
    (corners : Finset (Site d)) (hcell : ∀ c ∈ corners, cellSites c B ⊆ V.sites)
    {corner : Site d} (hc : corner ∈ corners)
    (L M K slope : ℝ) (hslope : 0 < slope)
    (hg : MarkedCellGood B L M K slope mark V.sites corner (Active ω (keptBonds V.sites V.cuts)))
    (hstraight : ∀ x, mark x = false → ω x = Matching.straight d)
    (hkept : ∀ L : CellLine d B, ∀ k l : Fin B, (l : ℕ) = k + 1 →
      ¬ V.IsTerminated (V.lineDart (hcell corner hc) L k true))
    (line₁ line₂ : completeMarkedLines B corner (Active ω (keptBonds V.sites V.cuts)))
    (a b : Fin B) (ha : mark (line₁.val.site corner a) = true)
    (hb : mark (line₂.val.site corner b) = true) :
    Relation.ReflTransGen (axialCoreStep V ω (V.retainedCore ω mark corners hcell) mark)
      (line₁.val.site corner a) (line₂.val.site corner b) := by
  let C := V.retainedCore ω mark corners hcell
  let U := completeMarkedLines B corner (Active ω (keptBonds V.sites V.cuts))
  let G := completeMarkedLineGraph (B := B) corner mark (Active ω (keptBonds V.sites V.cuts))
  have hcpl (u : U) : V.CompleteLine ω (hcell corner hc) u.val := by
    intro k side
    exact (V.active_iff_retention ω (V.lineDart (hcell corner hc) u.val k side)).mpr
      ((Finset.mem_filter.mp u.property).2 k side)
  have hsame (u : U) (x y : Fin B) (hx : mark (u.val.site corner x) = true)
      (hy : mark (u.val.site corner y) = true) :
      Relation.ReflTransGen (axialCoreStep V ω C mark) (u.val.site corner x) (u.val.site corner y) :=
    completeLine_marked_axialCoreReachable V ω mark corners hcell hc u.val (hcpl u)
      hstraight (hkept u.val) x y hx hy
  obtain ⟨walk⟩ := completeMarkedLineGraph_preconnected L M K slope hslope mark V.sites corner
    (Active ω (keptBonds V.sites V.cuts)) hg line₁ line₂
  have hlift {u v : U} (walk : G.Walk u v) :
      ∀ x y : Fin B, mark (u.val.site corner x) = true → mark (v.val.site corner y) = true →
        Relation.ReflTransGen (axialCoreStep V ω C mark) (u.val.site corner x) (v.val.site corner y) := by
    induction walk with
    | nil => exact fun x y hx hy => hsame _ x y hx hy
    | @cons u v w huv path ih =>
      intro x y hx hy
      obtain ⟨_,e,he,he'⟩ := huv
      let a := e.2 e.1.1
      let b := e.2 e.1.2
      let site : Site d := fun i => corner i + (e.2 i).val
      have hm : mark site = true := (Finset.mem_filter.mp he).2
      have ht : (CellLine.fullContactTail e).site corner a = site := by
        funext i
        simp [site,a,CellLine.fullContactTail,CellLine.atOffset,CellLine.site,Function.update_idem]
      have hh : (CellLine.fullContactHead e).site corner b = site := by
        funext i
        simp [site,b,CellLine.fullContactHead,CellLine.atOffset,CellLine.site,Function.update_idem]
      rcases he' with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · rw [h₁] at ht
        rw [h₂] at hh
        exact ((hsame u x a hx (ht ▸ hm)).trans
          (show Relation.ReflTransGen (axialCoreStep V ω C mark) (u.val.site corner a)
              (v.val.site corner b) by rw [ht,hh])).trans (ih b y (hh ▸ hm) hy)
      · rw [h₁] at ht
        rw [h₂] at hh
        exact ((hsame u x b hx (hh ▸ hm)).trans
          (show Relation.ReflTransGen (axialCoreStep V ω C mark) (u.val.site corner b)
              (v.val.site corner a) by rw [ht,hh])).trans (ih a y (ht ▸ hm) hy)
  exact hlift walk a b ha hb

end LorentzMirror.Homogenization
