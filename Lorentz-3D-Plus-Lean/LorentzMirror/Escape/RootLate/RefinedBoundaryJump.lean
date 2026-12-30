import LorentzMirror.Escape.RootLate.RefinedLineBudget

namespace LorentzMirror.Moments.CutVolume

open LorentzMirror.Retention
open scoped Classical

variable {d : ℕ} {V : CutVolume d} (B : BoxOrientation V.sites (∅ : Set (PhysicalBond d)))
    (hcut : ∀ b, V.cut b = false) (flags : ↥V.sites → Bool)
    (known : ↥V.sites → Port d → Option (Port d))
    (hW : Nonempty (B.ActiveCompletions flags known)) (origin : Site d) (width : ℕ)

local notation "contacts" => B.physicalFaceContacts origin width
local notation "R" => B.physicalReports flags known

private theorem kept_of_positions (x y : Site d) (v : Port d)
    (hx : x ∈ V.sites) (hy : y ∈ V.sites) (he : y = x + v.displacement) :
    physicalBond (x,v) ∈ keptBonds V.sites ∅ := by
  refine physicalBond_mem_keptBonds.mpr ⟨Set.notMem_empty _,hx,?_⟩
  change x + v.displacement ∈ V.sites
  rwa [← he]

private theorem departure_code (a : B.graph.Departure) :
    V.reportArrowStartDart B hcut a.val =
      .inl (⟨(B.departurePort a).val.1,(B.departurePort a).property.1⟩,(B.departurePort a).val.2) := by
  rcases a with ⟨a,h⟩
  cases a
  · rfl
  · exact False.elim (h rfl)

private theorem arrival_code (a : B.graph.Arrival) :
    V.reportArrowEndDart B hcut a.val =
      .inl (⟨(B.arrivalPort a).val.1,(B.arrivalPort a).property.1⟩,(B.arrivalPort a).val.2) := by
  rcases a with ⟨a,h⟩
  cases a with
  | inr _ => rfl
  | inl a =>
    have ha : physicalBond a.val ∈ keptBonds V.sites ∅ := by
      by_contra hn
      exact h (by simp only [BoxOrientation.graph,ite_eq_right hn])
    simp only [reportArrowEndDart,dite_eq_left ha]
    rfl

private theorem noContact_of_cell_travel (idx : Site d) (hwidth : 0 < width)
    (a : B.Label) (x y : Site d) (v : Port d)
    (hcell : cellSites (scaledCellCorner origin width idx) width ⊆ V.sites)
    (hx : x ∈ cellSites (scaledCellCorner origin width idx) width)
    (hy : y ∈ cellSites (scaledCellCorner origin width idx) width)
    (ha : B.travel a = (x,v)) (he : y = x + v.displacement) :
    a ∉ contacts := by
  have hk : physicalBond (B.travel a) ∈ keptBonds V.sites ∅ :=
    ha ▸ kept_of_positions x y v (hcell hx) (hcell hy) he
  apply B.not_faceContact_of_same_cell origin idx hwidth a (B.reportTail_ne_none_of_travel_kept a hk)
    (B.reportHead_ne_none_of_travel_kept a hk)
  · rwa [ha]
  · rw [ha]
    change x + v.displacement ∈ _
    rwa [← he]

variable {ω : Environment d} {core : Finset (Site d)}

/-- An outward-oriented line to the outer boundary pays the two
properly ordered legs of the physical terminal contact. -/
theorem refinedPaid_boundary_outward {A : B.graph.DirectedAssignment} (hA : B.Realizes ω A)
    (e : V.Jump ω core) (x : ℕ → Site d) (v : Port d) (n : ℕ) (idx : Site d)
    (hwidth : 0 < width) (s : B.Out)
    (hcell : cellSites (scaledCellCorner origin width idx) width ⊆ V.sites)
    (hx : ∀ j ≤ n, x j ∈ cellSites (scaledCellCorner origin width idx) width)
    (hstart : s.val = (x 0,v)) (hstep : ∀ j < n, x (j+1) = x j + v.displacement)
    (hflags : ∀ j (hj : 0 < j) (hk : j ≤ n), flags ⟨x j,hcell (hx j hk)⟩ = false)
    (hblank : ∀ i : V.sites, flags i = false → ω i.val = Matching.straight d)
    (hknown : ∀ i v, v ∈ B.portMask i → known i v = none)
    (hm : flags ⟨x 0,hcell (hx _ (Nat.zero_le _))⟩ = true)
    (t : V.Terminal) (ht : t.val.state = (x n,v))
    (he₁ : e.val.val = .inl (⟨x 0,hcell (hx _ (Nat.zero_le _))⟩,v))
    (he₂ : (V.reverseJump ω core e).val.val = .inr t) :
    V.RefinedPaidJump B hcut flags known hW origin width e := by
  let start : B.Label := .inl s
  have hkeep (j : ℕ) (hj : j < n) : physicalBond (x j,v) ∈ keptBonds V.sites ∅ :=
    kept_of_positions _ _ _ (hcell (hx _ hj.le)) (hcell (hx _ hj)) (hstep _ hj)
  have hh : n = 0 ∨ B.graph.head start ≠ none := by
    by_cases h : n = 0
    · exact Or.inl h
    · apply Or.inr
      apply B.reportHead_ne_none_of_travel_kept
      change physicalBond s.val ∈ _
      rw [hstart]
      exact hkeep 0 (Nat.pos_of_ne_zero h)
  obtain ⟨a,ha,htravel,hchain⟩ := B.straight_physical_report_trace flags known hA x v start n
    hstart hstep (fun j _ hj => hkeep j hj) hh (fun j _ hk => hcell (hx j hk)) hflags hblank
  let last := a (Fin.last n)
  have hv : B.travel last = (x n,v) := htravel (Fin.last n)
  have hlast : physicalBond (B.travel last) ∉ keptBonds V.sites ∅ := by
    rw [hv,← ht]
    exact (V.terminated_iff_not_kept_uncut hcut _).mp t.property
  have hl : B.graph.head last = none := by
    cases h : last with
    | inl o =>
      change (if physicalBond o.val ∈ keptBonds V.sites ∅ then some (reverseState o.val).1 else none) = none
      have hno : physicalBond o.val ∉ keptBonds V.sites ∅ := by
        rw [h] at hlast
        exact hlast
      exact ite_eq_right hno
    | inr i =>
      have he : B.travel last = (x n,v) := hv
      rw [h] at he
      change reverseState i.val.val = (x n,v) at he
      have hh := congrArg Prod.fst he
      have ha : (reverseState i.val.val).1 ∈ V.sites := hh ▸ hcell (hx n le_rfl)
      exact False.elim (i.property (physicalBond_mem_keptBonds.mpr
        ⟨Set.notMem_empty _,i.val.property.1,ha⟩))
  have he : B.graph.IsReportEnd R last := by
    intro p _ hp
    exact p.1.property (hp ▸ hl)
  let dep : B.graph.Departure := ⟨start,Option.some_ne_none _⟩
  have hs : B.graph.IsReportStart R start := by
    apply B.marked_departure_isReportStart flags known hknown dep
    have hh : (⟨(B.departurePort dep).val.1,(B.departurePort dep).property.1⟩ : ↥V.sites) =
      ⟨x 0,hcell (hx _ (Nat.zero_le _))⟩ :=
      Subtype.ext (congrArg Prod.fst ((B.departure_travel dep).trans hstart))
    rwa [hh]
  have hend : V.reportArrowEndDart B hcut last = .inr t := by
    obtain ⟨o,ho,hko⟩ := B.head_eq_none_iff.mp hl
    have hh : o.val = t.val.state := by rw [ht,← hv,ho]; rfl
    have ht' : (⟨(⟨o.val.1,o.property.1⟩,o.val.2), (V.terminated_iff_not_kept_uncut hcut _).mpr hko⟩ : V.Terminal) = t :=
      Subtype.ext (Prod.ext (Subtype.ext (congrArg Prod.fst hh)) (congrArg (fun t : State d => t.2) hh))
    rw [ho]
    simp only [reportArrowEndDart,dite_eq_right hko]
    exact congrArg Sum.inr ht'
  let left := List.ofFn (fun k : Fin n => a k.castSucc)
  have hsplit : List.ofFn a = left ++ [last] := List.ofFn_succ_last
  have ht₀ : (left ++ [last]).head? = some start := by
    rw [← hsplit,List.ofFn_succ]
    exact congrArg some ha
  have hc : (left ++ [last]).IsChain (B.graph.PinnedNext R) := hsplit ▸ hchain
  refine V.refinedPaidJump_of_oneContact B hcut flags known hW origin width e false
    ⟨last,B.mem_physicalFaceContacts_of_terminal origin width last (Or.inr hl)⟩
    left [] start last ht₀ rfl ?_ (by simp) hc (List.IsChain.singleton _) hs he ?_ ?_
  · intro z hz
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hz
    exact V.noContact_of_cell_travel B origin width idx hwidth _ _ _ _ hcell
      (hx _ k.isLt.le) (hx _ k.isLt) (htravel k.castSucc) (hstep _ k.isLt)
  · simp only [Bool.false_eq_true,ite_false]
    rw [he₁,show V.reportArrowStartDart B hcut start = _ from V.departure_code B hcut dep]
    have hh := (B.departure_travel dep).trans hstart
    exact congrArg Sum.inl
      (Prod.ext (Subtype.ext (congrArg Prod.fst hh)) (congrArg (fun t : State d => t.2) hh))
  · simpa only [Bool.false_eq_true,ite_false,he₂] using hend

/-- An inward-oriented terminal source uses the same contact in the
opposite chronology, followed by the exact reported leg to the mark. -/
theorem refinedPaid_boundary_inward {A : B.graph.DirectedAssignment} (hA : B.Realizes ω A)
    (e : V.Jump ω core) (x : ℕ → Site d) (v : Port d) (n : ℕ) (idx : Site d)
    (hwidth : 0 < width) (s : B.Entry)
    (hcell : cellSites (scaledCellCorner origin width idx) width ⊆ V.sites)
    (hx : ∀ j ≤ n, x j ∈ cellSites (scaledCellCorner origin width idx) width)
    (hstart : s.val.val = (x n,v)) (hstep : ∀ j < n, x (j+1) = x j + v.displacement)
    (hflags : ∀ j (hj : 0 < j) (hk : j ≤ n), flags ⟨x j,hcell (hx j hk)⟩ = false)
    (hblank : ∀ i : V.sites, flags i = false → ω i.val = Matching.straight d)
    (hknown : ∀ i v, v ∈ B.portMask i → known i v = none)
    (hm : flags ⟨x 0,hcell (hx _ (Nat.zero_le _))⟩ = true)
    (t : V.Terminal) (ht : t.val.state = (x n,v))
    (he₁ : e.val.val = .inl (⟨x 0,hcell (hx _ (Nat.zero_le _))⟩,v))
    (he₂ : (V.reverseJump ω core e).val.val = .inr t) :
    V.RefinedPaidJump B hcut flags known hW origin width e := by
  let start : B.Label := .inr s
  let y (j : ℕ) := if j = 0 then x n + v.displacement else x (n+1-j)
  have hy₀ : B.travel start = (y 0,v.opposite) := by
    change reverseState s.val.val = _
    rw [hstart]
    rfl
  have hy (j : ℕ) (hj : j ≤ n) : y (j+1) = y j + v.opposite.displacement := by
    by_cases hz : j = 0
    · subst j
      simp only [y,if_pos rfl,Nat.succ_ne_zero,if_neg,if_false,show n+1-1 = n by omega,
        Port.displacement_opposite,add_neg_cancel_right]
    · simp only [y,if_neg hz,Nat.succ_ne_zero,if_neg]
      rw [show n+1-(j+1) = n-j by omega,show n+1-j = (n-j)+1 by omega,
        hstep _ (by omega),Port.displacement_opposite,add_neg_cancel_right,if_false]
  have hinside (j : ℕ) (hj : 0 < j) (hk : j ≤ n+1) :
      y j ∈ cellSites (scaledCellCorner origin width idx) width := by
    simp only [y,if_neg (Nat.ne_of_gt hj)]
    exact hx _ (by omega)
  have hkeep (j : ℕ) (hj : 0 < j) (hk : j ≤ n) :
      physicalBond (y j,v.opposite) ∈ keptBonds V.sites ∅ :=
    kept_of_positions _ _ _ (hcell (hinside j hj (by omega)))
      (hcell (hinside (j+1) (by omega) (by omega))) (hy j hk)
  have hh : B.graph.head start ≠ none := Option.some_ne_none _
  have hrevFlags (j : ℕ) (hj : 0 < j) (hk : j ≤ n) :
      flags ⟨y j,hcell (hinside j hj (by omega))⟩ = false := by
    have he : (⟨y j,hcell (hinside j hj (by omega))⟩ : ↥V.sites) =
      ⟨x (n+1-j),hcell (hx _ (by omega))⟩ := Subtype.ext (if_neg (Nat.ne_of_gt hj))
    rw [he]
    exact hflags _ (by omega) (by omega)
  obtain ⟨a,ha,htravel,hchain⟩ := B.straight_physical_report_trace flags known hA y v.opposite start n
    hy₀ (fun j hj => hy j hj.le) (fun j hj hk => hkeep j hj hk.le) (Or.inr hh)
    (fun j hj hk => hcell (hinside _ hj (by omega))) hrevFlags hblank
  let last := a (Fin.last n)
  have hs : B.graph.IsReportStart R start := by
    intro p _ hp
    exact p.2.property (hp.symm ▸ (show B.graph.tail start = none from rfl))
  have hl : B.graph.head last ≠ none := by
    by_cases hn : n = 0
    · subst n
      change B.graph.head (a 0) ≠ none
      rwa [ha]
    · have h := htravel (Fin.last n)
      change B.travel last = (y n,v.opposite) at h
      exact B.reportHead_ne_none_of_travel_kept last (h ▸ hkeep n (Nat.pos_of_ne_zero hn) le_rfl)
  let arr : B.graph.Arrival := ⟨last,hl⟩
  have hxlast : reverseState (B.travel last) = (x 0,v) := by
    have ht := htravel (Fin.last n)
    change B.travel last = (y n,v.opposite) at ht
    rw [ht]
    have h : (reverseState (y n,v.opposite)).1 = x 0 := by
      change y n + v.opposite.displacement = x 0
      rw [← hy n le_rfl]
      simp [y]
    exact Prod.ext h (Port.opposite_opposite v)
  have hval : (B.arrivalPort arr).val = (x 0,v) := (B.arrival_reverse_travel arr).trans hxlast
  have he : B.graph.IsReportEnd R last := by
    apply B.marked_arrival_isReportEnd flags known hknown arr
    have hh' : (⟨(B.arrivalPort arr).val.1,(B.arrivalPort arr).property.1⟩ : ↥V.sites) =
      ⟨x 0,hcell (hx _ (Nat.zero_le _))⟩ := Subtype.ext (congrArg Prod.fst hval)
    rwa [hh']
  let right := List.ofFn (fun k : Fin n => a k.succ)
  have hsplit : List.ofFn a = start :: right := by rw [List.ofFn_succ,ha]
  have hc : (start :: right).IsChain (B.graph.PinnedNext R) := hsplit ▸ hchain
  have hb : (start :: right).getLast? = some last := by
    rw [← hsplit,List.ofFn_succ_last]
    exact List.getLast?_eq_some_iff.mpr ⟨_,rfl⟩
  have htail : B.graph.tail start = none := rfl
  refine V.refinedPaidJump_of_oneContact B hcut flags known hW origin width e true
    ⟨start,B.mem_physicalFaceContacts_of_terminal origin width start (Or.inl htail)⟩
    [] right start last rfl hb (by simp) ?_ (List.IsChain.singleton _) hc hs he ?_ ?_
  · intro z hz
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hz
    have hk : k.val+1 ≤ n := k.isLt
    exact V.noContact_of_cell_travel B origin width idx hwidth _ _ _ _ hcell
      (hinside (k.val+1) (by omega) (by omega)) (hinside (k.val+1+1) (by omega) (by omega))
      (htravel k.succ) (hy _ hk)
  · simp only [ite_true,he₂]
    change V.reportArrowStartDart B hcut start = .inr t
    exact congrArg Sum.inr (Subtype.ext (Prod.ext (Subtype.ext
      (congrArg Prod.fst (hstart.trans ht.symm)))
      (congrArg (fun q : State d => q.2) (hstart.trans ht.symm))))
  · change V.reportArrowEndDart B hcut last = e.val.val
    rw [he₁,show V.reportArrowEndDart B hcut last = _ from V.arrival_code B hcut arr]
    exact congrArg Sum.inl (Prod.ext (Subtype.ext (congrArg Prod.fst hval))
      (congrArg (fun q : State d => q.2) hval))

/-- The outward and inward constructions cover the actual fair
orientation of every marked-to-terminal straight run in a cell. -/
theorem refinedPaid_boundary_run (A : B.ActiveCompletions flags known) (J : B.InactiveCompletions flags known)
    (e : V.Jump (B.extendField (B.complete A.val J.val)) core)
    (x : ℕ → Site d) (v : Port d) (n : ℕ) (idx : Site d) (hwidth : 0 < width)
    (hcell : cellSites (scaledCellCorner origin width idx) width ⊆ V.sites)
    (hx : ∀ j ≤ n, x j ∈ cellSites (scaledCellCorner origin width idx) width)
    (hstep : ∀ j < n, x (j+1) = x j + v.displacement)
    (hflags : ∀ j (hj : 0 < j) (hk : j ≤ n), flags ⟨x j,hcell (hx j hk)⟩ = false)
    (hblank : ∀ i : V.sites, flags i = false → B.extendField (B.complete A.val J.val) i.val = Matching.straight d)
    (hknown : ∀ i v, v ∈ B.portMask i → known i v = none)
    (hm : flags ⟨x 0,hcell (hx _ (Nat.zero_le _))⟩ = true)
    (t : V.Terminal) (ht : t.val.state = (x n,v))
    (he₁ : e.val.val = .inl (⟨x 0,hcell (hx _ (Nat.zero_le _))⟩,v))
    (he₂ : (V.reverseJump _ core e).val.val = .inr t) :
    V.RefinedPaidJump B hcut flags known hW origin width e := by
  let m := B.complete A.val J.val
  let ω := B.extendField m
  have hreal := B.complete_realizes A.val J.val
  have hdir := B.complete_respectsDirection A.val J.val
  have hi (j : ℕ) (hj : j ≤ n) : x j ∈ V.sites := hcell (hx j hj)
  have hkeep (j : ℕ) (hj : j < n) : physicalBond (x j,v) ∈ keptBonds V.sites ∅ :=
    kept_of_positions _ _ _ (hi _ hj.le) (hi _ hj) (hstep _ hj)
  have hstepω (j : ℕ) (hj : j < n) : step ω (x j,v) = (x (j+1),v) := by
    change (x j + v.displacement, ω (x j + v.displacement) v.opposite) = _
    rw [← hstep j hj]
    have hb : ω (x (j+1)) = Matching.straight d := hblank ⟨_,hi _ hj⟩ (hflags _ (by omega) hj)
    rw [hb]
    exact Prod.ext rfl (Port.opposite_opposite v)
  have hmask := (B.complete_activity_iff A.val J.val).mpr A.property.1
  have ha₀ : B.active (x 0,v) := by
    apply (hmask _ (hi _ (by omega))).mpr
    have hh : V.Active ω e.val.val := e.val.property
    rw [he₁] at hh
    exact V.report_active_of_cutVolume_active ω hcut _ hh
  have ha (j : ℕ) (hj : j ≤ n) : B.active (x j,v) := by
    induction j with
    | zero => exact ha₀
    | succ j ih =>
      apply (hmask _ (hi _ hj)).mpr
      rw [← hstepω j hj,active_step_iff ω (keptBonds_finite _ _)]
      exact (hmask _ (hi _ (by omega))).mp (ih (by omega))
  have hsign (j : ℕ) (hj : j ≤ n) : B.outward (x j,v) ↔ B.outward (x 0,v) := by
    induction j with
    | zero => exact Iff.rfl
    | succ j ih =>
      rw [← hstepω j hj]
      exact (B.outward_step_iff_of_realized_direction m hdir _ (hkeep j hj) (ha j (by omega))).trans
        (ih (by omega))
  by_cases hs : B.outward (x 0,v)
  · exact V.refinedPaid_boundary_outward B hcut flags known hW origin width hreal
      e x v n idx hwidth ⟨(x 0,v),hi _ (Nat.zero_le _),ha₀,hs⟩ hcell hx rfl hstep
      hflags hblank hknown hm t ht he₁ he₂
  · have hnot : ¬ B.outward (x n,v) := fun h => hs ((hsign n le_rfl).mp h)
    have hterm : physicalBond (x n,v) ∉ keptBonds V.sites ∅ :=
      ht ▸ (V.terminated_iff_not_kept_uncut hcut _).mp t.property
    let s : B.Entry := ⟨⟨(x n,v),hi n le_rfl,ha n le_rfl,hnot⟩,hterm⟩
    exact V.refinedPaid_boundary_inward B hcut flags known hW origin width hreal
      e x v n idx hwidth s hcell hx rfl hstep hflags hblank hknown hm t ht he₁ he₂

end LorentzMirror.Moments.CutVolume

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
local notation "FINE" => B.physicalContactCompression flags known hW X.origin width

theorem refinedPaid_boundary
    (hmark : ∀ i : ↥V.sites, flags i = mark i.val)
    (hknown : ∀ i v, v ∈ B.portMask i → known i v = none)
    (c : Site d) (L : CellLine d width) (hc : c ∈ X.corners)
    (hL : V.CompleteLine ω (X.corners_inside c hc) L) (side : Bool) (idx : ℕ → Fin width) (N : ℕ)
    (hm : mark (L.site c (idx 0)) = true)
    (hnext : ∀ j < N, AxialStep side (idx j) (idx (j+1)))
    (hblank : ∀ j < N, mark (L.site c (idx (j+1))) = false)
    (hend : V.IsTerminated (V.lineDart (X.corners_inside c hc) L (idx N) side)) :
    Paid (V.lineMarkJump ω mark X.corners X.corners_inside hc L hL (idx 0) side hm) := by
  let x := fun j => L.site c (idx j)
  let y (j : ℕ) : ↥V.sites := ⟨x j,X.corners_inside c hc (L.site_mem_cell c (idx j))⟩
  let e := V.lineMarkJump ω mark X.corners X.corners_inside hc L hL (idx 0) side hm
  let t : V.Terminal := ⟨(y N,(L.axis,side)),hend⟩
  have hstep (j : ℕ) (hj : j < N) : x (j+1) = x j + Port.displacement (L.axis,side) := by
    have hs := hnext j hj
    cases side with
    | true => exact (L.succ_site c _ _ hs).symm
    | false =>
      have he : x (j+1) + Port.displacement (L.axis,true) = x j := L.succ_site c _ _ hs
      rw [show Port.displacement (L.axis,false) = -Port.displacement (L.axis,true) from
        Port.displacement_opposite (L.axis,true),← he,add_neg_cancel_right]
  have hclear (j : ℕ) (hj : j < N) :
      ¬ V.IsTerminated (V.lineDart (X.corners_inside c hc) L (idx j) side) := by
    rintro (ho | hf)
    · apply ho
      change x j + Port.displacement (L.axis,side) ∈ V.sites
      rw [← hstep j hj]
      exact (y (j+1)).property
    · rw [hcut] at hf
      contradiction
  have hterminal : V.reverseJump ω X.core e = V.terminalJump ω X.core t :=
    (V.lineMarked_axial_jump_to_first_cut ω mark X.corners X.corners_inside hc L hL side N idx hm
      hnext hclear hblank (fun j hj => X.blank _ (hblank j hj)) hend).2
  obtain ⟨z,_,hz⟩ := Finset.mem_image.mp hc
  have hcells : cellSites (scaledCellCorner X.origin width z) width = cellSites c width :=
    congrArg (fun x => cellSites x width) hz
  refine V.refinedPaid_boundary_run B hcut flags known hW X.origin width A J e x (L.axis,side) N z
    (NeZero.pos width) (fun _ h => X.corners_inside c hc (hcells ▸ h))
    (fun j _ => hcells.symm ▸ L.site_mem_cell c (idx j)) hstep ?_ ?_ hknown ?_ t rfl rfl ?_
  · intro j hj hk
    rw [hmark]
    simpa only [show j-1+1 = j by omega] using hblank (j-1) (by omega)
  · intro i hi
    exact X.blank _ ((hmark i).symm.trans hi)
  · rw [hmark]
    exact hm
  · change (V.reverseJump ω X.core e).val.val = _
    rw [hterminal]
    rfl

/-- The actual retained-line comparison tests the refined occupied
vertices. Consecutive intervals and both face families are paid by
their physical route legs with a single height-uniform jump budget. -/
noncomputable def refinedFaceJumpBudget
    (hmark : ∀ i : ↥V.sites, flags i = mark i.val)
    (hknown : ∀ i v, v ∈ B.portMask i → known i v = none)
    (u : (FINE).graph.OccupiedSite → ℝ) :
    V.FaceJumpBudget ω mark X.corners X.corners_inside
      (B.contactMarkedPotential flags known hW X.origin width u) (8 * (FINE).graph.supportGraph.edgeEnergy u) where
  toLineJumpBudget :=
    { selected := Paid
      charge := V.refinedPaidJump_charge B hcut flags known hW X.origin width u
      consecutive := fun c hc L hL N idx h =>
        X.refinedPaid_consecutive B hcut flags known hW A J hmark hknown c hc L hL N idx h }
  shared := fun c L hc hc' hL hR l r hl hr leftBlank rightBlank _ =>
    X.refinedPaid_shared B hcut flags known hW A J hmark hknown c L hc hc' hL hR l r hl hr
      leftBlank rightBlank
  boundary := fun c L hc hL side idx N hm hnext hblank _ hend =>
    X.refinedPaid_boundary B hcut flags known hW A J hmark hknown c L hc hL side idx N hm
      hnext hblank hend

end LorentzMirror.Moments.CutVolume.PhysicalCellMeans
