import LorentzMirror.Escape.RootLate.RefinedBoundaryJump
import LorentzMirror.Escape.RootLate.RefinedFaceError

namespace LorentzMirror.Retention.BoxOrientation

open LorentzMirror.Moments
open scoped Classical BigOperators

variable {d : ℕ} {region : Finset (Site d)} (B : BoxOrientation region (∅ : Set (PhysicalBond d)))

private theorem entry_far_outside (a : B.Entry) : (reverseState a.val.val).1 ∉ region := by
  intro h
  exact a.property (physicalBond_mem_keptBonds.mpr ⟨Set.notMem_empty _,a.val.property.1,h⟩)

/-- In the uncut box every active physical bond has a unique
oriented label, including bonds crossing the outer boundary. -/
theorem physicalBond_travel_injective :
    Function.Injective (fun a : B.Label => physicalBond (B.travel a)) := by
  intro a b h
  rcases physicalBond_eq_iff.mp h with hh | hh
  · cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (Subtype.ext hh.symm)
      | inr b =>
        exact False.elim (B.entry_far_outside b ((congrArg Prod.fst hh).symm ▸ a.property.1))
    | inr a =>
      cases b with
      | inl b =>
        exact False.elim (B.entry_far_outside a (congrArg Prod.fst hh ▸ b.property.1))
      | inr b =>
        have he : reverseState b.val.val = reverseState a.val.val := hh
        have he' := congrArg reverseState he
        rw [reverseState_reverseState,reverseState_reverseState] at he'
        exact congrArg Sum.inr (Subtype.ext (Subtype.ext he'.symm))
  · cases a with
    | inl a =>
      cases b with
      | inl b =>
        have he : b.val = reverseState a.val := hh
        have hk : physicalBond a.val ∈ keptBonds region ∅ := physicalBond_mem_keptBonds.mpr
          ⟨Set.notMem_empty _,a.property.1,congrArg Prod.fst he ▸ b.property.1⟩
        exact False.elim (((B.flip _ hk a.property.2.1).mp (he ▸ b.property.2.2)) a.property.2.2)
      | inr b =>
        have he : reverseState b.val.val = reverseState a.val := hh
        have he' := congrArg reverseState he
        rw [reverseState_reverseState,reverseState_reverseState] at he'
        exact False.elim (b.val.property.2.2 (he'.symm ▸ a.property.2.2))
    | inr a =>
      cases b with
      | inl b =>
        have he : b.val = reverseState (reverseState a.val.val) := hh
        rw [reverseState_reverseState] at he
        exact False.elim (a.val.property.2.2 (he ▸ b.property.2.2))
      | inr b =>
        have he : reverseState b.val.val = reverseState (reverseState a.val.val) := hh
        rw [reverseState_reverseState] at he
        exact False.elim (B.entry_far_outside b ((congrArg Prod.fst he).symm ▸ a.val.property.1))

/-- Label the physical bond of an active in-box port. When the
label enters the port it is read by the actual arrival equivalence. -/
noncomputable def activePortBondLabel (a : State d) (ha : a.1 ∈ region) (hact : B.active a) : B.Label :=
  if h : B.outward a then .inl ⟨a,ha,hact,h⟩
  else (B.arrivalPort.symm ⟨a,ha,hact,h⟩).val

theorem activePortBondLabel_bond (a : State d) (ha : a.1 ∈ region) (hact : B.active a) :
    physicalBond (B.travel (B.activePortBondLabel a ha hact)) = physicalBond a := by
  unfold activePortBondLabel
  split
  · rfl
  · rename_i h
    let z := B.arrivalPort.symm ⟨a,ha,hact,h⟩
    have he : (B.arrivalPort z).val = a := congrArg Subtype.val (B.arrivalPort.apply_symm_apply _)
    rw [B.arrival_reverse_travel] at he
    exact (physicalBond_reverseState (B.travel z.val)).symm.trans (congrArg physicalBond he)

end LorentzMirror.Retention.BoxOrientation

namespace LorentzMirror.Moments.CutVolume

open LorentzMirror.Retention
open LorentzMirror.Retention.ArrowGraph
open scoped Classical

variable {d : ℕ} {V : CutVolume d} (B : BoxOrientation V.sites (∅ : Set (PhysicalBond d)))
    (flags : ↥V.sites → Bool) (known : ↥V.sites → Port d → Option (Port d))
    (hW : Nonempty (B.ActiveCompletions flags known)) (origin : Site d) (width : ℕ)

local notation "contacts" => B.physicalFaceContacts origin width
local notation "R" => B.physicalReports flags known
local notation "FEASIBLE" => B.physicalContactFeasible flags known hW
local notation "C" => B.physicalContactCompression flags known hW origin width

private theorem same_cell_leg_not_contact (idx : Site d) (hwidth : 0 < width)
    (a : B.Label) (x y : Site d) (v : Port d)
    (hcell : cellSites (scaledCellCorner origin width idx) width ⊆ V.sites)
    (hx : x ∈ cellSites (scaledCellCorner origin width idx) width)
    (hy : y ∈ cellSites (scaledCellCorner origin width idx) width)
    (ha : B.travel a = (x,v)) (he : y = x + v.displacement) : a ∉ contacts := by
  have hk : physicalBond (B.travel a) ∈ keptBonds V.sites ∅ := by
    rw [ha]
    exact physicalBond_mem_keptBonds.mpr ⟨Set.notMem_empty _,hcell hx,by
      change x + v.displacement ∈ V.sites
      rw [← he]
      exact hcell hy⟩
  apply B.not_faceContact_of_same_cell origin idx hwidth a
    (B.reportTail_ne_none_of_travel_kept a hk) (B.reportHead_ne_none_of_travel_kept a hk)
  · rwa [ha]
  · rw [ha]
    change x + v.displacement ∈ _
    rwa [← he]

private theorem scoped_kept_step (x : ℕ → Site d) (v : Port d) (n : ℕ)
    (hinside : ∀ j ≤ n, x j ∈ V.sites)
    (hstep : ∀ j < n, x (j+1) = x j + v.displacement) (j : ℕ) (hj : j < n) :
    physicalBond (x j,v) ∈ keptBonds V.sites ∅ := by
  refine physicalBond_mem_keptBonds.mpr ⟨Set.notMem_empty _,hinside j hj.le,?_⟩
  change x j + v.displacement ∈ V.sites
  rw [← hstep j hj]
  exact hinside _ hj

/-- On the complete-line side of a real face, the forward leg from
the nearest mark ends at the actual physical crossing midpoint. -/
theorem faceLeg_outward {ω : Environment d} {A : B.graph.DirectedAssignment} (hA : B.Realizes ω A)
    (x : ℕ → Site d) (v : Port d) (n : ℕ) (idx : Site d) (hwidth : 0 < width) (s : B.Out)
    (hcell : cellSites (scaledCellCorner origin width idx) width ⊆ V.sites)
    (hx : ∀ j ≤ n, x j ∈ cellSites (scaledCellCorner origin width idx) width)
    (hstart : s.val = (x 0,v)) (hstep : ∀ j < n, x (j+1) = x j + v.displacement)
    (hflags : ∀ j (hj : 0 < j) (hk : j ≤ n), flags ⟨x j,hcell (hx j hk)⟩ = false)
    (hblank : ∀ i : V.sites, flags i = false → ω i.val = Matching.straight d)
    (hknown : ∀ i v, v ∈ B.portMask i → known i v = none)
    (hm : flags ⟨x 0,hcell (hx _ (Nat.zero_le _))⟩ = true)
    (hface : BoxOrientation.faceCellIndex origin width (x n) ≠
      BoxOrientation.faceCellIndex origin width (x n+v.displacement)) :
    ∃ c : ↥contacts, physicalBond (B.travel c.val) = physicalBond (x n,v) ∧
      (C).graph.tail (ContactCompression.arrive FEASIBLE c) = some (.inl (x 0)) := by
  let start : B.Label := .inl s
  have hkeep := scoped_kept_step (V := V) x v n (fun j hj => hcell (hx j hj)) hstep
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
  let c : ↥contacts := ⟨last,B.mem_physicalFaceContacts_of_crossing origin width last (by
    rw [hv]
    exact hface)⟩
  let dep : B.graph.Departure := ⟨start,Option.some_ne_none _⟩
  have hstartCoord : (B.departurePort dep).val.1 = x 0 :=
    congrArg Prod.fst ((B.departure_travel dep).trans hstart)
  have hs : B.graph.IsReportStart R start := by
    apply B.marked_departure_isReportStart flags known hknown dep
    have hh : (⟨(B.departurePort dep).val.1,(B.departurePort dep).property.1⟩ : ↥V.sites) =
      ⟨x 0,hcell (hx _ (Nat.zero_le _))⟩ := Subtype.ext hstartCoord
    rwa [hh]
  let left := List.ofFn (fun k : Fin n => a k.castSucc)
  have hsplit : List.ofFn a = left ++ [last] := List.ofFn_succ_last
  have ht₀ : (left ++ [c.val]).head? = some start := by
    change (left ++ [last]).head? = _
    rw [← hsplit,List.ofFn_succ]
    exact congrArg some ha
  have hl : ∀ z ∈ left, z ∉ contacts := by
    intro z hz
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hz
    exact V.same_cell_leg_not_contact B origin width idx hwidth _ _ _ _ hcell
      (hx _ k.isLt.le) (hx _ k.isLt) (htravel k.castSucc) (hstep _ k.isLt)
  obtain ⟨edge,_,ht,he⟩ := B.graph.compressed_leg_to_contact R contacts FEASIBLE
    c left start ht₀ hl (hsplit ▸ hchain) hs
  refine ⟨c,congrArg physicalBond hv,?_⟩
  have heq := ContactCompression.head_unique FEASIBLE c edge he
  change (C).graph.tail edge = _ at ht
  rw [← heq,ht,B.tail_departurePort dep,hstartCoord]
  rfl

/-- When the real path enters the face, the near-cell leg starts
on the other half of that very same selected contact. -/
theorem faceLeg_inward {ω : Environment d} {A : B.graph.DirectedAssignment} (hA : B.Realizes ω A)
    (x : ℕ → Site d) (v : Port d) (n : ℕ) (idx : Site d) (hwidth : 0 < width)
    (s : B.graph.Arrival)
    (hcell : cellSites (scaledCellCorner origin width idx) width ⊆ V.sites)
    (hx : ∀ j ≤ n, x j ∈ cellSites (scaledCellCorner origin width idx) width)
    (hstart : (B.arrivalPort s).val = (x n,v)) (hstep : ∀ j < n, x (j+1) = x j + v.displacement)
    (hflags : ∀ j (hj : 0 < j) (hk : j ≤ n), flags ⟨x j,hcell (hx j hk)⟩ = false)
    (hblank : ∀ i : V.sites, flags i = false → ω i.val = Matching.straight d)
    (hknown : ∀ i v, v ∈ B.portMask i → known i v = none)
    (hm : flags ⟨x 0,hcell (hx _ (Nat.zero_le _))⟩ = true)
    (hface : BoxOrientation.faceCellIndex origin width (x n) ≠
      BoxOrientation.faceCellIndex origin width (x n+v.displacement)) :
    ∃ c : ↥contacts, physicalBond (B.travel c.val) = physicalBond (x n,v) ∧
      (C).graph.head (ContactCompression.depart FEASIBLE c) = some (.inl (x 0)) := by
  let start := s.val
  let y (j : ℕ) := if j = 0 then x n + v.displacement else x (n+1-j)
  have hstart' : B.travel start = reverseState (x n,v) := by
    rw [B.arrival_reverse_travel] at hstart
    change B.travel s.val = _
    rw [← hstart,reverseState_reverseState]
  have hy₀ : B.travel start = (y 0,v.opposite) := hstart'
  let c : ↥contacts := ⟨start,B.mem_physicalFaceContacts_of_crossing origin width start (by
    rw [hstart',reverseState_reverseState]
    exact hface.symm)⟩
  have hy (j : ℕ) (hj : j ≤ n) : y (j+1) = y j + v.opposite.displacement := by
    by_cases hz : j = 0
    · subst j
      simp only [y,ite_eq_left rfl,Nat.succ_ne_zero,ite_eq_right,ite_false,
        show n+1-1 = n by omega,Port.displacement_opposite,add_neg_cancel_right]
    · simp only [y,ite_eq_right hz,Nat.succ_ne_zero,ite_eq_right,ite_false]
      rw [show n+1-(j+1) = n-j by omega,show n+1-j = (n-j)+1 by omega,
        hstep _ (by omega),Port.displacement_opposite,add_neg_cancel_right]
  have hinside (j : ℕ) (hj : 0 < j) (hk : j ≤ n+1) :
      y j ∈ cellSites (scaledCellCorner origin width idx) width := by
    simp only [y,ite_eq_right (Nat.ne_of_gt hj)]
    exact hx _ (by omega)
  have hkeep (j : ℕ) (hj : 0 < j) (hk : j ≤ n) :
      physicalBond (y j,v.opposite) ∈ keptBonds V.sites ∅ := by
    refine physicalBond_mem_keptBonds.mpr ⟨Set.notMem_empty _,hcell (hinside j hj (by omega)),?_⟩
    change y j + v.opposite.displacement ∈ V.sites
    rw [← hy j hk]
    exact hcell (hinside (j+1) (by omega) (by omega))
  have hrevFlags (j : ℕ) (hj : 0 < j) (hk : j ≤ n) :
      flags ⟨y j,hcell (hinside j hj (by omega))⟩ = false := by
    have he : (⟨y j,hcell (hinside j hj (by omega))⟩ : ↥V.sites) =
      ⟨x (n+1-j),hcell (hx _ (by omega))⟩ := Subtype.ext (ite_eq_right (Nat.ne_of_gt hj))
    rw [he]
    exact hflags _ (by omega) (by omega)
  obtain ⟨a,ha,htravel,hchain⟩ := B.straight_physical_report_trace flags known hA y v.opposite start n
    hy₀ (fun j hj => hy j hj.le) (fun j hj hk => hkeep j hj hk.le) (Or.inr s.property)
    (fun j hj hk => hcell (hinside _ hj (by omega))) hrevFlags hblank
  let last := a (Fin.last n)
  have hl : B.graph.head last ≠ none := by
    by_cases hn : n = 0
    · subst n
      change B.graph.head (a 0) ≠ none
      rw [ha]
      exact s.property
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
  have hc : (c.val :: right).IsChain (B.graph.PinnedNext R) := hsplit ▸ hchain
  have hb : (c.val :: right).getLast? = some last := by
    change (start :: right).getLast? = _
    rw [← hsplit,List.ofFn_succ_last]
    exact List.getLast?_eq_some_iff.mpr ⟨_,rfl⟩
  have hn : ∀ z ∈ right, z ∉ contacts := by
    intro z hz
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hz
    have hk : k.val+1 ≤ n := k.isLt
    exact V.same_cell_leg_not_contact B origin width idx hwidth _ _ _ _ hcell
      (hinside (k.val+1) (by omega) (by omega)) (hinside (k.val+1+1) (by omega) (by omega))
      (htravel k.succ) (hy _ hk)
  obtain ⟨edge,_,ht,he'⟩ := B.graph.compressed_leg_from_contact R contacts FEASIBLE c right last hb hn hc he
  refine ⟨c,(congrArg physicalBond hstart').trans (physicalBond_reverseState _),?_⟩
  have heq := ContactCompression.tail_unique FEASIBLE c edge ht
  change (C).graph.head edge = _ at he'
  rw [← heq,he']
  change (B.graph.head arr.val).map Sum.inl = _
  rw [B.head_arrivalPort,hval]
  rfl

/-- The actual face midpoint is connected to the nearest marked
site on this completed side, in either of the fair orientations. -/
theorem faceLeg_run (A : B.ActiveCompletions flags known) (J : B.InactiveCompletions flags known)
    (x : ℕ → Site d) (v : Port d) (n : ℕ) (idx : Site d) (hwidth : 0 < width)
    (hcell : cellSites (scaledCellCorner origin width idx) width ⊆ V.sites)
    (hx : ∀ j ≤ n, x j ∈ cellSites (scaledCellCorner origin width idx) width)
    (hstep : ∀ j < n, x (j+1) = x j + v.displacement)
    (hflags : ∀ j (hj : 0 < j) (hk : j ≤ n), flags ⟨x j,hcell (hx j hk)⟩ = false)
    (hblank : ∀ i : V.sites, flags i = false → B.extendField (B.complete A.val J.val) i.val = Matching.straight d)
    (hknown : ∀ i v, v ∈ B.portMask i → known i v = none)
    (hm : flags ⟨x 0,hcell (hx _ (Nat.zero_le _))⟩ = true)
    (ha₀ : B.active (x 0,v))
    (hface : BoxOrientation.faceCellIndex origin width (x n) ≠
      BoxOrientation.faceCellIndex origin width (x n+v.displacement)) :
    ∃ (c : ↥contacts) (before : Bool), physicalBond (B.travel c.val) = physicalBond (x n,v) ∧
      (if before then (C).graph.tail (ContactCompression.arrive FEASIBLE c)
        else (C).graph.head (ContactCompression.depart FEASIBLE c)) = some (.inl (x 0)) := by
  let m := B.complete A.val J.val
  let ω := B.extendField m
  have hreal := B.complete_realizes A.val J.val
  have hdir := B.complete_respectsDirection A.val J.val
  have hi (j : ℕ) (hj : j ≤ n) : x j ∈ V.sites := hcell (hx j hj)
  have hkeep := scoped_kept_step (V := V) x v n hi hstep
  have hstepω (j : ℕ) (hj : j < n) : step ω (x j,v) = (x (j+1),v) := by
    change (x j + v.displacement, ω (x j + v.displacement) v.opposite) = _
    rw [← hstep j hj]
    have hb : ω (x (j+1)) = Matching.straight d := hblank ⟨_,hi _ hj⟩ (hflags _ (by omega) hj)
    rw [hb]
    exact Prod.ext rfl (Port.opposite_opposite v)
  have hmask := (B.complete_activity_iff A.val J.val).mpr A.property.1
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
  · obtain ⟨c,hc,he⟩ := V.faceLeg_outward B flags known hW origin width hreal x v n idx hwidth
      ⟨(x 0,v),hi _ (Nat.zero_le _),ha₀,hs⟩ hcell hx rfl hstep hflags hblank hknown hm hface
    exact ⟨c,true,hc,he⟩
  · have hn : ¬ B.outward (x n,v) := fun h => hs ((hsign n le_rfl).mp h)
    let a : B.In := ⟨(x n,v),hi n le_rfl,ha n le_rfl,hn⟩
    let s := B.arrivalPort.symm a
    have hstart : (B.arrivalPort s).val = (x n,v) := congrArg Subtype.val (B.arrivalPort.apply_symm_apply a)
    obtain ⟨c,hc,he⟩ := V.faceLeg_inward B flags known hW origin width hreal
      x v n idx hwidth s hcell hx hstart hstep hflags hblank hknown hm hface
    exact ⟨c,false,hc,he⟩

end LorentzMirror.Moments.CutVolume

namespace LorentzMirror.Moments.CutVolume.PhysicalCellMeans

open LorentzMirror.Retention
open LorentzMirror.Retention.ArrowGraph
open scoped Classical BigOperators

variable {d width : ℕ} [NeZero width] {V : CutVolume d}
    (B : BoxOrientation V.sites (∅ : Set (PhysicalBond d))) (hcut : ∀ b, V.cut b = false)
    {mark : Site d → Bool} (flags : ↥V.sites → Bool) (known : ↥V.sites → Port d → Option (Port d))
    (hW : Nonempty (B.ActiveCompletions flags known))
    (A : B.ActiveCompletions flags known) (J : B.InactiveCompletions flags known)
    {real : Finset (Site d)}
    (X : PhysicalCellMeans V (B.extendField (B.complete A.val J.val)) mark width real)

local notation "ω" => B.extendField (B.complete A.val J.val)
local notation "contacts" => B.physicalFaceContacts X.origin width
local notation "FEASIBLE" => B.physicalContactFeasible flags known hW
local notation "C" => B.physicalContactCompression flags known hW X.origin width

private theorem cell_outer_index_crosses (i : real) (L : X.Lines i) (side : Bool) (k : Fin width)
    (hk : if side then k.val+1=width else k.val=0) :
    BoxOrientation.faceCellIndex X.origin width (L.val.site (X.corner i) k) ≠
      BoxOrientation.faceCellIndex X.origin width
        (L.val.site (X.corner i) k + Port.displacement (L.val.axis,side)) := by
  have hb : 0 < (width : ℤ) := by exact_mod_cast NeZero.pos width
  have he := BoxOrientation.faceCellIndex_of_mem_cell X.origin i.val _ (NeZero.pos width)
    (L.val.site_mem_cell (X.corner i) k)
  intro h
  have heq := congrFun (h.symm.trans he) L.val.axis
  change (_ - X.origin L.val.axis) / (width : ℤ) = i.val L.val.axis at heq
  simp only [Pi.add_apply,CellLine.site,Function.update_self,PhysicalCellMeans.corner,
    scaledCellCorner,Port.displacement,ite_true] at heq
  obtain ⟨hlo,hhi⟩ := (Int.ediv_eq_iff_of_pos hb).mp heq
  cases side with
  | false =>
    have hk' : (k.val : ℤ) = 0 := by exact_mod_cast hk
    simp only [hk',Bool.false_eq_true,ite_false,add_zero] at hlo
    rw [mul_comm (i.val L.val.axis)] at hlo
    linarith
  | true =>
    have hk' : (k.val : ℤ)+1 = width := by exact_mod_cast hk
    simp only [ite_true] at hhi
    rw [mul_comm (i.val L.val.axis)] at hhi
    linarith

include hcut

/-- On any complete line of a retained cell, the actual face contact
is connected to the nearest marked endpoint being tested in the
cell-mean estimate. -/
theorem completeFaceLeg
    (hmark : ∀ i : ↥V.sites, flags i = mark i.val)
    (hknown : ∀ i v, v ∈ B.portMask i → known i v = none)
    (i : real) (L : X.Lines i) (side : Bool) :
    let k := outerMark L.val mark (X.marks_nonempty L) side
    ∃ (c : ↥contacts) (before : Bool),
      physicalBond (B.travel c.val) =
        physicalBond (L.val.site (X.corner i) (if side then ⟨width-1,(by have := NeZero.pos width; omega)⟩ else 0),
          (L.val.axis,side)) ∧
      (if before then (C).graph.tail (ContactCompression.arrive FEASIBLE c)
        else (C).graph.head (ContactCompression.depart FEASIBLE c)) =
          some (.inl (L.val.site (X.corner i) k)) := by
  intro k
  obtain ⟨idx,N,h₀,hN,hnext,hb⟩ := outerMark_boundaryInterval L.val mark (X.marks_nonempty L) side
  let x := fun j => L.val.site (X.corner i) (idx j)
  let v : Port d := (L.val.axis,side)
  have hM : mark (x 0) = true := by
    change mark (L.val.site (X.corner i) (idx 0)) = _
    rw [h₀]
    exact outerMark_isMarked L.val mark (X.marks_nonempty L) side
  have hstep (j : ℕ) (hj : j < N) : x (j+1) = x j + v.displacement := by
    have hs := hnext j hj
    cases side with
    | true => exact (L.val.succ_site (X.corner i) _ _ hs).symm
    | false =>
      change x (j+1) = x j + Port.displacement (L.val.axis,false)
      have he : x (j+1) + Port.displacement (L.val.axis,true) = x j := L.val.succ_site (X.corner i) _ _ hs
      rw [show Port.displacement (L.val.axis,false) = -Port.displacement (L.val.axis,true) from
        Port.displacement_opposite (L.val.axis,true),← he,add_neg_cancel_right]
  have ha : B.active (x 0,v) := by
    apply ((B.complete_activity_iff A.val J.val).mpr A.property.1 _
      (X.inside i (L.val.site_mem_cell _ _))).mpr
    have hh := V.report_active_of_cutVolume_active ω hcut
      (V.lineDart (X.inside i) L.val (idx 0) side) (L.property (idx 0) side)
    exact hh
  obtain ⟨c,before,hbond,hnear⟩ := V.faceLeg_run B flags known hW X.origin width A J
    x v N i.val (NeZero.pos width) (X.inside i) (fun j _ => L.val.site_mem_cell _ (idx j))
    hstep (by
      intro j hj hk
      rw [hmark]
      simpa only [show j-1+1 = j by omega] using hb (j-1) (by omega))
    (fun j hj => X.blank _ ((hmark j).symm.trans hj)) hknown (by rwa [hmark]) ha
    (X.cell_outer_index_crosses B flags known A J i L side (idx N) hN)
  have hk : idx N = (if side then ⟨width-1,(by have := NeZero.pos width; omega)⟩ else 0) := by
    cases side <;> apply Fin.ext <;> simp_all <;> omega
  refine ⟨c,before,?_,?_⟩
  · change physicalBond (B.travel c.val) = physicalBond (L.val.site (X.corner i) _,v)
    rw [← hk]
    exact hbond
  · change _ = some (Sum.inl (L.val.site (X.corner i) (outerMark L.val mark (X.marks_nonempty L) side)) : Site d ⊕ B.Label)
    rw [← h₀]
    exact hnear

end LorentzMirror.Moments.CutVolume.PhysicalCellMeans
