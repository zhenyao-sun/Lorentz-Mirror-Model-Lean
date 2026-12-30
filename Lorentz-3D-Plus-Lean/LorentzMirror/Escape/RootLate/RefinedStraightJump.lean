import LorentzMirror.Escape.RootLate.RefinedJumpEndpoints
import LorentzMirror.Escape.RootLate.PhysicalStraightReport
import Mathlib.Data.List.FinRange

namespace LorentzMirror.Moments.CutVolume

open LorentzMirror.Retention
open scoped Classical

variable {d : ℕ} {V : CutVolume d} (B : BoxOrientation V.sites (∅ : Set (PhysicalBond d)))
    (hcut : ∀ b, V.cut b = false) (flags : ↥V.sites → Bool)
    (known : ↥V.sites → Port d → Option (Port d))
    (hW : Nonempty (B.ActiveCompletions flags known)) (origin : Site d) (width : ℕ)

private theorem startDart_of_kept (a : B.Label)
    (hk : physicalBond (B.travel a) ∈ keptBonds V.sites ∅) :
    V.reportArrowStartDart B hcut a =
      .inl (⟨(B.travel a).1,(physicalBond_mem_keptBonds.mp hk).2.1⟩,(B.travel a).2) := by
  cases a with
  | inl a => rfl
  | inr a => exact False.elim ((B.reportTail_ne_none_of_travel_kept (.inr a) hk) rfl)

private theorem endDart_of_kept (a : B.Label)
    (hk : physicalBond (B.travel a) ∈ keptBonds V.sites ∅) :
    V.reportArrowEndDart B hcut a =
      .inl (⟨(reverseState (B.travel a)).1,(physicalBond_mem_keptBonds.mp hk).2.2⟩,
        (reverseState (B.travel a)).2) := by
  cases a with
  | inl a =>
    change physicalBond a.val ∈ keptBonds V.sites ∅ at hk
    simp only [reportArrowEndDart,dite_eq_left hk]
    rfl
  | inr a => exact False.elim ((B.reportTail_ne_none_of_travel_kept (.inr a) hk) rfl)

variable {ω : Environment d} {core : Finset (Site d)}

/-- A consecutive marked interval crossing at most one cell face is
paid by its exact refined route or contact legs once read in its actual orientation.
Blank intermediate sites are read from the literal finite report. -/
theorem refinedPaidJump_of_oriented_marked_run {P : B.graph.DirectedAssignment}
    (hP : B.Realizes ω P) (e : V.Jump ω core) (flip : Bool)
    (x : ℕ → Site d) (v : Port d) (s : B.Label) (n : ℕ)
    (hinside : ∀ j ≤ n+1, x j ∈ V.sites)
    (hcross : ∀ j k, j ≤ n → k ≤ n →
      BoxOrientation.faceCellIndex origin width (x j) ≠ BoxOrientation.faceCellIndex origin width (x (j+1)) →
      BoxOrientation.faceCellIndex origin width (x k) ≠ BoxOrientation.faceCellIndex origin width (x (k+1)) →
      j = k)
    (hstart : B.travel s = (x 0,v))
    (hstep : ∀ j ≤ n, x (j+1) = x j + v.displacement)
    (hflags : ∀ j (hj : 0 < j) (hk : j ≤ n), flags ⟨x j,hinside j (by omega)⟩ = false)
    (hblank : ∀ i : V.sites, flags i = false → ω i.val = Matching.straight d)
    (hknown : ∀ i v, v ∈ B.portMask i → known i v = none)
    (hm₁ : flags ⟨x 0,hinside 0 (Nat.zero_le _)⟩ = true)
    (hm₂ : flags ⟨x (n+1),hinside _ le_rfl⟩ = true)
    (hd₁ : (if flip then V.reverseJump ω core e else e).val.val =
      .inl (⟨x 0,hinside 0 (Nat.zero_le _)⟩,v))
    (hd₂ : (if flip then e else V.reverseJump ω core e).val.val =
      .inl (⟨x (n+1),hinside _ le_rfl⟩,v.opposite)) :
    V.RefinedPaidJump B hcut flags known hW origin width e := by
  have hkeep (j : ℕ) (hj : j ≤ n) : physicalBond (x j,v) ∈ keptBonds V.sites ∅ := by
    refine physicalBond_mem_keptBonds.mpr ⟨Set.notMem_empty _,hinside j (by omega),?_⟩
    change x j + v.displacement ∈ V.sites
    rw [← hstep _ hj]
    exact hinside _ (by omega)
  have hks : physicalBond (B.travel s) ∈ keptBonds V.sites ∅ := hstart ▸ hkeep 0 (Nat.zero_le _)
  obtain ⟨a,ha,ht,hc⟩ := B.straight_physical_report_trace flags known hP x v s n hstart
    (fun j hj => hstep j hj.le) (fun j _ hj => hkeep j hj.le)
    (Or.inr (B.reportHead_ne_none_of_travel_kept s hks))
    (fun j _ hj => hinside j (by omega)) hflags hblank
  let z := a (Fin.last n)
  have htz : B.travel z = (x n,v) := ht (Fin.last n)
  have hkz : physicalBond (B.travel z) ∈ keptBonds V.sites ∅ := htz ▸ hkeep n le_rfl
  let depart : B.graph.Departure := ⟨s,B.reportTail_ne_none_of_travel_kept s hks⟩
  let arrive : B.graph.Arrival := ⟨z,B.reportHead_ne_none_of_travel_kept z hkz⟩
  have hs : B.graph.IsReportStart (B.physicalReports flags known) s := by
    apply B.marked_departure_isReportStart flags known hknown depart
    have he : (B.departurePort depart).val.1 = x 0 :=
      congrArg Prod.fst ((B.departure_travel depart).trans hstart)
    have h : (⟨(B.departurePort depart).val.1,(B.departurePort depart).property.1⟩ : ↥V.sites) =
        ⟨x 0,hinside 0 (Nat.zero_le _)⟩ := Subtype.ext he
    rw [h]
    exact hm₁
  have he : B.graph.IsReportEnd (B.physicalReports flags known) z := by
    apply B.marked_arrival_isReportEnd flags known hknown arrive
    have ht' : (B.arrivalPort arrive).val.1 = x (n+1) := by
      rw [B.arrival_reverse_travel]
      change (reverseState (B.travel z)).1 = _
      rw [htz]
      exact (hstep _ le_rfl).symm
    have h : (⟨(B.arrivalPort arrive).val.1,(B.arrivalPort arrive).property.1⟩ : ↥V.sites) =
        ⟨x (n+1),hinside _ le_rfl⟩ := Subtype.ext ht'
    rw [h]
    exact hm₂
  have hnormal (k : ℕ) (hk : k ≤ n+1) :
      x k v.1 = x 0 v.1 + (k : ℤ) * v.displacement v.1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [hstep k (by omega),Pi.add_apply,ih (by omega),Nat.cast_succ,add_mul,one_mul,add_assoc]
  have hdv : v.displacement v.1 ≠ 0 := by
    obtain ⟨_,side⟩ := v
    cases side <;> simp [Port.displacement]
  have hinj : Function.Injective a := by
    intro i j hij
    have he : x i.val v.1 = x j.val v.1 := congrArg (fun t : B.Label => (B.travel t).1 v.1) hij
      |> fun he => by simpa only [ht] using he
    rw [hnormal i.val (by omega),hnormal j.val (by omega)] at he
    have h := mul_right_cancel₀ hdv (add_left_cancel he)
    exact Fin.ext (Int.ofNat.inj h)
  have hn : (List.ofFn a).Nodup := by
    rw [List.ofFn_eq_map]
    exact (List.nodup_finRange _).map hinj
  have hwhen (k : Fin (n+1)) (hk : a k ∈ B.physicalFaceContacts origin width) :
      BoxOrientation.faceCellIndex origin width (x k.val) ≠
      BoxOrientation.faceCellIndex origin width (x (k.val+1)) := by
    have hk' : physicalBond (B.travel (a k)) ∈ keptBonds V.sites ∅ :=
      ht k ▸ hkeep _ (Nat.le_of_lt_succ k.isLt)
    change a k ∈ Finset.univ.filter _ at hk
    rcases (Finset.mem_filter.mp hk).2 with h | h | h
    · exact False.elim (B.reportTail_ne_none_of_travel_kept _ hk' h)
    · exact False.elim (B.reportHead_ne_none_of_travel_kept _ hk' h)
    · rw [ht] at h
      change BoxOrientation.faceCellIndex origin width (x k.val) ≠
        BoxOrientation.faceCellIndex origin width (x k.val + v.displacement) at h
      rwa [← hstep _ (Nat.le_of_lt_succ k.isLt)] at h
  refine V.refinedPaidJump_of_trace B hcut flags known hW origin width e flip
    (List.ofFn a) s z ?_ ?_ hn ?_ hc hs he ?_ ?_
  · rw [List.ofFn_succ]
    exact congrArg some ha
  · rw [List.ofFn_succ_last]
    exact List.getLast?_eq_some_iff.mpr ⟨_,rfl⟩
  · intro t htm r hrm ht' hr'
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp htm
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hrm
    exact congrArg a (Fin.ext (hcross j.val k.val (Nat.le_of_lt_succ j.isLt)
      (Nat.le_of_lt_succ k.isLt) (hwhen j ht') (hwhen k hr')))
  · rw [hd₁,V.startDart_of_kept B hcut s hks]
    exact congrArg Sum.inl (Prod.ext (Subtype.ext (congrArg Prod.fst hstart)) (congrArg (fun q : State d => q.2) hstart))
  · rw [hd₂,V.endDart_of_kept B hcut z hkz]
    have hrev : reverseState (B.travel z) = (x (n+1),v.opposite) := by
      rw [htz]
      exact Prod.ext (hstep _ le_rfl).symm rfl
    exact congrArg Sum.inl (Prod.ext (Subtype.ext (congrArg Prod.fst hrev)) (congrArg (fun q : State d => q.2) hrev))

/-- A marked-to-mark interval with at most one retained face crossing is paid in the
orientation supplied by the actual completed fair assignment. -/
theorem refinedPaidJump_of_marked_run
    (A : B.ActiveCompletions flags known) (J : B.InactiveCompletions flags known)
    (e : V.Jump (B.extendField (B.complete A.val J.val)) core)
    (x : ℕ → Site d) (v : Port d) (n : ℕ)
    (hinside : ∀ j ≤ n+1, x j ∈ V.sites)
    (hcross : ∀ j k, j ≤ n → k ≤ n →
      BoxOrientation.faceCellIndex origin width (x j) ≠ BoxOrientation.faceCellIndex origin width (x (j+1)) →
      BoxOrientation.faceCellIndex origin width (x k) ≠ BoxOrientation.faceCellIndex origin width (x (k+1)) →
      j = k)
    (hstep : ∀ j ≤ n, x (j+1) = x j + v.displacement)
    (hflags : ∀ j (hj : 0 < j) (hk : j ≤ n), flags ⟨x j,hinside j (by omega)⟩ = false)
    (hblank : ∀ i : V.sites, flags i = false → (B.extendField (B.complete A.val J.val)) i.val =
      Matching.straight d)
    (hknown : ∀ i v, v ∈ B.portMask i → known i v = none)
    (hm₁ : flags ⟨x 0,hinside 0 (Nat.zero_le _)⟩ = true)
    (hm₂ : flags ⟨x (n+1),hinside _ le_rfl⟩ = true)
    (hd₁ : e.val.val = .inl (⟨x 0,hinside 0 (Nat.zero_le _)⟩,v))
    (hd₂ : (V.reverseJump _ core e).val.val = .inl (⟨x (n+1),hinside _ le_rfl⟩,v.opposite)) :
    V.RefinedPaidJump B hcut flags known hW origin width e := by
  let m := B.complete A.val J.val
  let ω := B.extendField m
  have hr := B.complete_realizes A.val J.val
  have hd := B.complete_respectsDirection A.val J.val
  have hins (j : ℕ) (hj : j ≤ n+1) : x j ∈ V.sites := hinside j hj
  have hkeep (j : ℕ) (hj : j ≤ n) : physicalBond (x j,v) ∈ keptBonds V.sites ∅ := by
    refine physicalBond_mem_keptBonds.mpr ⟨Set.notMem_empty _,hins j (by omega),?_⟩
    change x j + v.displacement ∈ V.sites
    rw [← hstep j hj]
    exact hins (j+1) (by omega)
  have hmask := (B.complete_activity_iff A.val J.val).mpr A.property.1
  have hstepω (j : ℕ) (hj : j < n) : step ω (x j,v) = (x (j+1),v) := by
    change (x j + v.displacement, ω (x j + v.displacement) v.opposite) = _
    rw [← hstep j hj.le]
    have hb : ω (x (j+1)) = Matching.straight d :=
      hblank ⟨_,hins (j+1) (by omega)⟩ (hflags _ (by omega) hj)
    rw [hb]
    exact Prod.ext rfl (Port.opposite_opposite v)
  have ha₀ : B.active (x 0,v) := by
    apply (hmask _ (hins _ (by omega))).mpr
    have h : V.Active ω e.val.val := e.val.property
    rw [hd₁] at h
    exact V.report_active_of_cutVolume_active ω hcut _ h
  have ha (j : ℕ) (hj : j ≤ n) : B.active (x j,v) := by
    induction j with
    | zero => exact ha₀
    | succ j ih =>
      apply (hmask _ (hins _ (by omega))).mpr
      rw [← hstepω j hj,active_step_iff ω (keptBonds_finite _ _)]
      exact (hmask _ (hins _ (by omega))).mp (ih (by omega))
  have hsign (j : ℕ) (hj : j ≤ n) : B.outward (x j,v) ↔ B.outward (x 0,v) := by
    induction j with
    | zero => exact Iff.rfl
    | succ j ih =>
      rw [← hstepω j hj]
      exact (B.outward_step_iff_of_realized_direction m hd _ (hkeep j (by omega))
        (ha j (by omega))).trans (ih (by omega))
  by_cases hsign₀ : B.outward (x 0,v)
  · let s : B.Label := .inl ⟨(x 0,v),hins _ (by omega),ha₀,hsign₀⟩
    exact V.refinedPaidJump_of_oriented_marked_run B hcut flags known hW origin width hr e false
      x v s n hinside hcross rfl hstep hflags hblank hknown hm₁ hm₂ hd₁ hd₂
  · have hrev : reverseState (x n,v) = (x (n+1),v.opposite) :=
      Prod.ext (hstep n le_rfl).symm rfl
    have ha' : B.active (x (n+1),v.opposite) :=
      hrev ▸ (B.active_bond _ (hkeep n le_rfl)).mpr (ha n le_rfl)
    have ho' : B.outward (x (n+1),v.opposite) :=
      hrev ▸ (B.flip _ (hkeep n le_rfl) (ha n le_rfl)).mpr (fun h => hsign₀ ((hsign n le_rfl).mp h))
    let s : B.Label := .inl ⟨(x (n+1),v.opposite),hins _ le_rfl,ha',ho'⟩
    let y := fun j : ℕ => x (n+1-j)
    have hrevstep (j : ℕ) (hj : j ≤ n) : y (j+1) = y j + v.opposite.displacement := by
      dsimp only [y]
      rw [show n+1-(j+1) = n-j by omega, show n+1-j = (n-j)+1 by omega,
        hstep (n-j) (Nat.sub_le _ _),Port.displacement_opposite,add_neg_cancel_right]
    have hrevflags (j : ℕ) (hj : 0 < j) (hk : j ≤ n) :
        flags ⟨y j,hins (n+1-j) (Nat.sub_le _ _)⟩ = false :=
      hflags (n+1-j) (by omega) (by omega)
    have hrevCross (j k : ℕ) (hj : j ≤ n) (hk : k ≤ n)
        (h₁ : BoxOrientation.faceCellIndex origin width (y j) ≠
          BoxOrientation.faceCellIndex origin width (y (j+1)))
        (h₂ : BoxOrientation.faceCellIndex origin width (y k) ≠
          BoxOrientation.faceCellIndex origin width (y (k+1))) : j = k := by
      have hpos (i : ℕ) (hi : i ≤ n) :
          y i = x ((n-i)+1) ∧ y (i+1) = x (n-i) := by
        dsimp only [y]
        rw [show n+1-i = (n-i)+1 by omega,show n+1-(i+1) = n-i by omega]
        exact ⟨rfl,rfl⟩
      rw [(hpos j hj).1,(hpos j hj).2] at h₁
      rw [(hpos k hk).1,(hpos k hk).2] at h₂
      have hh := hcross (n-j) (n-k) (Nat.sub_le _ _) (Nat.sub_le _ _) h₁.symm h₂.symm
      omega
    exact V.refinedPaidJump_of_oriented_marked_run B hcut flags known hW origin width hr e true
      y v.opposite s n (fun _ _ => hins _ (Nat.sub_le _ _)) hrevCross rfl
      hrevstep hrevflags hblank hknown
      (by simpa only [y,Nat.sub_zero] using hm₂)
      (by simpa only [y,Nat.sub_self] using hm₁)
      (by simpa only [ite_true,y,Nat.sub_zero] using hd₂)
      (by simpa only [ite_true,y,Nat.sub_self,Port.opposite_opposite] using hd₁)

/-- A marked-to-mark interval in one retained cell is paid in the
orientation supplied by the actual completed fair assignment. -/
theorem refinedPaidJump_of_cell_interval
    (A : B.ActiveCompletions flags known) (J : B.InactiveCompletions flags known)
    (e : V.Jump (B.extendField (B.complete A.val J.val)) core)
    (x : ℕ → Site d) (v : Port d) (n : ℕ) (idx : Site d) (hwidth : 0 < width)
    (hcoords : ∀ j ≤ n+1, x j ∈ cellSites (scaledCellCorner origin width idx) width)
    (hcell : cellSites (scaledCellCorner origin width idx) width ⊆ V.sites)
    (hstep : ∀ j ≤ n, x (j+1) = x j + v.displacement)
    (hflags : ∀ j (hj : 0 < j) (hk : j ≤ n), flags ⟨x j,hcell (hcoords j (by omega))⟩ = false)
    (hblank : ∀ i : V.sites, flags i = false → (B.extendField (B.complete A.val J.val)) i.val =
      Matching.straight d)
    (hknown : ∀ i v, v ∈ B.portMask i → known i v = none)
    (hm₁ : flags ⟨x 0,hcell (hcoords 0 (Nat.zero_le _))⟩ = true)
    (hm₂ : flags ⟨x (n+1),hcell (hcoords _ le_rfl)⟩ = true)
    (hd₁ : e.val.val = .inl (⟨x 0,hcell (hcoords 0 (Nat.zero_le _))⟩,v))
    (hd₂ : (V.reverseJump _ core e).val.val = .inl (⟨x (n+1),hcell (hcoords _ le_rfl)⟩,v.opposite)) :
    V.RefinedPaidJump B hcut flags known hW origin width e := by
  refine V.refinedPaidJump_of_marked_run B hcut flags known hW origin width A J e x v n
    (fun j hj => hcell (hcoords j hj)) ?_ hstep hflags hblank hknown hm₁ hm₂ hd₁ hd₂
  intro j k hj _ hc _
  exact False.elim (hc ((BoxOrientation.faceCellIndex_of_mem_cell origin idx _ hwidth
    (hcoords j (by omega))).trans
      (BoxOrientation.faceCellIndex_of_mem_cell origin idx _ hwidth (hcoords (j+1) (by omega))).symm))

end LorentzMirror.Moments.CutVolume
