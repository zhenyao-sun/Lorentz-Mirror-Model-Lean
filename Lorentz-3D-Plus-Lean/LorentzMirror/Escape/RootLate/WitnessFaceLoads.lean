import LorentzMirror.Escape.RootLate.ActualFaceObservation

namespace LorentzMirror.Moments.CutVolume.PhysicalCellMeans

open LorentzMirror.Retention
open scoped Classical BigOperators

variable {d width : ℕ} [NeZero width] {V : CutVolume d}
    (B : BoxOrientation V.sites (∅ : Set (PhysicalBond d))) (hcut : ∀ e, V.cut e = false)
    {mark : Site d → Bool} (flags : ↥V.sites → Bool) (known : ↥V.sites → Port d → Option (Port d))
    (hW : Nonempty (B.ActiveCompletions flags known))
    (A : B.ActiveCompletions flags known) (J : B.InactiveCompletions flags known)
    {real : Finset (Site d)}
    (X : PhysicalCellMeans V (B.extendField (B.complete A.val J.val)) mark width real)
    (hmark : ∀ i : ↥V.sites, flags i = mark i.val)
    (hknown : ∀ i v, v ∈ B.portMask i → known i v = none)

variable {I : Type*} (owner : I ↪ real) (axis : I → Fin d) (side : I → Bool)

local notation "contacts" => B.physicalFaceContacts X.origin width
local notation "Ports" => (Σ i, X.CompleteFace (owner i) (axis i))
local notation "C" => B.physicalContactCompression flags known hW X.origin width

/-- Facing good-to-bad faces have disjoint physical bonds even when the
chosen sides vary. A reversed collision would put a good owner in a bad cell. -/
noncomputable def witnessFaceContact
    (hbad : ∀ i, GridLink.head ((owner i).val,(axis i,side i)) ∉ real) :
    Ports ↪ ↥contacts := by
  refine ⟨fun a => X.completeFaceContact B hcut flags known hW A J hmark hknown a.2 (side a.1),?_⟩
  rintro ⟨i,a⟩ ⟨j,c⟩ he
  have hb := (X.completeFaceContact_bond B hcut flags known hW A J hmark hknown a (side i)).symm.trans
    ((congrArg (fun q : ↥contacts => physicalBond (B.travel q.val)) he).trans
      (X.completeFaceContact_bond B hcut flags known hW A J hmark hknown c (side j)))
  let off (s : Bool) : Fin width := if s then ⟨width-1,by have := NeZero.pos width; omega⟩ else 0
  have hi : (X.faceDart a (side i)).1 ∈ cellSites (X.corner (owner i)) width :=
    a.val.val.site_mem_cell _ (off (side i))
  have hj : (X.faceDart c (side j)).1 ∈ cellSites (X.corner (owner j)) width :=
    c.val.val.site_mem_cell _ (off (side j))
  rcases physicalBond_eq_iff.mp hb with hh | hh
  · have hx := congrArg Prod.fst hh
    have heq : i = j := by
      apply owner.injective
      apply Subtype.ext
      by_contra hn
      exact (Finset.disjoint_left.mp (scaledCellCorner_disjoint X.origin (NeZero.pos width) hn))
        hi (hx ▸ hj)
    subst j
    exact congrArg (Sigma.mk i) (Subtype.ext (Subtype.ext
      (CellLine.eq_of_site_eq_of_axis_eq hx.symm (a.val.property.trans c.val.property.symm))))
  · have hn : (owner j).val ≠ GridLink.head ((owner i).val,(axis i,side i)) :=
      fun h => hbad i (h ▸ (owner j).property)
    have harr := completeFace_arrival_mem_neighbor B flags known A J X a (side i)
    exact False.elim ((Finset.disjoint_left.mp (scaledCellCorner_disjoint X.origin
      (NeZero.pos width) hn)) hj ((congrArg Prod.fst hh).symm ▸ harr))

/-- Each selected port touches the actual adjacent bad cell,
independently of the orientation of the fair physical arrow. -/
theorem witnessFaceContact_touches_neighbor
    (hbad : ∀ i, GridLink.head ((owner i).val,(axis i,side i)) ∉ real) (a : Ports) :
    let x := B.travel ((witnessFaceContact B hcut flags known hW A J X hmark hknown owner axis side hbad) a).val
    let cell := cellSites (scaledCellCorner X.origin width
      (GridLink.head ((owner a.1).val,(axis a.1,side a.1)))) width
    x.1 ∈ cell ∨ (reverseState x).1 ∈ cell := by
  intro x cell
  have hb : physicalBond x = physicalBond (X.faceDart a.2 (side a.1)) :=
    X.completeFaceContact_bond B hcut flags known hW A J hmark hknown a.2 (side a.1)
  have hn : (reverseState (X.faceDart a.2 (side a.1))).1 ∈ cell :=
    completeFace_arrival_mem_neighbor B flags known A J X a.2 (side a.1)
  rcases physicalBond_eq_iff.mp hb with he | he
  · exact Or.inr (he ▸ hn)
  · have hx := congrArg reverseState he
    rw [reverseState_reverseState] at hx
    exact Or.inl (hx ▸ hn)

/-- A selected good-to-bad face inside the original box contributes
an interior arrow with both original endpoints present. -/
theorem witnessFaceContact_interior
    (hbad : ∀ i, GridLink.head ((owner i).val,(axis i,side i)) ∉ real) (a : Ports)
    (hcell : cellSites (scaledCellCorner X.origin width
      (GridLink.head ((owner a.1).val,(axis a.1,side a.1)))) width ⊆ V.sites) :
    let z := ((witnessFaceContact B hcut flags known hW A J X hmark hknown owner axis side hbad) a).val
    B.graph.tail z ≠ none ∧ B.graph.head z ≠ none := by
  intro z
  have hn := hcell (completeFace_arrival_mem_neighbor B flags known A J X a.2 (side a.1))
  have hk : physicalBond (B.travel z) ∈ keptBonds V.sites ∅ := by
    have hb : physicalBond (B.travel z) = physicalBond (X.faceDart a.2 (side a.1)) :=
      X.completeFaceContact_bond B hcut flags known hW A J hmark hknown a.2 (side a.1)
    rw [hb]
    exact physicalBond_mem_keptBonds.mpr
      ⟨Set.notMem_empty _,X.inside (owner a.1) (a.2.val.val.site_mem_cell _ _),hn⟩
  exact ⟨B.reportTail_ne_none_of_travel_kept z hk,B.reportHead_ne_none_of_travel_kept z hk⟩

/-- Unit load on each selected face, split equally among its complete ports. -/
noncomputable def witnessFaceWeight (a : Ports) : ℝ :=
  1 / (Fintype.card (X.CompleteFace (owner a.1) (axis a.1)) : ℝ)

theorem witnessFaceWeight_nonneg (a : Ports) : 0 ≤ witnessFaceWeight B flags known A J X owner axis a := by
  unfold witnessFaceWeight
  positivity

theorem witnessFaceWeight_sum [Fintype I]
    (hports : ∀ i, 0 < Fintype.card (X.CompleteFace (owner i) (axis i))) :
    ∑ a : Ports, witnessFaceWeight B flags known A J X owner axis a = (Fintype.card I : ℝ) := by
  rw [Fintype.sum_sigma]
  trans ∑ _ : I, (1:ℝ)
  · apply Finset.sum_congr rfl
    intro i _
    change (∑ _ : X.CompleteFace (owner i) (axis i),
      (1:ℝ) / (Fintype.card (X.CompleteFace (owner i) (axis i)) : ℝ)) = 1
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [mul_comm, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (hports i).ne')]
  · simp

/-- Exact pairing with the actual load on the subdivided report. -/
theorem witnessFaceWeight_pairing [Fintype I]
    (hbad : ∀ i, GridLink.head ((owner i).val,(axis i,side i)) ∉ real)
    (u : (C).graph.OccupiedSite → ℝ) :
    (∑ a : Ports, witnessFaceWeight B flags known A J X owner axis a *
      u (B.physicalContactSite flags known hW X.origin width
        (witnessFaceContact B hcut flags known hW A J X hmark hknown owner axis side hbad a))) =
      ∑ i, X.completeFaceAverage B hcut flags known hW A J hmark hknown
        (owner i) (axis i) (side i) u := by
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  unfold completeFaceAverage
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a _
  let N : ℝ := Fintype.card (X.CompleteFace (owner i) (axis i))
  let q := u (B.physicalContactSite flags known hW X.origin width
    (X.completeFaceContact B hcut flags known hW A J hmark hknown a (side i)))
  change (1/N)*q = q/N
  ring

/-- All mixed-side witness tests share one error budget. -/
theorem witnessFaceAverage_error [Fintype I]
    (hbad : ∀ i, GridLink.head ((owner i).val,(axis i,side i)) ∉ real)
    (K M h α β : ℝ) (hK : 0 < K) (hM : 1 ≤ M) (hmarks : (X.maxMarks : ℝ)+1 ≤ M)
    (hα : 0 < α) (hβ : 0 < β) (hh : α*M ≤ h) (hwidth : β*(width : ℝ)^(d-1) ≤ K)
    (hports : ∀ i, K ≤ (Fintype.card (X.CompleteFace (owner i) (axis i)) : ℝ))
    (expand : X.Expands h) (u : (C).graph.OccupiedSite → ℝ) :
    let D := (8*(100+1280*(d:ℝ)^2/α^2)/β) * (M/(width:ℝ)^(d-1))
    (∑ i, (X.completeFaceAverage B hcut flags known hW A J hmark hknown (owner i) (axis i) (side i) u -
      X.refinedMean B flags known hW A J u (owner i))^2) ≤ D * (C).graph.supportGraph.edgeEnergy u := by
  let tag : Ports ↪ Σ i, X.Lines i := by
    refine ⟨fun a => ⟨owner a.1,X.faceLine a.2⟩,?_⟩
    rintro ⟨i,a⟩ ⟨j,c⟩ h
    have he : i = j := owner.injective (congrArg Sigma.fst h)
    subst j
    have hl : (X.faceLine a).val = (X.faceLine c).val :=
      congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
    exact congrArg (Sigma.mk i) (Subtype.ext (Subtype.ext hl))
  let port := witnessFaceContact B hcut flags known hW A J X hmark hknown owner axis side hbad
  have hp (a : Ports) : physicalBond (B.travel (port a).val) =
      physicalBond ((tag a).2.val.site (X.corner (tag a).1)
        (if side a.1 then ⟨width-1,(by have := NeZero.pos width; omega)⟩ else 0),
          ((tag a).2.val.axis,side a.1)) := by
    change physicalBond (B.travel (port a).val) =
      physicalBond ((X.faceLine a.2).val.site (X.corner (owner a.1)) _,
        ((X.faceLine a.2).val.axis,side a.1))
    rw [show (X.faceLine a.2).val.axis = axis a.1 from a.2.val.property]
    exact X.completeFaceContact_bond B hcut flags known hW A J hmark hknown a.2 (side a.1)
  exact X.normalized_refined_face_error B hcut flags known hW A J hmark hknown owner tag
    (fun _ => rfl) (fun a => side a.1) port hp K M h α β hK hM hmarks hα hβ hh hwidth
    hports expand u

end LorentzMirror.Moments.CutVolume.PhysicalCellMeans
