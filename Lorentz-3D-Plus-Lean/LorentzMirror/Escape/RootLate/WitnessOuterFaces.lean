import LorentzMirror.Escape.RootLate.WitnessTerminalLoad
import LorentzMirror.Escape.RootLate.ActualFaceExterior

namespace LorentzMirror.Moments.CutVolume

open LorentzMirror.Retention
open scoped Classical BigOperators

variable {d width : ℕ} [NeZero width]

/-- One port per line of an exterior face, including all lines. -/
abbrev OuterFacePort (width : ℕ) (a : Fin d) := {l : CellLine d width // l.axis = a}

theorem card_outerFacePort (a : Fin d) :
    Fintype.card (OuterFacePort width a) = width^(d-1) := by
  let E : OuterFacePort width a ≃ ({j : Fin d // j ≠ a} → Fin width) := by
    refine ⟨fun l j => l.val.base j.val, fun f => ⟨⟨a,fun j => if h : j ≠ a then f ⟨j,h⟩ else 0,
      by simp⟩,rfl⟩, ?_, ?_⟩
    · rintro ⟨⟨ax,l,h⟩,he⟩
      change ax = a at he
      subst ax
      have hl : (fun j => if h : j ≠ a then l j else 0) = l := by
        funext j
        by_cases hj : j = a
        · subst j
          simp [show l a = 0 from Fin.ext h]
        · simp [hj]
      exact Subtype.ext (CellLine.mk.injEq .. |>.mpr ⟨rfl,hl⟩)
    · intro f
      funext j
      exact dite_eq_left j.property
  rw [Fintype.card_congr E,Fintype.card_fun,Fintype.card_fin]
  have hc : Fintype.card {j : Fin d // j ≠ a} = d-1 := by
    calc
      _ = (Finset.univ.erase a).card := Fintype.card_of_finset' (p := {j : Fin d | j ≠ a}) (Finset.univ.erase a) (fun _ => by simp)
      _ = d-1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ a),Finset.card_univ,Fintype.card_fin]
  rw [hc]

/-- The outward dart on the real side of an exterior face. -/
def outerFaceDart (corner : Site d) {a : Fin d} (side : Bool)
    (port : OuterFacePort width a) : State d :=
  (port.val.site corner (if side then ⟨width-1,by have := NeZero.pos width; omega⟩ else 0),(a,side))

variable {region : Finset (Site d)} (B : BoxOrientation region (∅ : Set (PhysicalBond d)))

/-- An outer dart is represented by its actual original source or sink,
with no cut copies. -/
noncomputable def outerBondLabel (x : State d) (hx : x.1 ∈ region)
    (hout : (reverseState x).1 ∉ region) : B.Label :=
  let hnot : physicalBond x ∉ keptBonds region ∅ :=
    fun h => hout (physicalBond_mem_keptBonds.mp h).2.2
  if hs : B.outward x then .inl ⟨x,hx,B.terminal x hx hnot,hs⟩
  else .inr ⟨⟨x,hx,B.terminal x hx hnot,hs⟩,hnot⟩

theorem outerBondLabel_bond (x : State d) (hx : x.1 ∈ region)
    (hout : (reverseState x).1 ∉ region) :
    physicalBond (B.travel (outerBondLabel B x hx hout)) = physicalBond x := by
  by_cases hs : B.outward x <;> simp [outerBondLabel,hs,BoxOrientation.travel,physicalBond_reverseState]

theorem outerBondLabel_terminal (x : State d) (hx : x.1 ∈ region)
    (hout : (reverseState x).1 ∉ region) :
    B.graph.tail (outerBondLabel B x hx hout) = none ∨
      B.graph.head (outerBondLabel B x hx hout) = none := by
  by_cases hs : B.outward x <;> simp [outerBondLabel,hs,BoxOrientation.graph,hout]

/-- All ports of selected physical outer faces are genuine contacts.
Distinct real cells or distinct axes on one cell have distinct outer
bonds, with no dependence on the fair arrows. -/
noncomputable def witnessOuterContact {I : Type*} (origin : Site d)
    (corner : I → Site d) (axis : I → Fin d) (side : I → Bool)
    (hcell : ∀ i (a : OuterFacePort width (axis i)), (outerFaceDart (corner i) (side i) a).1 ∈ region)
    (hout : ∀ i (a : OuterFacePort width (axis i)), (reverseState (outerFaceDart (corner i) (side i) a)).1 ∉ region)
    (hdisj : ∀ i j, i ≠ j → Disjoint (cellSites (corner i) width) (cellSites (corner j) width)) :
    (Σ i, OuterFacePort width (axis i)) ↪ ↥(B.physicalFaceContacts origin width) := by
  let dart (a : Σ i, OuterFacePort width (axis i)) := outerFaceDart (corner a.1) (side a.1) a.2
  let get (a : Σ i, OuterFacePort width (axis i)) :=
    outerBondLabel B (dart a) (hcell a.1 a.2) (hout a.1 a.2)
  refine ⟨fun a => ⟨get a,B.mem_physicalFaceContacts_of_terminal origin width _
    (outerBondLabel_terminal B (dart a) (hcell a.1 a.2) (hout a.1 a.2))⟩,?_⟩
  rintro ⟨i,a⟩ ⟨j,c⟩ he
  have hb := (outerBondLabel_bond B (dart ⟨i,a⟩) (hcell i a) (hout i a)).symm.trans
    ((congrArg (fun q : ↥(B.physicalFaceContacts origin width) => physicalBond (B.travel q.val)) he).trans
      (outerBondLabel_bond B (dart ⟨j,c⟩) (hcell j c) (hout j c)))
  have hd : dart ⟨j,c⟩ = dart ⟨i,a⟩ := by
    rcases physicalBond_eq_iff.mp hb with hh | hh
    · exact hh
    · exact False.elim (hout i a ((congrArg Prod.fst hh) ▸ hcell j c))
  have hx := congrArg Prod.fst hd
  have hij : i = j := by
    by_contra hn
    have ha : (dart ⟨i,a⟩).1 ∈ cellSites (corner i) width := a.val.site_mem_cell _ _
    have hc : (dart ⟨j,c⟩).1 ∈ cellSites (corner j) width := c.val.site_mem_cell _ _
    exact Finset.disjoint_left.mp (hdisj i j hn) ha (hx ▸ hc)
  subst j
  exact congrArg (Sigma.mk i) (Subtype.ext
    (CellLine.eq_of_site_eq_of_axis_eq hx.symm (a.property.trans c.property.symm)))

theorem witnessOuterContact_bond {I : Type*} (origin : Site d)
    (corner : I → Site d) (axis : I → Fin d) (side : I → Bool)
    (hcell : ∀ i (a : OuterFacePort width (axis i)), (outerFaceDart (corner i) (side i) a).1 ∈ region)
    (hout : ∀ i (a : OuterFacePort width (axis i)), (reverseState (outerFaceDart (corner i) (side i) a)).1 ∉ region)
    (hdisj : ∀ i j, i ≠ j → Disjoint (cellSites (corner i) width) (cellSites (corner j) width))
    (a : Σ i, OuterFacePort width (axis i)) :
    physicalBond (B.travel (witnessOuterContact B origin corner axis side hcell hout hdisj a).val) =
      physicalBond (outerFaceDart (corner a.1) (side a.1) a.2) :=
  outerBondLabel_bond B _ (hcell a.1 a.2) (hout a.1 a.2)

theorem witnessOuterWeight_moments {I : Type*} [Fintype I] (axis : I → Fin d) :
    let N := (width:ℝ)^(d-1)
    (∑ _ : Σ i, OuterFacePort width (axis i), 1/N) = (Fintype.card I : ℝ) ∧
    (∑ _ : Σ i, OuterFacePort width (axis i), (1/N)^2) = (Fintype.card I : ℝ)/N := by
  intro N
  have hN : 0 < N := pow_pos (Nat.cast_pos.mpr (NeZero.pos width)) _
  constructor
  · rw [Fintype.sum_sigma]
    trans ∑ _ : I, (1:ℝ)
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,card_outerFacePort,Nat.cast_pow]
      change N*(1/N) = 1
      field_simp
    · simp
  · rw [Fintype.sum_sigma]
    trans ∑ _ : I, (1/N)
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,card_outerFacePort,Nat.cast_pow]
      change N*(1/N)^2 = 1/N
      field_simp
    · simp [div_eq_mul_inv]

theorem witnessOuterContact_terminal {I : Type*} (origin : Site d)
    (corner : I → Site d) (axis : I → Fin d) (side : I → Bool)
    (hcell : ∀ i (a : OuterFacePort width (axis i)), (outerFaceDart (corner i) (side i) a).1 ∈ region)
    (hout : ∀ i (a : OuterFacePort width (axis i)), (reverseState (outerFaceDart (corner i) (side i) a)).1 ∉ region)
    (hdisj : ∀ i j, i ≠ j → Disjoint (cellSites (corner i) width) (cellSites (corner j) width))
    (a : Σ i, OuterFacePort width (axis i)) :
    let l := (witnessOuterContact B origin corner axis side hcell hout hdisj a).val
    B.graph.tail l = none ∨ B.graph.head l = none :=
  outerBondLabel_terminal B _ (hcell a.1 a.2) (hout a.1 a.2)

variable (flags : ↥region → Bool) (known : ↥region → Port d → Option (Port d))
    (hW : Nonempty (B.ActiveCompletions flags known))

open ArrowGraph

/-- One unit on each artificial-partner face, spread across all
of its actual grounded ports, has dual coefficient `s / B^(d-1)`. -/
theorem witnessOuterContact_dual {I : Type*} [Fintype I] (origin : Site d)
    (corner : I → Site d) (axis : I → Fin d) (side : I → Bool)
    (hcell : ∀ i (a : OuterFacePort width (axis i)), (outerFaceDart (corner i) (side i) a).1 ∈ region)
    (hout : ∀ i (a : OuterFacePort width (axis i)), (reverseState (outerFaceDart (corner i) (side i) a)).1 ∉ region)
    (hdisj : ∀ i j, i ≠ j → Disjoint (cellSites (corner i) width) (cellSites (corner j) width))
    (u : (B.physicalContactCompression flags known hW origin width).graph.OccupiedSite → ℝ) :
    let port := witnessOuterContact B origin corner axis side hcell hout hdisj
    let N := (width : ℝ)^(d-1)
    (∑ a, (1/N) * u (B.physicalContactSite flags known hW origin width (port a)))^2 ≤
      ((Fintype.card I : ℝ)/N) *
        (B.physicalContactCompression flags known hW origin width).graph.supportGraph.edgeEnergy u := by
  intro port N
  have hsum := (witnessOuterWeight_moments (width := width) axis).2
  have h := B.graph.terminalContact_dual (B.physicalContactFeasible flags known hW) port
    (witnessOuterContact_terminal B origin corner axis side hcell hout hdisj)
    (fun _ => 1/N) u
  rwa [hsum] at h

end LorentzMirror.Moments.CutVolume
