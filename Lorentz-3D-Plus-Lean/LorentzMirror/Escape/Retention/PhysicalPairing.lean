import LorentzMirror.Escape.Retention.PhysicalAssignments
import LorentzMirror.Escape.Retention.MatchingPartition

namespace LorentzMirror.Retention.BoxOrientation

open scoped Classical

variable {d : ℕ} {region : Finset (Site d)} {cuts : Set (PhysicalBond d)}
  (B : BoxOrientation region cuts)

/-- Active ports at a given site of the finite box. -/
abbrev portMask (i : (↑region : Set (Site d))) : Set (Port d) :=
  {v | B.active (i.val,v)}

variable {B} (L : B.LocalPairing)

private theorem inv_atSite (o : B.Out) : (L.pair.symm o).val.1 = o.val.1 := by
  have h := L.atSite (L.pair.symm o)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

private def outPort (i : (↑region : Set (Site d))) (v : B.portMask i)
    (h : B.outward (i.val,v.val)) : B.Out := ⟨(i.val,v.val),i.property,v.property,h⟩

private def inPort (i : (↑region : Set (Site d))) (v : B.portMask i)
    (h : ¬ B.outward (i.val,v.val)) : B.In := ⟨(i.val,v.val),i.property,v.property,h⟩

private noncomputable def outgoingMate (i : (↑region : Set (Site d))) (v : B.portMask i)
    (hv : ¬ B.outward (i.val,v.val)) : B.portMask i :=
  let o := L.pair (inPort i v hv)
  ⟨o.val.2, by
    have h : o.val.1 = i.val := L.atSite (inPort i v hv)
    change B.active (i.val,o.val.2)
    rw [← h, Prod.mk.eta]
    exact o.property.2.1⟩

private noncomputable def incomingMate (i : (↑region : Set (Site d))) (v : B.portMask i)
    (hv : B.outward (i.val,v.val)) : B.portMask i :=
  let a := L.pair.symm (outPort i v hv)
  ⟨a.val.2, by
    have h : a.val.1 = i.val := inv_atSite L (outPort i v hv)
    change B.active (i.val,a.val.2)
    rw [← h, Prod.mk.eta]
    exact a.property.2.1⟩

private theorem outgoingMate_eq (i : (↑region : Set (Site d))) (v : B.portMask i)
    (hv : ¬ B.outward (i.val,v.val)) :
    (i.val,(outgoingMate L i v hv).val) = (L.pair (inPort i v hv)).val :=
  Prod.ext (L.atSite (inPort i v hv)).symm rfl

private theorem incomingMate_eq (i : (↑region : Set (Site d))) (v : B.portMask i)
    (hv : B.outward (i.val,v.val)) :
    (i.val,(incomingMate L i v hv).val) = (L.pair.symm (outPort i v hv)).val :=
  Prod.ext (inv_atSite L (outPort i v hv)).symm rfl

private noncomputable def mate (i : (↑region : Set (Site d))) (v : B.portMask i) : B.portMask i :=
  if h : B.outward (i.val,v.val) then incomingMate L i v h else outgoingMate L i v h

private theorem mate_outward_iff (i : (↑region : Set (Site d))) (v : B.portMask i) :
    B.outward (i.val,(mate L i v).val) ↔ ¬ B.outward (i.val,v.val) := by
  unfold mate
  split
  · rename_i hv
    rw [incomingMate_eq]
    exact iff_of_false (L.pair.symm (outPort i v hv)).property.2.2 (not_not_intro hv)
  · rename_i hv
    rw [outgoingMate_eq]
    exact iff_of_true (L.pair (inPort i v hv)).property.2.2 hv

namespace LocalPairing
/-- The active part of the actual undirected local matching reconstructed
from a site-preserving bijection of oriented half-incidences. -/
noncomputable def activePairing (i : (↑region : Set (Site d))) : PortPairing (B.portMask i) := by
  refine ⟨mate L i, ?_, ?_⟩
  · intro v
    by_cases hv : B.outward (i.val,v.val)
    · have hc : ¬ B.outward (i.val,(incomingMate L i v hv).val) :=
        (incomingMate_eq L i v hv) ▸ (L.pair.symm (outPort i v hv)).property.2.2
      simp only [mate, dite_eq_left hv, dite_eq_right hc]
      have hi : inPort i (incomingMate L i v hv) hc = L.pair.symm (outPort i v hv) :=
        Subtype.ext (incomingMate_eq L i v hv)
      apply Subtype.ext
      change (L.pair (inPort i (incomingMate L i v hv) hc)).val.2 = v.val
      rw [hi, Equiv.apply_symm_apply]
      rfl
    · have hc : B.outward (i.val,(outgoingMate L i v hv).val) :=
        (outgoingMate_eq L i v hv) ▸ (L.pair (inPort i v hv)).property.2.2
      simp only [mate, dite_eq_right hv, dite_eq_left hc]
      have ho : outPort i (outgoingMate L i v hv) hc = L.pair (inPort i v hv) :=
        Subtype.ext (outgoingMate_eq L i v hv)
      apply Subtype.ext
      change (L.pair.symm (outPort i (outgoingMate L i v hv) hc)).val.2 = v.val
      rw [ho, Equiv.symm_apply_apply]
      rfl
  · intro v h
    have hc := mate_outward_iff L i v
    rw [h] at hc
    exact not_iff_self hc.symm

theorem activePairing_inward (a : B.In) :
    let i : (↑region : Set (Site d)) := ⟨a.val.1,a.property.1⟩
    (i.val, ((L.activePairing i).val ⟨a.val.2,a.property.2.1⟩).val) = (L.pair a).val := by
  rcases a with ⟨⟨x,v⟩,h⟩
  change (x, (mate L ⟨x,h.1⟩ ⟨v,h.2.1⟩).val) = _
  rw [mate, dite_eq_right h.2.2]
  exact outgoingMate_eq L ⟨x,h.1⟩ ⟨v,h.2.1⟩ h.2.2


theorem activePairing_outward (a : B.Out) :
    let i : (↑region : Set (Site d)) := ⟨a.val.1,a.property.1⟩
    (i.val, ((L.activePairing i).val ⟨a.val.2,a.property.2.1⟩).val) = (L.pair.symm a).val := by
  rcases a with ⟨⟨x,v⟩,h⟩
  change (x, (mate L ⟨x,h.1⟩ ⟨v,h.2.1⟩).val) = _
  rw [mate, dite_eq_left h.2.2]
  exact incomingMate_eq L ⟨x,h.1⟩ ⟨v,h.2.1⟩ h.2.2

end LocalPairing

theorem activePairing_injective :
    Function.Injective (fun L : B.LocalPairing => fun i => L.activePairing i) := by
  intro L M h
  apply LocalPairing.ext
  apply Equiv.ext
  intro a
  apply Subtype.ext
  change (fun i => L.activePairing i) = (fun i => M.activePairing i) at h
  have hi := congrFun h (⟨a.val.1,a.property.1⟩ : (↑region : Set (Site d)))
  rw [← L.activePairing_inward a, ← M.activePairing_inward a]
  exact congrArg (fun m : PortPairing _ => (a.val.1,(m.val ⟨a.val.2,a.property.2.1⟩).val)) hi

end LorentzMirror.Retention.BoxOrientation
