import LorentzMirror.Escape.Retention.PhysicalPairing
import LorentzMirror.Escape.Retention.MarkedExposure

namespace LorentzMirror.Retention.BoxOrientation

open scoped Classical

variable {d : ℕ} {region : Finset (Site d)} {cuts : Set (PhysicalBond d)}
  (B : BoxOrientation region cuts)

abbrev BoxSite := (↑region : Set (Site d))
abbrev InactiveField := ∀ i : BoxSite (region := region), PortPairing (B.portMask i)ᶜ

/-- Construct the full box field from the actual directed assignment and
the choice of inactive matchings. -/
noncomputable def complete (P : B.graph.DirectedAssignment) (I : B.InactiveField) :
    ∀ i : BoxSite (region := region), CompatibleMatching (B.portMask i) :=
  (compatibleFieldEquiv B.portMask).symm
    (fun i => (B.localAssignmentEquiv.symm P).activePairing i, I)

theorem complete_injective : Function.Injective
    (fun PI : B.graph.DirectedAssignment × B.InactiveField => B.complete PI.1 PI.2) := by
  intro X Y h
  have he := (compatibleFieldEquiv B.portMask).symm.injective h
  exact Prod.ext (B.localAssignmentEquiv.symm.injective
    (B.activePairing_injective (congrArg Prod.fst he))) (congrArg (fun z : (∀ i, PortPairing (B.portMask i)) × B.InactiveField => z.2) he)

noncomputable def extendField
    (m : ∀ i : BoxSite (region := region), CompatibleMatching (B.portMask i)) : Environment d :=
  fun x => if hx : x ∈ region then (m ⟨x,hx⟩).val else Matching.straight d

theorem complete_realizes (P : B.graph.DirectedAssignment) (I : B.InactiveField) :
    B.Realizes (B.extendField (B.complete P I)) P := by
  intro a
  let v := B.arrivalPort a
  let i : BoxSite (region := region) := ⟨v.val.1,v.property.1⟩
  let L := B.localAssignmentEquiv.symm P
  have hc := congrArg (fun q => q.1 i)
    ((compatibleFieldEquiv B.portMask).apply_symm_apply
      (fun i => L.activePairing i,I))
  change (compatibleMatchingEquiv (B.portMask i) (B.complete P I i)).1 =
    L.activePairing i at hc
  have he := compatibleMatching_active_apply (B.complete P I i)
    (⟨v.val.2,v.property.2.1⟩ : B.portMask i)
  rw [hc] at he
  change (v.val.1, B.extendField (B.complete P I) v.val.1 v.val.2) = _
  rw [extendField, dite_eq_left v.property.1, ← he]
  exact L.activePairing_inward v |>.trans
    (congrArg Subtype.val (show L.pair v = B.departurePort (P.pair a) from by
      change B.departurePort (P.pair (B.arrivalPort.symm (B.arrivalPort a))) = _
      rw [Equiv.symm_apply_apply]))

private def extendedMask (a : State d) : Prop :=
  a.1 ∈ region → B.active a

theorem extendedMask_compatible
    (m : ∀ i : BoxSite (region := region), CompatibleMatching (B.portMask i)) :
    CompatibleActivity (B.extendField m) (keptBonds region cuts) B.extendedMask where
  terminal a h ha := B.terminal a ha h
  reverse a := by
    by_cases h : physicalBond a ∈ keptBonds region cuts
    · have hr := (physicalBond_mem_keptBonds.mp h).2
      simpa only [extendedMask, hr.1, hr.2, true_implies] using B.active_bond a h
    · refine iff_of_true (fun ha => B.terminal _ ha ?_) (fun ha => B.terminal _ ha h)
      rwa [physicalBond_reverseState]
  localPair a := by
    change (a.1 ∈ region → B.active (localMate (B.extendField m) a)) ↔
      (a.1 ∈ region → B.active a)
    by_cases ha : a.1 ∈ region
    · simp only [ha, true_implies, localMate, extendField, dite_eq_left]
      exact (m ⟨a.1,ha⟩).property a.2
    · exact iff_of_true (fun h => (ha h).elim) (fun h => (ha h).elim)

/-- Exact agreement of the physical activity mask is equivalent to
acyclicity of the actual assignment, for every completion on the inactive
ports. Thus conditioning on the exact mask adds no restriction to those
inactive completions. -/
theorem complete_activity_iff (P : B.graph.DirectedAssignment) (I : B.InactiveField) :
    (∀ a : State d, a.1 ∈ region → (B.active a ↔
      Active (B.extendField (B.complete P I)) (keptBonds region cuts) a)) ↔
      P.Acyclic B.graph := by
  rw [B.acyclic_iff_all_prescribed_active (B.complete_realizes P I)]
  have h := B.extendedMask_compatible (B.complete P I)
  exact ⟨fun hh a ha => (hh a ha).mp, fun hh a ha =>
    ⟨hh a ha, fun hh' => h.contains_active a hh' ha⟩⟩


variable {B}
variable (m : ∀ i : BoxSite (region := region), CompatibleMatching (B.portMask i))

/-- Direction compatibility can be read from the observed signs and the
physical matching at the active ports of each site. -/
def RespectsDirection : Prop :=
  ∀ (a : State d), a.1 ∈ region → B.active a →
    (B.outward (localMate (B.extendField m) a) ↔ ¬ B.outward a)

private theorem extendField_active (a : State d) (ha : a.1 ∈ region) (hv : B.active a) :
    B.active (localMate (B.extendField m) a) := by
  change B.active (a.1, (B.extendField m a.1) a.2)
  rw [extendField, dite_eq_left ha]
  exact ((m ⟨a.1,ha⟩).property a.2).mpr hv

/-- Read the oriented active assignment from a physical matching field
whose active ports respect the observed orientation. -/
noncomputable def readLocalPairing (h : RespectsDirection m) : B.LocalPairing where
  pair :=
    { toFun a := ⟨localMate (B.extendField m) a.val, a.property.1,
        extendField_active m _ a.property.1 a.property.2.1,
        (h _ a.property.1 a.property.2.1).mpr a.property.2.2⟩
      invFun a := ⟨localMate (B.extendField m) a.val, a.property.1,
        extendField_active m _ a.property.1 a.property.2.1,
        fun hp => (h _ a.property.1 a.property.2.1).mp hp a.property.2.2⟩
      left_inv a := Subtype.ext (localMate_localMate _ _)
      right_inv a := Subtype.ext (localMate_localMate _ _) }
  atSite _ := rfl

theorem readLocalPairing_activePairing (h : RespectsDirection m) (i : BoxSite (region := region)) :
    (readLocalPairing m h).activePairing i = (compatibleMatchingEquiv (B.portMask i) (m i)).1 := by
  let L := readLocalPairing m h
  apply Subtype.ext
  funext v
  apply Subtype.ext
  let a : State d := (i.val,v.val)
  have hreg : i.val ∈ region := i.property
  change ((L.activePairing i).val v).val = _
  rw [compatibleMatching_active_apply]
  by_cases ho : B.outward a
  · have hi := L.activePairing_outward ⟨a,i.property,v.property,ho⟩
    change (i.val,((L.activePairing i).val v).val) = localMate (B.extendField m) a at hi
    have he := congrArg Prod.snd hi
    change _ = B.extendField m i.val v.val at he
    rwa [extendField, dite_eq_left hreg] at he
  · have hi := L.activePairing_inward ⟨a,i.property,v.property,ho⟩
    change (i.val,((L.activePairing i).val v).val) = localMate (B.extendField m) a at hi
    have he := congrArg Prod.snd hi
    change _ = B.extendField m i.val v.val at he
    rwa [extendField, dite_eq_left hreg] at he

/-- Every physical field compatible with the oriented incidences is recovered
from its observed active assignment and its inactive restriction. -/
theorem complete_readLocalPairing (h : RespectsDirection m) :
    B.complete (B.localAssignmentEquiv (readLocalPairing m h))
      (fun i => (compatibleMatchingEquiv (B.portMask i) (m i)).2) = m := by
  apply (compatibleFieldEquiv B.portMask).injective
  unfold complete
  rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  exact Prod.ext (funext (readLocalPairing_activePairing m h)) rfl


variable (B)

theorem complete_active_apply (P : B.graph.DirectedAssignment) (I : B.InactiveField)
    (i : BoxSite (region := region)) (v : B.portMask i) :
    (B.complete P I i).val v.val =
      (((B.localAssignmentEquiv.symm P).activePairing i).val v).val := by
  have h := congrArg (fun q => q.1 i) ((compatibleFieldEquiv B.portMask).apply_symm_apply
    (fun i => (B.localAssignmentEquiv.symm P).activePairing i,I))
  exact (compatibleMatching_active_apply (B.complete P I i) v).symm.trans
    (congrArg (fun (f : PortPairing (B.portMask i)) => (f.val v).val) h)

theorem complete_inactive_apply (P : B.graph.DirectedAssignment) (I : B.InactiveField)
    (i : BoxSite (region := region)) (v : ↥((B.portMask i)ᶜ : Set (Port d))) :
    (B.complete P I i).val v.val = ((I i).val v).val := by
  have h := congrArg (fun q => q.2 i) ((compatibleFieldEquiv B.portMask).apply_symm_apply
    (fun i => (B.localAssignmentEquiv.symm P).activePairing i,I))
  exact (compatibleMatching_inactive_apply (B.complete P I i) v).symm.trans
    (congrArg (fun (f : PortPairing (B.portMask i)ᶜ) => (f.val v).val) h)

theorem complete_respectsDirection (P : B.graph.DirectedAssignment) (I : B.InactiveField) :
    RespectsDirection (B.complete P I) := by
  intro a ha hm
  let L := B.localAssignmentEquiv.symm P
  let i : BoxSite (region := region) := ⟨a.1,ha⟩
  let v : B.portMask i := ⟨a.2,hm⟩
  have hl : localMate (B.extendField (B.complete P I)) a =
      (i.val,((L.activePairing i).val v).val) := by
    change (a.1, B.extendField (B.complete P I) a.1 a.2) = _
    rw [extendField, dite_eq_left ha]
    exact Prod.ext rfl (B.complete_active_apply P I i v)
  rw [hl]
  by_cases ho : B.outward a
  · exact iff_of_false ((L.activePairing_outward ⟨a,ha,hm,ho⟩).symm ▸
      (L.pair.symm ⟨a,ha,hm,ho⟩).property.2.2) (not_not_intro ho)
  · exact iff_of_true ((L.activePairing_inward ⟨a,ha,hm,ho⟩).symm ▸
      (L.pair ⟨a,ha,hm,ho⟩).property.2.2) ho

end LorentzMirror.Retention.BoxOrientation
