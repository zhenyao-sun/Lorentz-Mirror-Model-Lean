import LorentzMirror.Escape.RootLate.PhysicalLabelObservation
import LorentzMirror.Escape.RootLate.InactiveSlicePathCount

open scoped Classical BigOperators

namespace LorentzMirror.Retention.BoxOrientation

variable {d : ℕ} {region : Finset (Site d)} {cuts : Set (PhysicalBond d)}
  (B : BoxOrientation region cuts) (flags : ↥region → Bool)
  (known : ↥region → Port d → Option (Port d))
  (hW : Nonempty (B.ActiveCompletions flags known))

/-- The positive compressed terminal masses count physical terminal
paths. A contact is read at the actual first label of each selected
compressed arrow, and is carried through all reported contractions. -/
theorem compressed_terminalMass_observations
    (J : B.InactiveCompletions flags known)
    {I : Type*} [Fintype I] (depart : I → (B.physicalCompression flags known hW).Label)
    (contact : I → B.Label) (w : I → ℝ) (observed : Finset (State d))
    (hhead : ∀ i, ((B.physicalCompression flags known hW).route (depart i)).head? = some (contact i))
    (hkept : ∀ i, physicalBond (B.travel (contact i)) ∈ keptBonds region cuts)
    (hobs : ∀ i, B.travel (contact i) ∈ observed)
    (Q : (B.physicalCompression flags known hW).graph.supportGraph.AcyclicAssignments) :
    let H := (B.physicalCompression flags known hW).graph.supportGraph
    let T := Finset.univ.filter fun z => H.terminalPathMass Q.val Q.property depart w z ≠ 0
    let P := (B.compressedCompletionsEquiv flags known hW).symm
      ((B.supportedCompletionsEquiv flags known hW).symm Q)
    let ω := B.extendField (B.complete P.val J.val)
    (∃ s : ↥T ↪ BoxTerminal region cuts,
      ∀ z, ∃ k < terminalLength ω (keptBonds_finite region cuts) (s z).val,
        stateAt ω (s z).val.val k ∈ observed) ∧
    ObservesPaths ω (keptBonds region cuts) observed T.card := by
  intro H T P ω
  let C := B.physicalCompression flags known hW
  let e := B.supportedCompletionsEquiv flags known hW
  let A := B.activeReportsEquiv flags known hW P
  let L := B.graph.compressReports_routeContraction (B.physicalReports flags known)
    ⟨B.activeReportsEquiv flags known hW (Classical.choice hW)⟩
  have hCA : C.completions A = e.symm Q :=
    (B.compressedCompletionsEquiv flags known hW).apply_symm_apply _
  have hnext : (C.completions A).val.next C.graph = Q.val.next H := by
    have h := C.graph.supportAcyclic_next (B.representativeAssignment flags known hW).val (e.symm Q)
    change (e (e.symm Q)).val.next H = (e.symm Q).val.next C.graph at h
    rw [e.apply_symm_apply] at h
    exact hCA ▸ h.symm
  have ha (z : ↥T) : ∃ i, H.terminalOf Q.val Q.property (depart i) = z.val := by
    have hz := (Finset.mem_filter.mp z.property).2
    by_contra! h
    exact hz (by simp [ArrowGraph.terminalPathMass,h])
  choose i hi using ha
  have hinj : Function.Injective (fun z : ↥T => B.graph.terminalOf P.val P.property.1 (contact (i z))) := by
    intro z z' hz
    have ht (a : ↥T) : EndsAt (Q.val.next H) (depart (i a))
        (L.label (B.graph.terminalOf P.val P.property.1 (contact (i a)))) := by
      have h := L.endsAt A (B.graph.terminalOf_spec P.val P.property.1 (contact (i a)))
      change EndsAt ((C.completions A).val.next C.graph) _ _ at h
      rw [hnext,L.head_contracts _ _ (hhead (i a))] at h
      exact h
    have he (a : ↥T) : a.val = L.label (B.graph.terminalOf P.val P.property.1 (contact (i a))) :=
      (hi a).symm.trans ((H.terminalOf_spec Q.val Q.property (depart (i a))).unique (ht a))
    exact Subtype.ext ((he z).trans ((congrArg L.label hz).trans (he z').symm))
  obtain ⟨s,hs,hc⟩ := B.physicalLabels_terminalContacts (B.complete_realizes P.val J.val) P.property.1
    (fun z : ↥T => contact (i z)) observed (fun z => hkept (i z)) (fun z => hobs (i z)) hinj
  refine ⟨⟨s,?_⟩,by simpa only [Fintype.card_coe] using hc⟩
  intro z
  obtain ⟨k,hk,he⟩ := hs z
  exact ⟨k,hk,he ▸ hobs (i z)⟩

end LorentzMirror.Retention.BoxOrientation
