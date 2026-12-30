import LorentzMirror.Escape.RootLate.PhysicalContactGraph
import LorentzMirror.Escape.RootLate.RetainedPosteriorCounts

open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators

namespace LorentzMirror.Retention.BoxOrientation

variable {d : ℕ} {region : Finset (Site d)} {cuts : Set (PhysicalBond d)}
  (B : BoxOrientation region cuts) (flags : ↥region → Bool)
  (known : ↥region → Port d → Option (Port d))
  (hW : Nonempty (B.ActiveCompletions flags known))
  (origin : Site d) (width : ℕ)

noncomputable def contactChoiceEquiv :
    (B.physicalContactCompression flags known hW origin width).graph.AcyclicAssignments ≃
    (B.physicalCompression flags known hW).graph.AcyclicAssignments :=
  (B.physicalContactAssignments flags known hW origin width).symm.trans
    (B.compressedCompletionsEquiv flags known hW)

noncomputable def contactFairProfile :
    ((B.physicalContactCompression flags known hW origin width).graph.AcyclicAssignments ×
       B.InactiveCompletions flags known) ↪ FairProfile region cuts :=
  ((B.contactChoiceEquiv flags known hW origin width).toEmbedding.prodMap (Function.Embedding.refl _)).trans
    (B.compressedFairProfile flags known hW)

/-- The actual conditional slice is unchanged by retaining all
selected physical face midpoints. Each refined assignment has its
original uniform atom. -/
theorem inactiveSlice_cond_contact (p : ℝ) (J : B.InactiveCompletions flags known)
    (D : Finset (B.physicalContactCompression flags known hW origin width).graph.AcyclicAssignments)
    (hpos : fairProfileLaw region cuts p (B.inactiveSlice flags known hW J) ≠ 0) :
    (fairProfileLaw region cuts p)[
      (↑((D ×ˢ {J}).map (B.contactFairProfile flags known hW origin width)) : Set (FairProfile region cuts)) |
      (↑(B.inactiveSlice flags known hW J) : Set (FairProfile region cuts))] =
      (D.card : ℝ≥0∞) /
        (Fintype.card (B.physicalContactCompression flags known hW origin width).graph.AcyclicAssignments : ℝ≥0∞) := by
  let e := B.contactChoiceEquiv flags known hW origin width
  have hs : (D ×ˢ {J}).map (B.contactFairProfile flags known hW origin width) =
      ((D.map e.toEmbedding) ×ˢ {J}).map (B.compressedFairProfile flags known hW) := by
    rw [contactFairProfile,← Finset.map_map]
    congr 1
    rw [Finset.prodMap_map_product,Finset.map_refl]
  rw [hs,B.inactiveSlice_cond_active flags known hW p J _ hpos,Finset.card_map,Fintype.card_congr e]

theorem physicalFaceContact_terminalMass_observations
    (J : B.InactiveCompletions flags known)
    {I : Type*} [Fintype I] (label : I → ↥(B.physicalFaceContacts origin width))
    (w : I → ℝ) (obs : Finset (State d))
    (hkept : ∀ i, physicalBond (B.travel (label i).val) ∈ keptBonds region cuts)
    (hobs : ∀ i, B.travel (label i).val ∈ obs)
    (Q : (B.physicalContactCompression flags known hW origin width).graph.AcyclicAssignments) :
    let C := B.physicalContactCompression flags known hW origin width
    let T := Finset.univ.filter fun z => C.graph.terminalPathMass Q.val Q.property
      (fun i => ArrowGraph.ContactCompression.depart (B.physicalContactFeasible flags known hW) (label i)) w z ≠ 0
    let P := (B.physicalContactAssignments flags known hW origin width).symm Q
    let ω := B.extendField (B.complete P.val J.val)
    (∃ s : ↥T ↪ BoxTerminal region cuts,
      ∀ z, ∃ k < terminalLength ω (keptBonds_finite region cuts) (s z).val,
        stateAt ω (s z).val.val k ∈ obs) ∧
    ObservesPaths ω (keptBonds region cuts) obs T.card := by
  intro C T P ω
  let hR := B.physicalContactFeasible flags known hW
  let R := B.activeReportsEquiv flags known hW P
  let A := B.graph.contactAssignmentEquiv (B.physicalReports flags known)
    (B.physicalFaceContacts origin width) R
  have hQ : C.completions A = Q :=
    (B.physicalContactAssignments flags known hW origin width).apply_symm_apply Q
  let depart := fun i => ArrowGraph.ContactCompression.depart hR (label i)
  let L := ArrowGraph.ContactCompression.contraction
    (contacts := B.physicalFaceContacts origin width) hR
  have ha (z : ↥T) : ∃ i, C.graph.terminalOf Q.val Q.property (depart i) = z.val := by
    have hz := (Finset.mem_filter.mp z.property).2
    by_contra! h
    exact hz (by simp [ArrowGraph.terminalPathMass,h,depart])
  choose i hi using ha
  have hinj : Function.Injective (fun z : ↥T =>
      B.graph.terminalOf P.val P.property.1 (label (i z)).val) := by
    intro z z' hz
    have he (a : ↥T) : a.val =
        L.label (.inr (B.graph.terminalOf P.val P.property.1 (label (i a)).val)) := by
      have h := ArrowGraph.ContactCompression.terminalOf_depart hR R (label (i a))
      change C.graph.terminalOf (C.completions A).val (C.completions A).property (depart (i a)) = _ at h
      rw [hQ] at h
      exact (hi a).symm.trans h
    exact Subtype.ext ((he z).trans ((congrArg (fun z => L.label (.inr z)) hz).trans (he z').symm))
  obtain ⟨s,hs,hc⟩ := B.physicalLabels_terminalContacts
    (B.complete_realizes P.val J.val) P.property.1 (fun z : ↥T => (label (i z)).val)
    obs (fun z => hkept (i z)) (fun z => hobs (i z)) hinj
  refine ⟨⟨s,?_⟩,by simpa only [Fintype.card_coe] using hc⟩
  intro z
  obtain ⟨k,hk,he⟩ := hs z
  exact ⟨k,hk,he ▸ hobs (i z)⟩

end LorentzMirror.Retention.BoxOrientation
