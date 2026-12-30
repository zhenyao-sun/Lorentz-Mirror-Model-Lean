import LorentzMirror.Escape.Retention.PhysicalCompression

namespace LorentzMirror.Retention.BoxOrientation

open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal

variable {d : ℕ} {region : Finset (Site d)} {cuts : Set (PhysicalBond d)}
  (B : BoxOrientation region cuts) (flags : ↥region → Bool)
  (known : ↥region → Port d → Option (Port d))
  (hW : Nonempty (B.ActiveCompletions flags known))


variable (s : (B.physicalCompression flags known hW).graph.Arrival) (e : (B.physicalCompression flags known hW).graph.Departure)
  (hs : (B.physicalCompression flags known hW).graph.tail s.val = none) (he : (B.physicalCompression flags known hW).graph.tail e.val = (B.physicalCompression flags known hW).graph.head s.val)

abbrev CompressedResidual := ((B.physicalCompression flags known hW).graph.advanceGraph s.val e.val).AcyclicAssignments

noncomputable instance : Fintype (B.CompressedResidual flags known hW s e) := by
  let _ := Fintype.ofFinite (B.physicalCompression flags known hW).Label
  let J := (B.physicalCompression flags known hW).graph.advanceGraph s.val e.val
  let _ : Finite J.DirectedAssignment := Finite.of_injective
    (fun P : J.DirectedAssignment => P.pair) (fun _ _ h => ArrowGraph.DirectedAssignment.ext_pair J h)
  exact Fintype.ofFinite _

private noncomputable def restorePrefix :
    B.CompressedResidual flags known hW s e ↪ (B.physicalCompression flags known hW).graph.AcyclicAssignments :=
  ((B.physicalCompression flags known hW).graph.advanceAcyclicEquiv s e hs he).symm.toEmbedding.trans
    ⟨fun P => ⟨P.val,P.property.2⟩, fun _ _ h => Subtype.ext (congrArg (fun Q : (B.physicalCompression flags known hW).graph.AcyclicAssignments => Q.val) h)⟩

/-- Physical profiles consistent with an observed prefix of the compressed
route, indexed by every residual acyclic assignment. -/
noncomputable def compressedResidualProfile :
    (B.CompressedResidual flags known hW s e × B.InactiveCompletions flags known) ↪
      MarkedProfile (↥region) d :=
  ((B.restorePrefix flags known hW s e hs he).prodMap (Function.Embedding.refl _)).trans
    (B.compressedPhysicalProfile flags known hW)

theorem mem_compressedResidualProfile_iff (w : MarkedProfile (↥region) d) :
    w ∈ Finset.univ.map (B.compressedResidualProfile flags known hW s e hs he) ↔
      ∃ P : (B.physicalCompression flags known hW).graph.AcyclicAssignments × B.InactiveCompletions flags known,
        P.1.val.pair s = e ∧ B.compressedPhysicalProfile flags known hW P = w := by
  constructor
  · intro hw
    obtain ⟨⟨Q,I⟩,_,rfl⟩ := Finset.mem_map.mp hw
    exact ⟨((B.restorePrefix flags known hW s e hs he) Q,I),
      (((B.physicalCompression flags known hW).graph.advanceAcyclicEquiv s e hs he).symm Q).property.1,rfl⟩
  · rintro ⟨⟨P,I⟩,h,rfl⟩
    let Q := ((B.physicalCompression flags known hW).graph.advanceAcyclicEquiv s e hs he) ⟨P.val,h,P.property⟩
    refine Finset.mem_map.mpr ⟨(Q,I),Finset.mem_univ _,?_⟩
    have hr : B.restorePrefix flags known hW s e hs he Q = P :=
      Subtype.ext (congrArg (fun P : {P : (B.physicalCompression flags known hW).graph.DirectedAssignment // P.pair s = e ∧ P.Acyclic (B.physicalCompression flags known hW).graph} => P.val)
        (((B.physicalCompression flags known hW).graph.advanceAcyclicEquiv s e hs he).symm_apply_apply ⟨P.val,h,P.property⟩))
    change B.compressedPhysicalProfile flags known hW
      ((B.restorePrefix flags known hW s e hs he) Q,I) = _
    rw [hr]

/-- Revealing a source departure in the compressed box leaves the
uniform law on all residual acyclic assignments. -/
theorem compressedResidualProfile_cond (p : ℝ)
    (D : Finset (B.CompressedResidual flags known hW s e))
    (hpos : markedProfileLaw (↥region) d p
      (Finset.univ.map (B.compressedResidualProfile flags known hW s e hs he)) ≠ 0) :
    (markedProfileLaw (↥region) d p)[
      (↑((D ×ˢ (Finset.univ : Finset (B.InactiveCompletions flags known))).map
        (B.compressedResidualProfile flags known hW s e hs he)) : Set (MarkedProfile (↥region) d)) |
      (↑(Finset.univ.map (B.compressedResidualProfile flags known hW s e hs he)) : Set (MarkedProfile (↥region) d))] =
      (D.card : ℝ≥0∞) / (Fintype.card (B.CompressedResidual flags known hW s e) : ℝ≥0∞) := by
  refine markedProfileLaw_cond_product p (flags := flags)
    (B.compressedResidualProfile flags known hW s e hs he) ?_ D hpos
  intro x
  exact B.physicalProfile_respectsMarks flags known
    ((B.compressedCompletionsEquiv flags known hW).symm
      ((B.restorePrefix flags known hW s e hs he) x.1),x.2)

end LorentzMirror.Retention.BoxOrientation
