import LorentzMirror.Escape.Retention.PhysicalLaw

namespace LorentzMirror.Retention.BoxOrientation

open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal

variable {d : ℕ} {region : Finset (Site d)} {cuts : Set (PhysicalBond d)}
  (B : BoxOrientation region cuts)
  (flags : ↥region → Bool) (known : ↥region → Port d → Option (Port d))
  (s : B.graph.Arrival) (e : B.graph.Departure)
  (hs : B.graph.tail s.val = none) (he : B.graph.tail e.val = B.graph.head s.val)

/-- Residual acyclic assignments with the previously reported partners
transported through restoration of the queried departure. -/
abbrev ResidualCompletions :=
  {Q : {Q : (B.graph.advanceGraph s.val e.val).DirectedAssignment //
      Q.Acyclic (B.graph.advanceGraph s.val e.val)} //
    B.ActiveReport flags known
      ((B.graph.advanceAcyclicEquiv s e hs he).symm Q).val}

noncomputable instance : Fintype (B.ResidualCompletions flags known s e hs he) := by
  let H := B.graph.advanceGraph s.val e.val
  let _ : Finite H.DirectedAssignment := Finite.of_injective
    (fun P : H.DirectedAssignment => P.pair) (fun _ _ h => ArrowGraph.DirectedAssignment.ext_pair H h)
  let _ : Finite {Q : H.DirectedAssignment // Q.Acyclic H} := inferInstance
  exact Fintype.ofFinite _

/-- The exact restriction of the physical exposure to one queried source
departure is equivalent to the residual completion type. -/
noncomputable def prefixCompletionsEquiv :
    {P : B.ActiveCompletions flags known // P.val.pair s = e} ≃
      B.ResidualCompletions flags known s e hs he where
  toFun P :=
    let R := B.graph.advanceAcyclicEquiv s e hs he
    ⟨R ⟨P.val.val,P.property,P.val.property.1⟩, by
      change B.ActiveReport flags known (R.symm (R ⟨P.val.val,P.property,P.val.property.1⟩)).val
      rw [Equiv.symm_apply_apply]
      exact P.val.property.2⟩
  invFun Q :=
    let P := (B.graph.advanceAcyclicEquiv s e hs he).symm Q.val
    ⟨⟨P.val,P.property.2,Q.property⟩,P.property.1⟩
  left_inv P := by
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun A : {P : B.graph.DirectedAssignment // P.pair s = e ∧ P.Acyclic B.graph} => A.val)
      ((B.graph.advanceAcyclicEquiv s e hs he).symm_apply_apply
        ⟨P.val.val,P.property,P.val.property.1⟩)
  right_inv Q := by
    apply Subtype.ext
    exact (B.graph.advanceAcyclicEquiv s e hs he).apply_symm_apply Q.val

/-- Physical finite profiles still admissible after one queried departure,
labelled by the residual assignments and unchanged inactive fields. -/
noncomputable def residualProfile :
    (B.ResidualCompletions flags known s e hs he × B.InactiveCompletions flags known) ↪
      MarkedProfile (↥region) d :=
  ((B.prefixCompletionsEquiv flags known s e hs he).symm.toEmbedding.prodMap
    (Function.Embedding.refl _)).trans
    ((Function.Embedding.prodMap (Function.Embedding.subtype _) (Function.Embedding.refl _)).trans
      (B.physicalProfile flags known))

/-- After the physical prefix is reported, the marked product field is
uniform on residual acyclic assignments with the previous reports
transported through the recovered prefix. -/
theorem residualProfile_cond (p : ℝ)
    (W : Finset (B.ResidualCompletions flags known s e hs he))
    (hpos : markedProfileLaw (↥region) d p
      (Finset.univ.map (B.residualProfile flags known s e hs he)) ≠ 0) :
    (markedProfileLaw (↥region) d p)[
      (↑((W ×ˢ (Finset.univ : Finset (B.InactiveCompletions flags known))).map
        (B.residualProfile flags known s e hs he)) : Set (MarkedProfile (↥region) d)) |
      (↑(Finset.univ.map (B.residualProfile flags known s e hs he)) : Set (MarkedProfile (↥region) d))] =
      (W.card : ℝ≥0∞) / (Fintype.card (B.ResidualCompletions flags known s e hs he) : ℝ≥0∞) := by
  refine markedProfileLaw_cond_product p (flags := flags) (B.residualProfile flags known s e hs he) ?_ W hpos
  intro z
  exact B.physicalProfile_respectsMarks flags known
    (((B.prefixCompletionsEquiv flags known s e hs he).symm z.1).val,z.2)

/-- Membership in the residual exposure is exactly membership in the
physical exposure together with the specified queried departure. -/
theorem mem_residualProfile_iff (w : MarkedProfile (↥region) d) :
    w ∈ Finset.univ.map (B.residualProfile flags known s e hs he) ↔
      ∃ x : B.ActiveCompletions flags known × B.InactiveCompletions flags known,
        x.1.val.pair s = e ∧ B.physicalProfile flags known x = w := by
  constructor
  · intro hw
    obtain ⟨z,_,rfl⟩ := Finset.mem_map.mp hw
    let x := (B.prefixCompletionsEquiv flags known s e hs he).symm z.1
    exact ⟨(x.val,z.2),x.property,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    refine Finset.mem_map.mpr ⟨((B.prefixCompletionsEquiv flags known s e hs he) ⟨x.1,hx⟩,x.2),
      Finset.mem_univ _,?_⟩
    change B.physicalProfile flags known
      (((B.prefixCompletionsEquiv flags known s e hs he).symm
        ((B.prefixCompletionsEquiv flags known s e hs he) ⟨x.1,hx⟩)).val,x.2) = _
    rw [Equiv.symm_apply_apply]

end LorentzMirror.Retention.BoxOrientation
