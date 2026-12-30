import LorentzMirror.Escape.Retention.FairPhysicalExposure
import LorentzMirror.Escape.Retention.PhysicalExitLaw
import LorentzMirror.Escape.Retention.AssignmentSupport

namespace LorentzMirror.Retention.BoxOrientation

open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal

variable {d : ℕ} {region : Finset (Site d)} {cuts : Set (PhysicalBond d)}
  (B : BoxOrientation region cuts) (flags : ↥region → Bool)
  (known : ↥region → Port d → Option (Port d))
  (hW : Nonempty (B.ActiveCompletions flags known))

variable (a : B.Entry) (b : B.Out) (hb : physicalBond b.val ∉ keptBonds region cuts)

private def inputSource : B.graph.Source := ⟨Sum.inr a,rfl⟩

private noncomputable def outputSink : B.graph.Sink :=
  ⟨Sum.inl b,B.head_eq_none_iff.mpr ⟨b,rfl,hb⟩⟩

noncomputable def compressedSource : (B.physicalCompression flags known hW).graph.Source :=
  (B.physicalCompression flags known hW).source (B.inputSource a)

noncomputable def compressedSink : (B.physicalCompression flags known hW).graph.Sink :=
  (B.physicalCompression flags known hW).sink (B.outputSink b hb)

/-- Compressing every reported transition preserves the pairing between
physical terminal half-bonds, for every assignment in the posterior. -/
theorem compressed_endsAt_iff_boxPartner
    (Q : (B.physicalCompression flags known hW).graph.AcyclicAssignments)
    (I : B.InactiveCompletions flags known) :
    EndsAt (Q.val.next (B.physicalCompression flags known hW).graph)
      (B.compressedSource flags known hW a).val (B.compressedSink flags known hW b hb).val ↔
    boxPartner (profileEnvironment region
      (B.compressedFairProfile flags known hW (Q,I)).1)
      (B.entryTerminal a) = B.exitTerminal b hb := by
  -- The physical field is the one in the reconstructed marked profile.
  let P := (B.compressedCompletionsEquiv flags known hW).symm Q
  let C := B.physicalCompression flags known hW
  let R := B.activeReportsEquiv flags known hW P
  have hQ : C.completions R = Q := (B.compressedCompletionsEquiv flags known hW).apply_symm_apply Q
  have heq := C.endsAt_iff R (B.inputSource a) (B.outputSink b hb)
  rw [hQ] at heq
  have hphys := B.endsAt_iff_boxPartner a b hb (B.complete_realizes P.val I.val) P.property.1
  have henv : profileEnvironment region (B.compressedFairProfile flags known hW (Q,I)).1 =
      B.extendField (B.complete P.val I.val) := rfl
  rw [henv]
  exact heq.trans hphys

/-- The physical terminal-connection event inside the fair compressed
exposure is enumerated by the corresponding compressed endpoint event. -/
theorem mem_compressedFairExit_iff (u : FairProfile region cuts) :
    let C := B.physicalCompression flags known hW
    let D := (Finset.univ : Finset C.graph.AcyclicAssignments).filter fun Q =>
      EndsAt (Q.val.next C.graph) (B.compressedSource flags known hW a).val
        (B.compressedSink flags known hW b hb).val
    u ∈ ((D ×ˢ (Finset.univ : Finset (B.InactiveCompletions flags known))).map
      (B.compressedFairProfile flags known hW)) ↔
    B.ObservedProfile flags known u.1 ∧ B.SignsAgree u ∧
      boxPartner (profileEnvironment region u.1) (B.entryTerminal a) = B.exitTerminal b hb := by
  dsimp only
  constructor
  · intro hu
    obtain ⟨⟨Q,I⟩,hQI,rfl⟩ := Finset.mem_map.mp hu
    have he := (Finset.mem_filter.mp (Finset.mem_product.mp hQI).1).2
    obtain ⟨hobs,hsign⟩ := (B.mem_compressedFairProfile_iff flags known hW _).mp
      (Finset.mem_map.mpr ⟨(Q,I),Finset.mem_univ _,rfl⟩)
    exact ⟨hobs,hsign,(B.compressed_endsAt_iff_boxPartner flags known hW a b hb Q I).mp he⟩
  · rintro ⟨hobs,hsign,hend⟩
    obtain ⟨⟨Q,I⟩,_,rfl⟩ := Finset.mem_map.mp
      ((B.mem_compressedFairProfile_iff flags known hW _).mpr ⟨hobs,hsign⟩)
    exact Finset.mem_map.mpr ⟨(Q,I),Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (B.compressed_endsAt_iff_boxPartner flags known hW a b hb Q I).mpr hend⟩,
        Finset.mem_univ _⟩,rfl⟩


/-- Conditional exit law on the actual fair, fully compressed box
exposure. The conditioning fixes the marks, physical reports, and the
observed signs. The event is the partner relation of the frozen physical
matching. -/
theorem fairPhysicalExit_toReal (p : ℝ)
    (x y : (B.physicalCompression flags known hW).graph.OccupiedSite)
    (hx : (B.physicalCompression flags known hW).graph.head
      (B.compressedSource flags known hW a).val = some x.val)
    (hy : (B.physicalCompression flags known hW).graph.tail
      (B.compressedSink flags known hW b hb).val = some y.val)
    (hpos : fairProfileLaw region cuts p
      (Finset.univ.map (B.compressedFairProfile flags known hW)) ≠ 0) :
    let H := (B.physicalCompression flags known hW).graph.supportGraph
    ((fairProfileLaw region cuts p)[{u | B.ObservedProfile flags known u.1 ∧ B.SignsAgree u ∧
      boxPartner (profileEnvironment region u.1) (B.entryTerminal a) = B.exitTerminal b hb} |
      (↑(Finset.univ.map (B.compressedFairProfile flags known hW)) : Set (FairProfile region cuts))]).toReal =
    ((exitLaplacian (fun v (c : H.ExitArrow v) => H.head c.val)).map (Int.castRingHom ℝ))⁻¹ x y := by
  let C := B.physicalCompression flags known hW
  let H := C.graph
  let s := B.compressedSource flags known hW a
  let t := B.compressedSink flags known hW b hb
  let D : Finset H.AcyclicAssignments := Finset.univ.filter fun Q =>
    EndsAt (Q.val.next H) s.val t.val
  have hE : (↑((D ×ˢ (Finset.univ : Finset (B.InactiveCompletions flags known))).map
      (B.compressedFairProfile flags known hW)) : Set (FairProfile region cuts)) =
      {u | B.ObservedProfile flags known u.1 ∧ B.SignsAgree u ∧
        boxPartner (profileEnvironment region u.1) (B.entryTerminal a) = B.exitTerminal b hb} := by
    ext u
    exact B.mem_compressedFairExit_iff flags known hW a b hb u
  dsimp only
  rw [← hE,B.compressedFairProfile_cond_active flags known hW p D hpos,
    ENNReal.toReal_div,ENNReal.toReal_natCast,ENNReal.toReal_natCast]
  let T := {Q : H.DirectedAssignment // Q.Acyclic H ∧ EndsAt (Q.next H) s.val t.val}
  let e : {Q : H.AcyclicAssignments // EndsAt (Q.val.next H) s.val t.val} ≃ T :=
    ⟨fun Q => ⟨Q.val.val,Q.val.property,Q.property⟩,
      fun Q => ⟨⟨Q.val,Q.property.1⟩,Q.property.2⟩,fun _ => rfl,fun _ => rfl⟩
  have hD : D.card = Nat.card T := by
    rw [← Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_subtype]
  rw [hD,← Nat.card_eq_fintype_card]
  let Q := B.compressedCompletionsEquiv flags known hW (Classical.choice hW)
  exact H.terminal_connection_ratio_support Q.val Q.property s.property t.property hx hy

end LorentzMirror.Retention.BoxOrientation
