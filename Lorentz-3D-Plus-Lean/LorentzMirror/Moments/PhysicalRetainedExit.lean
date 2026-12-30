import LorentzMirror.Homogenization.LabelledAssignmentTransport
import LorentzMirror.Moments.CompletedLabelPayoff
import LorentzMirror.Moments.RetainedFibrePayoff

namespace LorentzMirror.Moments.CutVolume

open LorentzMirror Homogenization Retention Filter MeasureTheory DirectedNetwork Classical
open scoped Classical BigOperators Topology

variable {d : ℕ} (V : CutVolume d) (ω : Environment d) (s : V.PathSigns ω)
  (core : Finset (Site d)) (flags : V.sites → Bool)
  (hblank : ∀ x, flags x = false → ω x.val = Matching.straight d)
  (hcore : ∀ x : V.sites, x.val ∈ core → flags x = true)

local notation "C" => V.exposureCompression ω s core flags hblank
local notation "J" => V.exposureJumpLabelEquiv ω s core flags hblank hcore
local notation "G" => V.directed ω core (V.orientationFromSigns ω core s)

noncomputable section


local notation "O" => V.exposureBoxOrientation ω s
local notation "K" => V.exposureKnown ω core
local notation "W" => V.exposure_feasible ω s core flags hblank

/-- Recover the incoming and outgoing physical terminal labels from
the endpoints of each compressed report route. -/
theorem labelledPhysicalSource_tail (a : (O).Entry) :
    (G).tail (J ((O).compressedSource flags K W a).val) =
      .inr ((V.retentionTerminalEquiv).symm ((O).entryTerminal a)) := by
  let e : (O).graph.Source := ⟨Sum.inr a,rfl⟩
  have hn := V.exposureJumpLabel_source_dart ω s core flags hblank hcore e
  have hr : (J ((C).source e).val).val =
      V.terminalJump ω core ((V.retentionTerminalEquiv).symm ((O).entryTerminal a)) := by
    apply V.terminalJump_unique
    rw [hn]
    let x : V.PortAt := (⟨a.val.val.1,a.val.property.1⟩,a.val.val.2)
    let hcut : V.IsTerminated x := (V.terminated_iff_not_kept x).2 a.property
    change Sum.inr (⟨x,hcut⟩ : V.Terminal) = _
    apply congrArg Sum.inr
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      change a.val.val.1 = (reverseState (reverseState a.val.val)).1
      rw [reverseState_reverseState]
    · change a.val.val.2 = (reverseState (reverseState a.val.val)).2
      rw [reverseState_reverseState]
  change V.activeTail ω core (J ((C).source e).val).val = _
  rw [hr,V.activeTail_terminalJump]

theorem labelledPhysicalSink_head (b : (O).OutTerminal) :
    (G).head (J ((O).compressedSink flags K W b.val b.property).val) =
      .inr ((V.retentionTerminalEquiv).symm ((O).exitTerminal b.val b.property)) := by
  let e : (O).graph.Sink := ⟨Sum.inl b.val,(O).head_eq_none_iff.mpr ⟨b.val,rfl,b.property⟩⟩
  have hn := V.exposureJumpLabel_sink_dart ω s core flags hblank hcore e
  let t := (V.retentionTerminalEquiv).symm ((O).exitTerminal b.val b.property)
  have hcross : V.cross (V.elementaryLabelDart ω s e.val).val = .inr t := by
    let x : V.PortAt := (⟨b.val.val.1,b.val.property.1⟩,b.val.val.2)
    have hcut : V.IsTerminated x := (V.terminated_iff_not_kept x).2 b.property
    change V.cross (.inl x) = _
    rw [cross,dite_eq_left hcut]
    congr 1
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      change b.val.val.1 = (reverseState (reverseState b.val.val)).1
      rw [reverseState_reverseState]
    · change b.val.val.2 = (reverseState (reverseState b.val.val)).2
      rw [reverseState_reverseState]
  have hr : V.reverseJump ω core (J ((C).sink e).val).val = V.terminalJump ω core t := by
    apply V.terminalJump_unique
    exact (congrArg Subtype.val hn).trans hcross
  change V.activeTail ω core (V.reverseJump ω core (J ((C).sink e).val).val) = _
  rw [hr,V.activeTail_terminalJump]

/-- Literal compressed coefficients agree with the coefficients of the
physical walk graph under the audited first-return arrow equivalence.
The source and sink may be two incidences of the same direct arrow. -/
theorem retainedConnectionValue_is_physical
    (a : (C).graph.Source) (b : (C).graph.Sink)
    (t u : V.Terminal) (ht : (G).tail (J a.val) = .inr t) (hu : (G).head (J b.val) = .inr u) :
    (C).graph.supportGraph.connectionValue a.val b.val =
      (G).arrowGraph.connectionValue (J a.val) (J b.val) := by
  classical
  let H := V.physicalGraph ω core s
  let v : V.Interior ω core ↪ Site d :=
    ⟨physicalInteriorSite V ω core,physicalInteriorSite_injective V ω core⟩
  let ht' := exposure_label_physicalTail V ω s core flags hblank hcore
  let hh' := exposure_label_physicalHead V ω s core flags hblank hcore
  let e := acyclicAssignmentReindex (C).graph H J v ht' hh'
  let seq := e.subtypeEquiv
    (p := fun P : (C).graph.AcyclicAssignments => EndsAt (P.val.next (C).graph) a.val b.val)
    (q := fun P : H.AcyclicAssignments => EndsAt (P.val.next H) (J a.val) (J b.val))
    (fun P => (assignmentReindex_endsAt (C).graph H J v ht' hh' P.val a.val b.val).symm)
  let unpack : {P : H.AcyclicAssignments // EndsAt (P.val.next H) (J a.val) (J b.val)} ≃
      {P : H.DirectedAssignment // P.Acyclic H ∧ EndsAt (P.next H) (J a.val) (J b.val)} :=
    ⟨fun P => ⟨P.val.val,P.val.property,P.property⟩,fun P => ⟨⟨P.val,P.property.1⟩,P.property.2⟩,
      fun _ => rfl,fun _ => rfl⟩
  let P : H.AcyclicAssignments := ⟨V.physicalAssignment ω core s,V.physicalAssignment_acyclic ω core s⟩
  have ha : (G).arrowGraph.tail (J a.val) = none := by
    change interiorOption ((G).tail (J a.val)) = none
    rw [ht]
    rfl
  have hb : (G).arrowGraph.head (J b.val) = none := by
    change interiorOption ((G).head (J b.val)) = none
    rw [hu]
    rfl
  rw [← (C).graph.supported_connection_ratio_all (e.symm P) a b,
    Nat.card_congr (seq.trans unpack), Nat.card_congr e]
  exact (G).arrowGraph.terminal_connection_ratio_all ha hb
    ((G).arrowGraph_exit_nonempty ((G).reachesSink_of_balanced
      (V.orientationFromSigns_balanced ω core s) (V.reachesGround ω core _)))
    (fun x => by
      have h := (G).arrowGraph_balanced (V.orientationFromSigns_balanced ω core s) x
      convert h using 1 <;> congr) ⟨P⟩

/-- The fair report enumerates each source arrow of the physical walk
exactly once. -/
noncomputable def retainedSourceEquiv : (O).Entry ≃ (G).sourceArrows := by
  let f (a : (O).Entry) : (G).sourceArrows :=
    ⟨J ((O).compressedSource flags K W a).val, by
      have ht := V.labelledPhysicalSource_tail ω s core flags hblank hcore a
      have hex : ∃ t, (G).tail (J ((O).compressedSource flags K W a).val) = .inr t := ⟨_,ht⟩
      simpa only [DirectedNetwork.sourceArrows, Finset.mem_filter, Finset.mem_univ, true_and] using hex⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro a b he
    have he' : ((O).compressedSource flags K W a).val = ((O).compressedSource flags K W b).val :=
      (J).injective (congrArg Subtype.val he)
    have he'' : (Sum.inr a : (O).Label) = Sum.inr b :=
      congrArg Subtype.val ((C).source.injective (Subtype.ext he'))
    exact Sum.inr.inj he''
  · intro e
    obtain ⟨t,ht⟩ : ∃ t, (G).tail e.val = Sum.inr t := by
      simpa only [DirectedNetwork.sourceArrows, Finset.mem_filter, Finset.mem_univ, true_and] using e.property
    let z := (J).symm e.val
    have hz : (C).graph.tail z = none := by
      rw [← exposure_label_physicalTail V ω s core flags hblank hcore z]
      change Option.map _ (interiorOption ((G).tail ((J) ((J).symm e.val)))) = _
      rw [(J).apply_symm_apply,ht]
      rfl
    let q := (C).source.symm ⟨z,hz⟩
    cases hq : q.val with
    | inl x =>
      have hx := q.property
      rw [hq] at hx
      cases hx
    | inr a =>
      have hq' : (⟨Sum.inr a,rfl⟩ : (O).graph.Source) = q := Subtype.ext hq.symm
      exact ⟨a, Subtype.ext (by
        change (J) ((C).source ⟨Sum.inr a,rfl⟩).val = _
        rw [hq']
        exact (congrArg (fun b : (C).graph.Source => (J) b.val)
          ((C).source.apply_symm_apply ⟨z,hz⟩)).trans ((J).apply_symm_apply e.val))⟩

/-- The fair report enumerates each sink arrow of the physical walk
exactly once. Direct arrows can occur in both equivalences. -/
noncomputable def retainedSinkEquiv : (O).OutTerminal ≃ (G).SinkArrow := by
  let f (b : (O).OutTerminal) : (G).SinkArrow :=
    ⟨J ((O).compressedSink flags K W b.val b.property).val,
      ⟨_, V.labelledPhysicalSink_head ω s core flags hblank hcore b⟩⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro a b he
    have he' : ((O).compressedSink flags K W a.val a.property).val =
        ((O).compressedSink flags K W b.val b.property).val :=
      (J).injective (congrArg Subtype.val he)
    have he'' : (Sum.inl a.val : (O).Label) = Sum.inl b.val :=
      congrArg Subtype.val ((C).sink.injective (Subtype.ext he'))
    exact Subtype.ext (Sum.inl.inj he'')
  · intro e
    obtain ⟨t,ht⟩ := e.property
    let z := (J).symm e.val
    have hz : (C).graph.head z = none := by
      rw [← exposure_label_physicalHead V ω s core flags hblank hcore z]
      change Option.map _ (interiorOption ((G).head ((J) ((J).symm e.val)))) = _
      rw [(J).apply_symm_apply,ht]
      rfl
    let q := (C).sink.symm ⟨z,hz⟩
    obtain ⟨b,hb,hcut⟩ := (O).head_eq_none_iff.mp q.property
    let b₀ : (O).OutTerminal := ⟨b,hcut⟩
    have hq' : (⟨Sum.inl b,(O).head_eq_none_iff.mpr ⟨b,rfl,hcut⟩⟩ : (O).graph.Sink) = q :=
      Subtype.ext hb.symm
    refine ⟨b₀,Subtype.ext ?_⟩
    change (J) ((C).sink ⟨Sum.inl b,_⟩).val = _
    rw [hq']
    have hq := congrArg (fun b : (C).graph.Sink => (J) b.val) ((C).sink.apply_symm_apply ⟨z,hz⟩)
    exact hq.trans ((J).apply_symm_apply e.val)


end

end LorentzMirror.Moments.CutVolume
