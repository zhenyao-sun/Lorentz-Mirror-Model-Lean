import LorentzMirror.Escape.Retention.SubdividedAssignments
import LorentzMirror.Escape.Retention.AssignmentSupport

namespace LorentzMirror.Retention.ArrowGraph

open scoped Classical

universe u v

variable {V : Type v} {E : Type u} [DecidableEq V] [DecidableEq E] [Fintype E]
  (G : ArrowGraph V E)

private def liftReport (p : G.Arrival × G.Departure) :
    G.subdivided.Arrival × G.subdivided.Departure :=
  (G.splitArrival (.inr p.1),G.splitDeparture (.inr p.2))

private def midpointReport (e : E) :
    G.subdivided.Arrival × G.subdivided.Departure :=
  (G.splitArrival (.inl e),G.splitDeparture (.inl e))

/-- Subdivide the original physical arrows first. Contract the original
reports and precisely the unwanted degree-two midpoints. This retains
several different contacts along a single original compressed route
and also works on terminal arrows. -/
noncomputable def contactReports (R : G.Reports) (contacts : Finset E) : G.subdivided.Reports :=
  R.map G.liftReport ++
    (Finset.univ.filter fun e => e ∉ contacts).toList.map G.midpointReport

theorem pinnedNext_liftReport (R : G.Reports) (contacts : Finset E) {a b : E}
    (h : G.PinnedNext R a b) :
    G.subdivided.PinnedNext (G.contactReports R contacts) (.inr a) (.inl b) := by
  obtain ⟨p,hp,ha,hb⟩ := h
  exact ⟨G.liftReport p,List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨p,hp,rfl⟩)),
    congrArg Sum.inr ha,congrArg Sum.inl hb⟩

theorem pinnedNext_midpointReport (R : G.Reports) (contacts : Finset E) {a : E}
    (h : a ∉ contacts) :
    G.subdivided.PinnedNext (G.contactReports R contacts) (.inl a) (.inr a) :=
  ⟨G.midpointReport a,List.mem_append.mpr (Or.inr (List.mem_map.mpr
    ⟨a,Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩),rfl⟩)),rfl,rfl⟩

theorem subdivide_respects_contactReports (R : G.Reports) (contacts : Finset E)
    (P : G.DirectedAssignment) :
    G.subdivided.RespectsReports (G.subdivideAssignment P) (G.contactReports R contacts) ↔
      G.RespectsReports P R := by
  constructor
  · intro h p hp
    have he := h (G.liftReport p) (List.mem_append.mpr
      (Or.inl (List.mem_map.mpr ⟨p,hp,rfl⟩)))
    exact Sum.inr.inj (G.splitDeparture.injective (by simpa [liftReport,subdivideAssignment] using he))
  · intro h p hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      simp [liftReport,subdivideAssignment,h q hq]
    · obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
      simp [midpointReport,subdivideAssignment]

noncomputable def contactAssignmentEquiv (R : G.Reports) (contacts : Finset E) :
    G.ReportCompletions R ≃ G.subdivided.ReportCompletions (G.contactReports R contacts) :=
  G.subdivideAssignmentEquiv.subtypeEquiv fun P =>
    and_congr (G.subdivideAssignment_acyclic_iff P).symm
      (G.subdivide_respects_contactReports R contacts P).symm

noncomputable def contactCompression (R : G.Reports) (contacts : Finset E)
    (hR : Nonempty (G.ReportCompletions R)) :
    G.subdivided.ReportCompression (G.contactReports R contacts) :=
  G.subdivided.compressReports _ ⟨G.contactAssignmentEquiv R contacts (Classical.choice hR)⟩

theorem contact_isReportStart (R : G.Reports) (contacts : Finset E) (e : ↥contacts) :
    G.subdivided.IsReportStart (G.contactReports R contacts) (.inr e.val) := by
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
    exact Sum.inl_ne_inr
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    have hn := (Finset.mem_filter.mp (Finset.mem_toList.mp hq)).2
    exact fun he => hn ((Sum.inr.inj he).symm ▸ e.property)

theorem contact_isReportEnd (R : G.Reports) (contacts : Finset E) (e : ↥contacts) :
    G.subdivided.IsReportEnd (G.contactReports R contacts) (.inl e.val) := by
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
    exact Sum.inr_ne_inl
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    have hn := (Finset.mem_filter.mp (Finset.mem_toList.mp hq)).2
    exact fun he => hn ((Sum.inl.inj he).symm ▸ e.property)

namespace ContactCompression

variable {G} {R : G.Reports} {contacts : Finset E} (hR : Nonempty (G.ReportCompletions R))

noncomputable def starts :
    G.subdivided.RouteStarts (G.contactCompression R contacts hR) :=
  G.subdivided.compressReports_routeStarts _ _

noncomputable def final :
    G.subdivided.RouteFinal (G.contactCompression R contacts hR) :=
  G.subdivided.compressReports_routeFinal _ _

noncomputable def contraction :
    G.subdivided.RouteContraction (G.contactCompression R contacts hR) :=
  G.subdivided.compressReports_routeContraction _ _

noncomputable def depart (e : ↥contacts) : (G.contactCompression R contacts hR).Label :=
  (starts hR).equiv.symm ⟨.inr e.val,G.contact_isReportStart R contacts e⟩

theorem depart_head (e : ↥contacts) :
    ((G.contactCompression R contacts hR).route (depart hR e)).head? = some (.inr e.val) := by
  rw [(starts hR).head_eq]
  exact congrArg (fun x : {a // G.subdivided.IsReportStart (G.contactReports R contacts) a} =>
    some x.val) ((starts hR).equiv.apply_symm_apply _)

theorem depart_tail (e : ↥contacts) :
    (G.contactCompression R contacts hR).graph.tail (depart hR e) = some (.inr e.val) := by
  rw [(starts hR).tail_eq]
  change G.subdivided.tail ((starts hR).equiv ((starts hR).equiv.symm _)).val = _
  rw [Equiv.apply_symm_apply]
  rfl

theorem tail_unique (e : ↥contacts) (a : (G.contactCompression R contacts hR).Label)
    (h : (G.contactCompression R contacts hR).graph.tail a = some (.inr e.val)) :
    a = depart hR e := by
  rw [(starts hR).tail_eq] at h
  apply (starts hR).equiv.injective
  change _ = (starts hR).equiv ((starts hR).equiv.symm _)
  rw [Equiv.apply_symm_apply]
  apply Subtype.ext
  cases hcase : ((starts hR).equiv a).val with
  | inl f =>
    rw [hcase,G.subdivided_tail_left] at h
    cases hf : G.tail f <;> simp [hf] at h
  | inr f =>
    rw [hcase,G.subdivided_tail_right] at h
    exact congrArg Sum.inr (Sum.inr.inj (Option.some.inj h))

noncomputable def arrive (e : ↥contacts) : (G.contactCompression R contacts hR).Label :=
  ((final hR).end_complete (.inl e.val) (G.contact_isReportEnd R contacts e)).choose

theorem arrive_last (e : ↥contacts) : (final hR).last (arrive hR e) = .inl e.val :=
  ((final hR).end_complete (.inl e.val) (G.contact_isReportEnd R contacts e)).choose_spec

theorem arrive_head (e : ↥contacts) :
    (G.contactCompression R contacts hR).graph.head (arrive hR e) = some (.inr e.val) := by
  rw [(final hR).head_eq,arrive_last]
  rfl

theorem head_unique (e : ↥contacts) (a : (G.contactCompression R contacts hR).Label)
    (h : (G.contactCompression R contacts hR).graph.head a = some (.inr e.val)) :
    a = arrive hR e := by
  let C := G.contactCompression R contacts hR
  let P := C.completions (G.contactAssignmentEquiv R contacts (Classical.choice hR))
  let x : C.graph.Arrival := ⟨a,h.trans_ne (Option.some_ne_none _)⟩
  let y : C.graph.Arrival := ⟨arrive hR e,(arrive_head hR e).trans_ne (Option.some_ne_none _)⟩
  have hx : (P.val.pair x).val = depart hR e :=
    tail_unique hR e _ ((P.val.atVertex x).trans h)
  have hy : (P.val.pair y).val = depart hR e :=
    tail_unique hR e _ ((P.val.atVertex y).trans (arrive_head hR e))
  exact congrArg Subtype.val (P.val.pair.injective (Subtype.ext (hx.trans hy.symm)))

noncomputable def site : ↥contacts ↪ (G.contactCompression R contacts hR).graph.OccupiedSite where
  toFun e := ⟨.inr e.val, fun he => he (depart hR e) (depart_tail hR e)⟩
  inj' := fun _ _ h => Subtype.ext (Sum.inr.inj (congrArg Subtype.val h))

theorem support_head_contact (e : ↥contacts) :
    (G.contactCompression R contacts hR).graph.supportGraph.head (arrive hR e) = some (site hR e) :=
  ((G.contactCompression R contacts hR).graph.support_head_iff _ _).mpr (arrive_head hR e)

theorem support_tail_contact (e : ↥contacts) :
    (G.contactCompression R contacts hR).graph.supportGraph.tail (depart hR e) = some (site hR e) :=
  ((G.contactCompression R contacts hR).graph.support_tail_iff _ _).mpr (depart_tail hR e)

theorem support_head_unique (e : ↥contacts) (a : (G.contactCompression R contacts hR).Label)
    (h : (G.contactCompression R contacts hR).graph.supportGraph.head a = some (site hR e)) :
    a = arrive hR e :=
  head_unique hR e a (((G.contactCompression R contacts hR).graph.support_head_iff _ _).mp h)

theorem support_tail_unique (e : ↥contacts) (a : (G.contactCompression R contacts hR).Label)
    (h : (G.contactCompression R contacts hR).graph.supportGraph.tail a = some (site hR e)) :
    a = depart hR e :=
  tail_unique hR e a (((G.contactCompression R contacts hR).graph.support_tail_iff _ _).mp h)

theorem support_contact_exit_card (e : ↥contacts) :
    Fintype.card ((G.contactCompression R contacts hR).graph.supportGraph.ExitArrow (site hR e)) = 1 := by
  classical
  let a : (G.contactCompression R contacts hR).graph.supportGraph.ExitArrow (site hR e) :=
    ⟨depart hR e,support_tail_contact hR e⟩
  letI : Unique ((G.contactCompression R contacts hR).graph.supportGraph.ExitArrow (site hR e)) :=
    ⟨⟨a⟩,fun b => Subtype.ext (support_tail_unique hR e b.val b.property)⟩
  exact Fintype.card_unique

/-- A report never erases the chosen midpoint, so its genuine
outgoing route starts on the second half of that precise arrow. -/
theorem depart_contracts (e : ↥contacts) :
    (contraction hR).label (.inr e.val) = depart hR e :=
  (contraction hR).head_contracts _ _ (depart_head hR e)

/-- Distinct original terminal paths remain distinct after adding the
specified contacts and contracting all other reports. -/
theorem terminalOf_depart (P : G.ReportCompletions R) (e : ↥contacts) :
    let C := G.contactCompression R contacts hR
    let A := G.contactAssignmentEquiv R contacts P
    let Q := C.completions A
    C.graph.terminalOf Q.val Q.property (depart hR e) =
      (contraction hR).label (.inr (G.terminalOf P.val P.property.1 e.val)) := by
  intro C A Q
  have h := G.subdivide_endsAt P.val (G.terminalOf_spec P.val P.property.1 e.val)
  have h' := (contraction hR).endsAt A h
  rw [depart_contracts hR e] at h'
  exact (C.graph.terminalOf_spec Q.val Q.property (depart hR e)).unique h'

end ContactCompression

end LorentzMirror.Retention.ArrowGraph
