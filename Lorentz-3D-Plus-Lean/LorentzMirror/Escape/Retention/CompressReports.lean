import LorentzMirror.Escape.Retention.CompressedTerminals
import Mathlib.Data.List.Chain

namespace LorentzMirror.Retention.ArrowGraph

universe u v

open scoped Classical

variable {V : Type v} {E : Type u} [DecidableEq V] [DecidableEq E] (G : ArrowGraph V E)

/-- A finite list of specified labelled arrival-to-departure transitions. -/
abbrev Reports := List (G.Arrival × G.Departure)

def RespectsReports (P : G.DirectedAssignment) (R : G.Reports) : Prop :=
  ∀ p ∈ R, P.pair p.1 = p.2

abbrev ReportCompletions (R : G.Reports) :=
  {P : G.DirectedAssignment // P.Acyclic G ∧ G.RespectsReports P R}

abbrev AcyclicAssignments := {P : G.DirectedAssignment // P.Acyclic G}

private theorem pinned_arrows_ne (P : G.DirectedAssignment) (hP : P.Acyclic G)
    (a : G.Arrival) (b : G.Departure) (h : P.pair a = b) : a.val ≠ b.val := by
  intro he
  have hs : P.next G a.val = some a.val := by
    unfold DirectedAssignment.next
    rw [dite_eq_right a.property]
    change some (P.pair a).val = some a.val
    rw [h,he]
  exact (Nat.lt_irrefl _ (sinkHeight_lt hP hs))

section Step

variable (s : G.Arrival) (e : G.Departure)
  (hne : s.val ≠ e.val) (he : G.tail e.val = G.head s.val)

private noncomputable def carryReport (p : G.Arrival × G.Departure) :
    Option ((G.compressGraph s e).Arrival × (G.compressGraph s e).Departure) :=
  if ha : p.1 = s then none else
    if hb : p.2 = e then none else
      some (G.compressArrival s e hne ⟨p.1,ha⟩, G.compressDeparture s e ⟨p.2,hb⟩)

private noncomputable def carryReports (R : G.Reports) : (G.compressGraph s e).Reports :=
  R.filterMap (G.carryReport s e hne)

private theorem report_imp_relabel (P : {P : G.DirectedAssignment // P.pair s = e})
    (p : G.Arrival × G.Departure) {q : (G.compressGraph s e).Arrival ×
      (G.compressGraph s e).Departure} (h : G.carryReport s e hne p = some q) :
    P.val.pair p.1 = p.2 ↔ ((G.compressAssignmentEquiv s e hne he) P).pair q.1 = q.2 := by
  by_cases ha : p.1 = s
  · simp [carryReport,ha] at h
  by_cases hb : p.2 = e
  · simp [carryReport,ha,hb] at h
  have hq : (G.compressArrival s e hne ⟨p.1,ha⟩, G.compressDeparture s e ⟨p.2,hb⟩) = q :=
    Option.some.inj (by simpa only [carryReport,dite_eq_right ha,dite_eq_right hb] using h)
  rw [← hq]
  change P.val.pair p.1 = p.2 ↔
    ((G.compressAssignmentEquiv s e hne he) P).pair (G.compressArrival s e hne ⟨p.1,ha⟩) =
      G.compressDeparture s e ⟨p.2,hb⟩
  rw [G.compressAssignment_pair s e hne he P ⟨p.1,ha⟩,
    (G.compressDeparture s e).injective.eq_iff]
  exact Iff.symm Subtype.ext_iff

private theorem carryReports_iff (R : G.Reports)
    (W : G.ReportCompletions ((s,e) :: R))
    (P : {P : G.DirectedAssignment // P.pair s = e}) :
    G.RespectsReports P.val R ↔
    (G.compressGraph s e).RespectsReports ((G.compressAssignmentEquiv s e hne he) P)
      (G.carryReports s e hne R) := by
  constructor
  · intro h q hq
    obtain ⟨p,hp,hr⟩ := List.mem_filterMap.mp hq
    exact (G.report_imp_relabel s e hne he P p hr).mp (h p hp)
  · intro h p hp
    have hW := W.property.2 p (List.mem_cons_of_mem _ hp)
    have hWe := W.property.2 (s,e) (List.mem_cons_self ..)
    by_cases ha : p.1 = s
    · exact (congrArg P.val.pair ha).trans
        (P.property.trans (hWe.symm.trans ((congrArg W.val.pair ha).symm.trans hW)))
    have hb : p.2 ≠ e := fun hb => ha (W.val.pair.injective (hW.trans (hb.trans hWe.symm)))
    let q := (G.compressArrival s e hne ⟨p.1,ha⟩,G.compressDeparture s e ⟨p.2,hb⟩)
    have hq : G.carryReport s e hne p = some q := by simp [carryReport,ha,hb,q]
    exact (G.report_imp_relabel s e hne he P p hq).mpr (h q (List.mem_filterMap.mpr ⟨p,hp,hq⟩))

private noncomputable def carryReportsEquiv (R : G.Reports)
    (W : G.ReportCompletions ((s,e) :: R)) :
    G.ReportCompletions ((s,e) :: R) ≃
      (G.compressGraph s e).ReportCompletions (G.carryReports s e hne R) :=
  (show G.ReportCompletions ((s,e) :: R) ≃
      {P : {P : G.DirectedAssignment // P.pair s = e ∧ P.Acyclic G} //
        G.RespectsReports P.val R} from
    { toFun := fun P => ⟨⟨P.val,P.property.2 (s,e) (List.mem_cons_self ..),P.property.1⟩,
        fun p hp => P.property.2 p (List.mem_cons_of_mem _ hp)⟩
      invFun := fun P => ⟨P.val.val,P.val.property.2,fun p hp => by
        rcases List.mem_cons.mp hp with rfl | hp
        · exact P.val.property.1
        · exact P.property p hp⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }).trans
    (((G.compressAcyclicEquiv s e hne he).subtypeEquiv
      (p := fun P => G.RespectsReports P.val R)
      (q := fun Q => (G.compressGraph s e).RespectsReports Q.val (G.carryReports s e hne R))
      fun P => G.carryReports_iff s e hne he R W ⟨P.val,P.property.1⟩).trans
      ⟨fun Q => ⟨Q.val.val,Q.val.property,Q.property⟩,
        fun Q => ⟨⟨Q.val,Q.property.1⟩,Q.property.2⟩,fun _ => rfl,fun _ => rfl⟩)

end Step

/-- Output of completely contracting a feasible finite report. It includes
labelled routes from the original graph and both directions of the
bijection with all acyclic assignments on the compressed graph. -/
structure ReportCompression (R : G.Reports) where
  Label : Type u
  decEqLabel : DecidableEq Label
  finiteLabel : Finite Label
  graph : ArrowGraph V Label
  route : Label → List E
  completions : G.ReportCompletions R ≃ graph.AcyclicAssignments

  source : G.Source ≃ graph.Source
  sink : G.Sink ≃ graph.Sink
  endsAt_iff : ∀ (P : G.ReportCompletions R) (a : G.Source) (b : G.Sink),
    EndsAt ((completions P).val.next graph) (source a).val (sink b).val ↔
      EndsAt (P.val.next G) a.val b.val

instance {R : G.Reports} (C : G.ReportCompression R) : DecidableEq C.Label := C.decEqLabel

instance {R : G.Reports} (C : G.ReportCompression R) : Finite C.Label := C.finiteLabel

noncomputable instance {R : G.Reports} (C : G.ReportCompression R) : Fintype C.Label :=
  Fintype.ofFinite C.Label

noncomputable instance {R : G.Reports} (C : G.ReportCompression R) :
    Fintype C.graph.AcyclicAssignments := by
  let _ : Finite C.graph.DirectedAssignment := Finite.of_injective
    (fun P : C.graph.DirectedAssignment => P.pair) (fun _ _ h => DirectedAssignment.ext_pair C.graph h)
  exact Fintype.ofFinite _

/-- Every fixed transition is contracted. The remaining constraints are
exactly acyclicity. The feasibility witness certifies the observed report
can occur; the graph and the route list are computed from the report. -/
noncomputable def compressReports {E : Type u} [DecidableEq E] [Finite E] (G : ArrowGraph V E)
    (R : G.Reports) (hW : Nonempty (G.ReportCompletions R)) : G.ReportCompression R :=
  match R with
  | [] =>
    ⟨E,inferInstance,inferInstance,G,fun a => [a],
      ⟨fun P => ⟨P.val,P.property.1⟩,
        fun P => ⟨P.val,P.property,fun _ hp => (List.not_mem_nil hp).elim⟩,
        fun _ => rfl,fun _ => rfl⟩, Equiv.refl _, Equiv.refl _, fun _ _ _ => Iff.rfl⟩
  | (s,e) :: R =>
    let W := Classical.choice hW
    let h : W.val.pair s = e := W.property.2 (s,e) (List.mem_cons_self ..)
    let hne := G.pinned_arrows_ne W.val W.property.1 s e h
    let he := (congrArg (fun b : G.Departure => G.tail b.val) h).symm.trans (W.val.atVertex s)
    let H := G.compressGraph s e
    let R' := G.carryReports s e hne R
    let ev := G.carryReportsEquiv s e hne he R W
    let Z := compressReports H R' ⟨ev W⟩
    ⟨Z.Label,Z.decEqLabel,Z.finiteLabel,Z.graph,
      fun a => (Z.route a).flatMap fun z => if z.val = s.val then [s.val,e.val] else [z.val],
      ev.trans Z.completions,
      (G.compressionSource s e).trans Z.source,(G.compressionSink s e hne).trans Z.sink,
      fun P a b => (Z.endsAt_iff (ev P) ((G.compressionSource s e) a) ((G.compressionSink s e hne) b)).trans
        (G.compression_endsAt_iff s e hne he
          ⟨P.val,P.property.2 (s,e) (List.mem_cons_self ..),P.property.1⟩ a b)⟩
termination_by R.length
decreasing_by
  exact Nat.lt_succ_of_le (List.length_filterMap_le _ _)

/-- A labelled route starts at an arrow which is not the departure in
any revealed transition. -/
def IsReportStart (R : G.Reports) (a : E) : Prop :=
  ∀ p ∈ R, p.2.val ≠ a

/-- A labelled route ends at an arrow which is not the arrival in
any revealed transition. -/
def IsReportEnd (R : G.Reports) (a : E) : Prop :=
  ∀ p ∈ R, p.1.val ≠ a

private theorem carry_isStart_iff (s : G.Arrival) (e : G.Departure)
    (hne : s.val ≠ e.val) (R : G.Reports) (W : G.ReportCompletions ((s,e) :: R))
    (a : {z : E // z ≠ e.val}) :
    (G.compressGraph s e).IsReportStart (G.carryReports s e hne R) a ↔
      G.IsReportStart ((s,e) :: R) a.val := by
  constructor
  · intro h p hp hpa
    rcases List.mem_cons.mp hp with rfl | hp
    · exact a.property hpa.symm
    have hpne : p.2 ≠ e := fun hh => a.property (hpa.symm.trans (congrArg Subtype.val hh))
    have hsne : p.1 ≠ s := by
      intro hh
      apply hpne
      have hw := W.property.2 p (List.mem_cons_of_mem _ hp)
      rw [hh] at hw
      exact hw.symm.trans (W.property.2 (s,e) (List.mem_cons_self ..))
    let q := (G.compressArrival s e hne ⟨p.1,hsne⟩,G.compressDeparture s e ⟨p.2,hpne⟩)
    have hq : q ∈ G.carryReports s e hne R :=
      List.mem_filterMap.mpr ⟨p,hp,by simp [q,carryReport,hsne,hpne]⟩
    exact h q hq (Subtype.ext hpa)
  · intro h q hq hqa
    obtain ⟨p,hp,hr⟩ := List.mem_filterMap.mp hq
    by_cases ha : p.1 = s
    · simp [carryReport,ha] at hr
    by_cases hb : p.2 = e
    · simp [carryReport,ha,hb] at hr
    have hq : (G.compressArrival s e hne ⟨p.1,ha⟩,G.compressDeparture s e ⟨p.2,hb⟩) = q :=
      Option.some.inj (by simpa only [carryReport,dite_eq_right ha,dite_eq_right hb] using hr)
    subst q
    exact h p (List.mem_cons_of_mem _ hp) (congrArg Subtype.val hqa)

private noncomputable def carryStartsEquiv (s : G.Arrival) (e : G.Departure)
    (hne : s.val ≠ e.val) (R : G.Reports) (W : G.ReportCompletions ((s,e) :: R)) :
    {a // (G.compressGraph s e).IsReportStart (G.carryReports s e hne R) a} ≃
      {a // G.IsReportStart ((s,e) :: R) a} where
  toFun a := ⟨a.val.val, (G.carry_isStart_iff s e hne R W a.val).mp a.property⟩
  invFun a :=
    let b : {z : E // z ≠ e.val} :=
      ⟨a.val, fun h => a.property (s,e) (List.mem_cons_self ..) h.symm⟩
    ⟨b, (G.carry_isStart_iff s e hne R W b).mpr a.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The compressed label is canonically identified by the first
unspliced arrow of its route. The first arrows are exactly the arrows
which have no incoming revealed pairing. -/
structure RouteStarts {R : G.Reports} (C : G.ReportCompression R) where
  equiv : C.Label ≃ {a // G.IsReportStart R a}
  head_eq : ∀ a, (C.route a).head? = some (equiv a).val
  tail_eq : ∀ a, C.graph.tail a = G.tail (equiv a).val
  source_eq : ∀ a : G.Source, (equiv (C.source a).val).val = a.val

noncomputable def compressReports_routeStarts {V : Type v} {E : Type u}
    [DecidableEq V] [DecidableEq E] [Finite E] (G : ArrowGraph V E)
    (R : G.Reports) (hW : Nonempty (G.ReportCompletions R)) :
    G.RouteStarts (G.compressReports R hW) :=
  match R with
  | [] => by
    rw [compressReports]
    exact ⟨⟨fun a => ⟨a, by simp [IsReportStart]⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩,
      fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  | (s,e) :: R => by
    let W := Classical.choice hW
    let h : W.val.pair s = e := W.property.2 (s,e) (List.mem_cons_self ..)
    let hne := G.pinned_arrows_ne W.val W.property.1 s e h
    let he := (congrArg (fun b : G.Departure => G.tail b.val) h).symm.trans (W.val.atVertex s)
    let H := G.compressGraph s e
    let R' := G.carryReports s e hne R
    let ev := G.carryReportsEquiv s e hne he R W
    let Z := compressReports H R' ⟨ev W⟩
    let I := compressReports_routeStarts H R' ⟨ev W⟩
    rw [compressReports]
    change G.RouteStarts
      ⟨Z.Label,Z.decEqLabel,Z.finiteLabel,Z.graph,
        fun a => (Z.route a).flatMap fun z => if z.val = s.val then [s.val,e.val] else [z.val],
        ev.trans Z.completions, (G.compressionSource s e).trans Z.source,
        (G.compressionSink s e hne).trans Z.sink, _⟩
    refine ⟨I.equiv.trans (G.carryStartsEquiv s e hne R W), ?_, ?_, ?_⟩
    · intro a
      have hh : (Z.route a).head? = some (I.equiv a).val := I.head_eq a
      obtain ⟨tl, htl⟩ := List.head?_eq_some_iff.mp hh
      change ((Z.route a).flatMap _).head? = some (I.equiv a).val.val
      rw [htl]
      by_cases hz : (I.equiv a).val.val = s.val <;> simp [hz]
    · exact I.tail_eq
    · intro a
      exact congrArg Subtype.val (I.source_eq (G.compressionSource s e a))
termination_by R.length
decreasing_by
  exact Nat.lt_succ_of_le (List.length_filterMap_le _ _)


private theorem carryReport_endpoints (s : G.Arrival) (e : G.Departure)
    (hne : s.val ≠ e.val) (p : G.Arrival × G.Departure)
    {q : (G.compressGraph s e).Arrival × (G.compressGraph s e).Departure}
    (h : G.carryReport s e hne p = some q) :
    (if q.1.val.val = s.val then e.val else q.1.val.val) = p.1.val ∧ q.2.val.val = p.2.val := by
  by_cases ha : p.1 = s
  · simp [carryReport, ha] at h
  by_cases hb : p.2 = e
  · simp [carryReport, ha, hb] at h
  obtain rfl : (G.compressArrival s e hne ⟨p.1,ha⟩, G.compressDeparture s e ⟨p.2,hb⟩) = q :=
    Option.some.inj (by simpa only [carryReport, dite_eq_right ha, dite_eq_right hb] using h)
  have ha' : p.1.val ≠ s.val := fun h => ha (Subtype.ext h)
  constructor
  · have hlabel := G.compressArrival_raw s e hne ⟨p.1,ha⟩
    rw [hlabel]
    by_cases h : p.1.val = e.val <;> simp [h, ha']
  · rfl

private theorem carry_isEnd_iff (s : G.Arrival) (e : G.Departure)
    (hne : s.val ≠ e.val) (R : G.Reports) (W : G.ReportCompletions ((s,e) :: R))
    (a : {z : E // z ≠ e.val}) :
    (G.compressGraph s e).IsReportEnd (G.carryReports s e hne R) a ↔
      G.IsReportEnd ((s,e) :: R) (if a.val = s.val then e.val else a.val) := by
  let last := if a.val = s.val then e.val else a.val
  have hlast : last ≠ s.val := by
    dsimp [last]
    split
    · exact Ne.symm hne
    · assumption
  have hcompress : (if last = e.val then s.val else last) = a.val := by
    by_cases ha : a.val = s.val
    · simp [last, ha]
    · simp [last, ha, a.property]
  constructor
  · intro h p hp heq
    change p.1.val = last at heq
    have hne₁ : p.1 ≠ s := fun hps => hlast (heq.symm.trans (congrArg Subtype.val hps))
    have hne₂ : p.2 ≠ e := by
      intro hpe
      apply hne₁
      apply W.val.pair.injective
      exact (W.property.2 p hp).trans (hpe.trans (W.property.2 (s,e) (List.mem_cons_self ..)).symm)
    have hp' : p ∈ R := by
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact (hne₁ rfl).elim
      · exact hp'
    let q := (G.compressArrival s e hne ⟨p.1,hne₁⟩, G.compressDeparture s e ⟨p.2,hne₂⟩)
    have hq : q ∈ G.carryReports s e hne R :=
      List.mem_filterMap.mpr ⟨p,hp',by simp [q,carryReport,hne₁,hne₂]⟩
    apply h q hq
    apply Subtype.ext
    change (G.compressArrival s e hne ⟨p.1,hne₁⟩).val.val = a.val
    rw [G.compressArrival_raw, heq, hcompress]
  · intro h q hq hqa
    obtain ⟨p,hp,hr⟩ := List.mem_filterMap.mp hq
    have hh := (G.carryReport_endpoints s e hne p hr).1
    exact h p (List.mem_cons_of_mem _ hp) (hh.symm.trans (by rw [hqa]))

/-- The last original label is the incoming port at the compressed head.
At sinks it retains the exact original boundary arrow, not merely its
terminal-site coordinate. -/
structure RouteFinal {R : G.Reports} (C : G.ReportCompression R) where
  last : C.Label → E
  last_eq : ∀ a, (C.route a).getLast? = some (last a)
  head_eq : ∀ a, C.graph.head a = G.head (last a)
  sink_eq : ∀ b : G.Sink, last (C.sink b).val = b.val
  end_unpinned : ∀ a, G.IsReportEnd R (last a)
  end_complete : ∀ x, G.IsReportEnd R x → ∃ a, last a = x

noncomputable def compressReports_routeFinal {V : Type v} {E : Type u}
    [DecidableEq V] [DecidableEq E] [Finite E] (G : ArrowGraph V E)
    (R : G.Reports) (hW : Nonempty (G.ReportCompletions R)) :
    G.RouteFinal (G.compressReports R hW) :=
  match R with
  | [] => by
    rw [compressReports]
    exact ⟨id, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun _ _ hp => (List.not_mem_nil hp).elim, fun x _ => ⟨x,rfl⟩⟩
  | (s,e) :: R => by
    let W := Classical.choice hW
    let h : W.val.pair s = e := W.property.2 (s,e) (List.mem_cons_self ..)
    let hne := G.pinned_arrows_ne W.val W.property.1 s e h
    let he := (congrArg (fun b : G.Departure => G.tail b.val) h).symm.trans (W.val.atVertex s)
    let H := G.compressGraph s e
    let R' := G.carryReports s e hne R
    let ev := G.carryReportsEquiv s e hne he R W
    let Z := compressReports H R' ⟨ev W⟩
    let I := compressReports_routeFinal H R' ⟨ev W⟩
    let expand (z : {a : E // a ≠ e.val}) := if z.val = s.val then [s.val,e.val] else [z.val]
    let last (z : {a : E // a ≠ e.val}) := if z.val = s.val then e.val else z.val
    rw [compressReports]
    change G.RouteFinal
      ⟨Z.Label,Z.decEqLabel,Z.finiteLabel,Z.graph,
        fun a => (Z.route a).flatMap expand,
        ev.trans Z.completions, (G.compressionSource s e).trans Z.source,
        (G.compressionSink s e hne).trans Z.sink, _⟩
    refine ⟨fun a => last (I.last a), ?_, ?_, ?_, ?_, ?_⟩
    · intro a
      have hh : (Z.route a).getLast? = some (I.last a) := I.last_eq a
      obtain ⟨pre, hp⟩ := List.getLast?_eq_some_iff.mp hh
      change ((Z.route a).flatMap expand).getLast? = some (last (I.last a))
      rw [hp, List.flatMap_append, List.flatMap_singleton]
      by_cases heq : (I.last a).val = s.val <;> simp [expand, last, heq]
    · intro a
      change Z.graph.head a = G.head (last (I.last a))
      rw [I.head_eq]
      by_cases h : (I.last a).val = s.val <;> simp [H, compressGraph, last, h]
    · intro b
      change last (I.last (Z.sink (G.compressionSink s e hne b)).val) = b.val
      rw [I.sink_eq]
      exact G.compressionSink_expand_final s e hne b
    · intro a
      exact (G.carry_isEnd_iff s e hne R W (I.last a)).1 (I.end_unpinned a)
    · intro x hx
      have hxs : x ≠ s.val := fun heq => hx (s,e) (List.mem_cons_self ..) heq.symm
      let y : {a : E // a ≠ e.val} :=
        ⟨if x = e.val then s.val else x,by split <;> assumption⟩
      have hlast : last y = x := by
        by_cases hxe : x = e.val
        · simp [last,y,hxe]
        · simp [last,y,hxe,hxs]
      have hy : H.IsReportEnd R' y := by
        apply (G.carry_isEnd_iff s e hne R W y).mpr
        change G.IsReportEnd ((s,e) :: R) (last y)
        rwa [hlast]
      obtain ⟨a,ha⟩ := I.end_complete y hy
      exact ⟨a,(congrArg last ha).trans hlast⟩
termination_by R.length
decreasing_by
  exact Nat.lt_succ_of_le (List.length_filterMap_le _ _)


/-- Adjacent elementary labels in one compressed route are joined by
one of the pinned physical reports. -/
def PinnedNext (R : G.Reports) (x y : E) : Prop :=
  ∃ p ∈ R, p.1.val = x ∧ p.2.val = y

private theorem expand_route_chain (s : G.Arrival) (e : G.Departure)
    (hne : s.val ≠ e.val) (R : G.Reports) (l : List {a : E // a ≠ e.val})
    (h : l.IsChain ((G.compressGraph s e).PinnedNext (G.carryReports s e hne R))) :
    (l.flatMap fun z => if z.val = s.val then [s.val,e.val] else [z.val]).IsChain
      (G.PinnedNext ((s,e) :: R)) := by
  classical
  let expand (z : {a : E // a ≠ e.val}) := if z.val = s.val then [s.val,e.val] else [z.val]
  let last (z : {a : E // a ≠ e.val}) := if z.val = s.val then e.val else z.val
  have hh (z : {a : E // a ≠ e.val}) : (expand z).head? = some z.val := by
    by_cases hz : z.val = s.val <;> simp [expand, hz]
  have hl (z : {a : E // a ≠ e.val}) : (expand z).getLast? = some (last z) := by
    by_cases hz : z.val = s.val <;> simp [expand, last, hz]
  have hc (z : {a : E // a ≠ e.val}) : (expand z).IsChain (G.PinnedNext ((s,e)::R)) := by
    by_cases hz : z.val = s.val
    · simp [expand, hz, List.isChain_cons_cons, PinnedNext]
    · simp [expand, hz]
  change (l.flatMap expand).IsChain _
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons]
    apply (hc a).append (ih h.tail)
    intro x hx y hy
    rw [hl] at hx
    have hx' : last a = x := Option.some.inj (Option.mem_def.mp hx)
    subst x
    cases l with
    | nil => simp at hy
    | cons b tail =>
      have hhb : ((b :: tail).flatMap expand).head? = some b.val := by
        rw [List.head?_flatMap]
        simp [hh]
      rw [hhb] at hy
      have hy' : b.val = y := Option.some.inj (Option.mem_def.mp hy)
      subst y
      obtain ⟨q, hq, hqa, hqb⟩ := h.rel_head? (by simp : b ∈ (b :: tail).head?)
      obtain ⟨p, hp, hcarry⟩ := List.mem_filterMap.mp hq
      have hp' := G.carryReport_endpoints s e hne p hcarry
      refine ⟨p, List.mem_cons_of_mem _ hp, ?_, ?_⟩
      · exact hp'.1.symm.trans (by simp [last, hqa])
      · exact hp'.2.symm.trans (congrArg Subtype.val hqb)

theorem compressReports_route_chain {V : Type v} {E : Type u}
    [DecidableEq V] [DecidableEq E] [Finite E] (G : ArrowGraph V E)
    (R : G.Reports) (hW : Nonempty (G.ReportCompletions R)) :
    ∀ a : (G.compressReports R hW).Label, ((G.compressReports R hW).route a).IsChain (G.PinnedNext R) :=
  match R with
  | [] => by rw [compressReports]; simp
  | (s,e) :: R => by
    let W := Classical.choice hW
    let h : W.val.pair s = e := W.property.2 (s,e) (List.mem_cons_self ..)
    let hne := G.pinned_arrows_ne W.val W.property.1 s e h
    let he := (congrArg (fun b : G.Departure => G.tail b.val) h).symm.trans (W.val.atVertex s)
    let H := G.compressGraph s e
    let R' := G.carryReports s e hne R
    let ev := G.carryReportsEquiv s e hne he R W
    let Z := compressReports H R' ⟨ev W⟩
    rw [compressReports]
    intro a
    exact G.expand_route_chain s e hne R (Z.route a)
      (compressReports_route_chain H R' ⟨ev W⟩ a)
termination_by R.length
decreasing_by
  exact Nat.lt_succ_of_le (List.length_filterMap_le _ _)

/-- Each original label is carried to the compressed arrow containing
it. A terminal reached from an arbitrary original label is carried
to the terminal reached from the containing arrow. -/
structure RouteContraction {R : G.Reports} (C : G.ReportCompression R) where
  label : E → C.Label
  head_contracts : ∀ a x, (C.route a).head? = some x → label x = a
  sink_contracts : ∀ b : G.Sink, label b.val = (C.sink b).val
  endsAt : ∀ (P : G.ReportCompletions R) {x y : E}, EndsAt (P.val.next G) x y →
    EndsAt ((C.completions P).val.next C.graph) (label x) (label y)

noncomputable def compressReports_routeContraction {V : Type v} {E : Type u}
    [DecidableEq V] [DecidableEq E] [Finite E] (G : ArrowGraph V E)
    (R : G.Reports) (hW : Nonempty (G.ReportCompletions R)) :
    G.RouteContraction (G.compressReports R hW) :=
  match R with
  | [] => by
    rw [compressReports]
    exact ⟨id, fun a x h => (Option.some.inj h).symm, fun _ => rfl, fun _ {_ _} h => h⟩
  | (s,e) :: R => by
    let W := Classical.choice hW
    let h : W.val.pair s = e := W.property.2 (s,e) (List.mem_cons_self ..)
    let hne := G.pinned_arrows_ne W.val W.property.1 s e h
    let he := (congrArg (fun b : G.Departure => G.tail b.val) h).symm.trans (W.val.atVertex s)
    let H := G.compressGraph s e
    let R' := G.carryReports s e hne R
    let ev := G.carryReportsEquiv s e hne he R W
    let Z := compressReports H R' ⟨ev W⟩
    let I := compressReports_routeContraction H R' ⟨ev W⟩
    let expand (z : {a : E // a ≠ e.val}) := if z.val = s.val then [s.val,e.val] else [z.val]
    rw [compressReports]
    change G.RouteContraction
      ⟨Z.Label,Z.decEqLabel,Z.finiteLabel,Z.graph,
        fun a => (Z.route a).flatMap expand,
        ev.trans Z.completions, (G.compressionSource s e).trans Z.source,
        (G.compressionSink s e hne).trans Z.sink, _⟩
    refine ⟨fun x => I.label (G.contractLabel s e hne x), ?_, ?_, ?_⟩
    · intro a x hx
      change ((Z.route a).flatMap expand).head? = some x at hx
      cases hz : Z.route a with
      | nil => simp [hz] at hx
      | cons z zs =>
        have hxz : z.val = x := by
          rw [hz,List.flatMap_cons] at hx
          by_cases heq : z.val = s.val
          · simpa [expand,heq] using hx
          · simpa [expand,heq] using hx
        change I.label (G.contractLabel s e hne x) = a
        rw [← hxz, G.contractLabel_of_ne s e hne z.property]
        exact I.head_contracts a z (by change (Z.route a).head? = some z; rw [hz]; rfl)
    · intro b
      exact I.sink_contracts (G.compressionSink s e hne b)
    · intro P x y hxy
      exact I.endsAt (ev P) (G.compression_endsAt_forward s e hne he
        ⟨P.val,P.property.2 (s,e) (List.mem_cons_self ..)⟩ hxy)
termination_by R.length
decreasing_by
  exact Nat.lt_succ_of_le (List.length_filterMap_le _ _)

end LorentzMirror.Retention.ArrowGraph
