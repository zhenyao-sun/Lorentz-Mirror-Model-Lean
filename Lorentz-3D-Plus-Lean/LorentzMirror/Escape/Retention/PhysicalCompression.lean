import LorentzMirror.Escape.Retention.PhysicalLaw
import LorentzMirror.Escape.Retention.CompressReports

namespace LorentzMirror.Retention.BoxOrientation

open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal

variable {d : ℕ} {region : Finset (Site d)} {cuts : Set (PhysicalBond d)}
  (B : BoxOrientation region cuts) (flags : ↥region → Bool)
  (known : ↥region → Port d → Option (Port d))

/-- The outward half-incidence reported as the partner of the given
half-incidence. The reporting information comes from blank sites and
from individually revealed partners. -/
def reportedPartner (a : State d) (ha : a.1 ∈ region) (b : State d) : Prop :=
  a.1 = b.1 ∧
    ((flags ⟨a.1,ha⟩ = false ∧ Matching.straight d a.2 = b.2) ∨
      known ⟨a.1,ha⟩ a.2 = some b.2)

private def incomingSpec (a : B.graph.Arrival) (b : B.graph.Departure) : Prop :=
  let i := B.arrivalPort a
  reportedPartner flags known i.val i.property.1 (B.departurePort b).val

private def outgoingSpec (a : B.graph.Arrival) (b : B.graph.Departure) : Prop :=
  let o := B.departurePort b
  reportedPartner flags known o.val o.property.1 (B.arrivalPort a).val

/-- The pins are obtained by inspecting both physical half-incidences.
Neither the unexposed matching nor an inactive completion is needed to
form this list. -/
noncomputable def physicalReports : B.graph.Reports :=
  (Finset.univ.filter fun p : B.graph.Arrival × B.graph.Departure =>
    B.incomingSpec flags known p.1 p.2 ∨ B.outgoingSpec flags known p.1 p.2).toList

private theorem mem_physicalReports (a : B.graph.Arrival) (b : B.graph.Departure) :
    (a,b) ∈ B.physicalReports flags known ↔
      B.incomingSpec flags known a b ∨ B.outgoingSpec flags known a b := by
  simp [physicalReports]

/-- At a blank arrival the realized physical continuation is one of
the reported transitions. It is therefore traversed by route
compression unless an inserted midpoint separates the two labels. -/
theorem pinnedNext_of_blank_arrival (ω : Environment d) (P : B.graph.DirectedAssignment)
    (hP : B.Realizes ω P)
    (hblank : ∀ i : region, flags i = false → ω i.val = Matching.straight d)
    (a : B.graph.Arrival) (ha : flags ⟨(B.arrivalPort a).val.1,(B.arrivalPort a).property.1⟩ = false) :
    B.graph.PinnedNext (B.physicalReports flags known) a.val (P.pair a).val := by
  refine ⟨(a,P.pair a),(B.mem_physicalReports flags known a (P.pair a)).mpr (Or.inl ?_),rfl,rfl⟩
  let i := B.arrivalPort a
  let o := B.departurePort (P.pair a)
  have he : localMate ω i.val = o.val := hP a
  change i.val.1 = o.val.1 ∧ _
  have hsite : (localMate ω i.val).1 = o.val.1 := congrArg (fun z : State d => z.1) he
  refine ⟨hsite,Or.inl ⟨ha,?_⟩⟩
  have hm := congrArg (fun z : State d => z.2) he
  change ω i.val.1 i.val.2 = o.val.2 at hm
  rwa [hblank ⟨_,i.property.1⟩ ha] at hm

/-- When only inactive pairs are disclosed, no report consumes an
active half-incidence at a marked site. Both physical line endpoints
at such a site therefore survive as report junctions. -/
theorem no_physicalReport_at_mark
    (ha : ∀ i v, v ∈ B.portMask i → known i v = none)
    (a : B.graph.Arrival) (b : B.graph.Departure) :
    (a,b) ∈ B.physicalReports flags known →
      flags ⟨(B.arrivalPort a).val.1,(B.arrivalPort a).property.1⟩ = false ∧
      flags ⟨(B.departurePort b).val.1,(B.departurePort b).property.1⟩ = false := by
  let i := B.arrivalPort a
  let o := B.departurePort b
  let x : ↥region := ⟨i.val.1,i.property.1⟩
  let y : ↥region := ⟨o.val.1,o.property.1⟩
  have hi : i.val.2 ∈ B.portMask x := i.property.2.1
  have ho : o.val.2 ∈ B.portMask y := o.property.2.1
  intro h
  change flags x = false ∧ flags y = false
  rcases (B.mem_physicalReports flags known a b).mp h with ⟨hsite,h⟩ | ⟨hsite,h⟩
  · have he : x = y := Subtype.ext hsite
    have hf : flags x = false := h.elim And.left (fun h => by
      change known x i.val.2 = some o.val.2 at h
      rw [ha x _ hi] at h
      cases h)
    exact ⟨hf,he ▸ hf⟩
  · have he : y = x := Subtype.ext hsite
    have hf : flags y = false := h.elim And.left (fun h => by
      change known y o.val.2 = some i.val.2 at h
      rw [ha y _ ho] at h
      cases h)
    exact ⟨he ▸ hf,hf⟩

theorem marked_departure_isReportStart
    (ha : ∀ i v, v ∈ B.portMask i → known i v = none)
    (b : B.graph.Departure)
    (hb : flags ⟨(B.departurePort b).val.1,(B.departurePort b).property.1⟩ = true) :
    B.graph.IsReportStart (B.physicalReports flags known) b.val := by
  rintro ⟨a,e⟩ he h
  obtain rfl : e = b := Subtype.ext h
  exact Bool.false_ne_true ((B.no_physicalReport_at_mark flags known ha a e he).2.symm.trans hb)

theorem marked_arrival_isReportEnd
    (ha : ∀ i v, v ∈ B.portMask i → known i v = none)
    (a : B.graph.Arrival)
    (hb : flags ⟨(B.arrivalPort a).val.1,(B.arrivalPort a).property.1⟩ = true) :
    B.graph.IsReportEnd (B.physicalReports flags known) a.val := by
  rintro ⟨e,b⟩ he h
  obtain rfl : e = a := Subtype.ext h
  exact Bool.false_ne_true ((B.no_physicalReport_at_mark flags known ha e b he).1.symm.trans hb)

private theorem activePairing_in (P : B.graph.DirectedAssignment) (a : B.graph.Arrival) :
    let w := B.arrivalPort a
    let i : ↥region := ⟨w.val.1,w.property.1⟩
    let v : B.portMask i := ⟨w.val.2,w.property.2.1⟩
    (i.val, (((B.localAssignmentEquiv.symm P).activePairing i).val v).val) =
      (B.departurePort (P.pair a)).val := by
  refine ((B.localAssignmentEquiv.symm P).activePairing_inward (B.arrivalPort a)).trans ?_
  change (B.departurePort (P.pair (B.arrivalPort.symm (B.arrivalPort a)))).val = _
  rw [Equiv.symm_apply_apply]

private theorem activePairing_out (P : B.graph.DirectedAssignment) (a : B.graph.Departure) :
    let w := B.departurePort a
    let i : ↥region := ⟨w.val.1,w.property.1⟩
    let v : B.portMask i := ⟨w.val.2,w.property.2.1⟩
    (i.val, (((B.localAssignmentEquiv.symm P).activePairing i).val v).val) =
      (B.arrivalPort (P.pair.symm a)).val := by
  refine ((B.localAssignmentEquiv.symm P).activePairing_outward (B.departurePort a)).trans ?_
  change (B.arrivalPort (P.pair.symm (B.departurePort.symm (B.departurePort a)))).val = _
  rw [Equiv.symm_apply_apply]

private theorem respects_of_activeReport {P : B.graph.DirectedAssignment}
    (h : B.ActiveReport flags known P) : B.graph.RespectsReports P (B.physicalReports flags known) := by
  rintro ⟨a,b⟩ hp
  rcases (B.mem_physicalReports flags known a b).mp hp with ⟨hi,hcase⟩ | ⟨ho,hcase⟩
  · let w := B.arrivalPort a
    let i : ↥region := ⟨w.val.1,w.property.1⟩
    let v : B.portMask i := ⟨w.val.2,w.property.2.1⟩
    apply B.departurePort.injective
    apply Subtype.ext
    rw [← B.activePairing_in P a]
    refine Prod.ext (x := (i.val,(((B.localAssignmentEquiv.symm P).activePairing i).val v).val))
      (y := (B.departurePort b).val) hi ?_
    rcases hcase with ⟨hblank,hh⟩ | hknown
    · exact ((h i v).1 hblank).trans hh
    · exact (h i v).2 _ hknown
  · apply P.pair.symm.injective
    rw [Equiv.symm_apply_apply]
    symm
    apply B.arrivalPort.injective
    apply Subtype.ext
    rw [← B.activePairing_out P b]
    let w := B.departurePort b
    let i : ↥region := ⟨w.val.1,w.property.1⟩
    let v : B.portMask i := ⟨w.val.2,w.property.2.1⟩
    refine Prod.ext (x := (i.val,(((B.localAssignmentEquiv.symm P).activePairing i).val v).val))
      (y := (B.arrivalPort a).val) ho ?_
    rcases hcase with ⟨hblank,hh⟩ | hknown
    · exact ((h i v).1 hblank).trans hh
    · exact (h i v).2 _ hknown

private theorem activeReport_of_respects {P W : B.graph.DirectedAssignment}
    (hW : B.ActiveReport flags known W) (h : B.graph.RespectsReports P (B.physicalReports flags known)) :
    B.ActiveReport flags known P := by
  intro i v
  by_cases ho : B.outward (i.val,v.val)
  · let b := B.departurePort.symm ⟨(i.val,v.val),i.property,v.property,ho⟩
    let a := W.pair.symm b
    have hw : (B.departurePort b).val = (i.val,v.val) := by simp [b]
    have hwr : (i.val, (((B.localAssignmentEquiv.symm W).activePairing i).val v).val) =
        (B.arrivalPort a).val := by
      exact (B.localAssignmentEquiv.symm W).activePairing_outward ⟨(i.val,v.val),i.property,v.property,ho⟩
    have hpr : (i.val, (((B.localAssignmentEquiv.symm P).activePairing i).val v).val) =
        (B.arrivalPort (P.pair.symm b)).val := by
      exact (B.localAssignmentEquiv.symm P).activePairing_outward ⟨(i.val,v.val),i.property,v.property,ho⟩
    have pair_eq (hp : B.outgoingSpec flags known a b) :
        (((B.localAssignmentEquiv.symm P).activePairing i).val v).val =
          (((B.localAssignmentEquiv.symm W).activePairing i).val v).val := by
      have he := h (a,b) ((B.mem_physicalReports flags known a b).mpr (Or.inr hp))
      have he' : P.pair.symm b = a := (congrArg P.pair.symm he).symm.trans (P.pair.symm_apply_apply a)
      rw [he', ← hwr] at hpr
      exact congrArg Prod.snd hpr
    constructor
    · intro hblank
      refine (pair_eq ?_).trans ((hW i v).1 hblank)
      change reportedPartner flags known (B.departurePort b).val _ (B.arrivalPort a).val
      have hi : (⟨(B.departurePort b).val.1,(B.departurePort b).property.1⟩ : ↥region) = i :=
        Subtype.ext (congrArg Prod.fst hw)
      unfold reportedPartner
      rw [hi,hw,← hwr]
      exact ⟨rfl,Or.inl ⟨hblank,((hW i v).1 hblank).symm⟩⟩
    · intro u hu
      refine (pair_eq ?_).trans ((hW i v).2 u hu)
      change reportedPartner flags known (B.departurePort b).val _ (B.arrivalPort a).val
      have hi : (⟨(B.departurePort b).val.1,(B.departurePort b).property.1⟩ : ↥region) = i :=
        Subtype.ext (congrArg Prod.fst hw)
      unfold reportedPartner
      rw [hi,hw,← hwr,(hW i v).2 u hu]
      exact ⟨rfl,Or.inr hu⟩
  · let a := B.arrivalPort.symm ⟨(i.val,v.val),i.property,v.property,ho⟩
    let b := W.pair a
    have hw : (B.arrivalPort a).val = (i.val,v.val) := by simp [a]
    have hwr : (i.val, (((B.localAssignmentEquiv.symm W).activePairing i).val v).val) =
        (B.departurePort b).val := by
      exact (B.localAssignmentEquiv.symm W).activePairing_inward ⟨(i.val,v.val),i.property,v.property,ho⟩
    have hpr : (i.val, (((B.localAssignmentEquiv.symm P).activePairing i).val v).val) =
        (B.departurePort (P.pair a)).val := by
      exact (B.localAssignmentEquiv.symm P).activePairing_inward ⟨(i.val,v.val),i.property,v.property,ho⟩
    have pair_eq (hp : B.incomingSpec flags known a b) :
        (((B.localAssignmentEquiv.symm P).activePairing i).val v).val =
          (((B.localAssignmentEquiv.symm W).activePairing i).val v).val := by
      have he := h (a,b) ((B.mem_physicalReports flags known a b).mpr (Or.inl hp))
      change P.pair a = b at he
      rw [he, ← hwr] at hpr
      exact congrArg Prod.snd hpr
    constructor
    · intro hblank
      refine (pair_eq ?_).trans ((hW i v).1 hblank)
      change reportedPartner flags known (B.arrivalPort a).val _ (B.departurePort b).val
      have hi : (⟨(B.arrivalPort a).val.1,(B.arrivalPort a).property.1⟩ : ↥region) = i :=
        Subtype.ext (congrArg Prod.fst hw)
      unfold reportedPartner
      rw [hi,hw,← hwr]
      exact ⟨rfl,Or.inl ⟨hblank,((hW i v).1 hblank).symm⟩⟩
    · intro u hu
      refine (pair_eq ?_).trans ((hW i v).2 u hu)
      change reportedPartner flags known (B.arrivalPort a).val _ (B.departurePort b).val
      have hi : (⟨(B.arrivalPort a).val.1,(B.arrivalPort a).property.1⟩ : ↥region) = i :=
        Subtype.ext (congrArg Prod.fst hw)
      unfold reportedPartner
      rw [hi,hw,← hwr,(hW i v).2 u hu]
      exact ⟨rfl,Or.inr hu⟩

/-- Blank-site and individually reported physical pairings are equivalent
to the finite list of pins, in both directions, whenever the report is
feasible. -/
theorem activeReport_iff_physicalReports
    (hW : Nonempty (B.ActiveCompletions flags known)) (P : B.graph.DirectedAssignment) :
    B.ActiveReport flags known P ↔ B.graph.RespectsReports P (B.physicalReports flags known) :=
  ⟨B.respects_of_activeReport flags known,
    B.activeReport_of_respects flags known (Classical.choice hW).property.2⟩

noncomputable def activeReportsEquiv (hW : Nonempty (B.ActiveCompletions flags known)) :
    B.ActiveCompletions flags known ≃ B.graph.ReportCompletions (B.physicalReports flags known) :=
  (Equiv.refl _).subtypeEquiv (p := fun P => P.Acyclic B.graph ∧ B.ActiveReport flags known P)
    (q := fun P => P.Acyclic B.graph ∧ B.graph.RespectsReports P (B.physicalReports flags known))
    fun P => and_congr_right fun _ => B.activeReport_iff_physicalReports flags known hW P

/-- The compressed graph and its routes are determined by the unsigned
physical report together with the observed arrow directions. Feasibility
is used as a proposition. -/
noncomputable def physicalCompression (hW : Nonempty (B.ActiveCompletions flags known)) :
    B.graph.ReportCompression (B.physicalReports flags known) :=
  B.graph.compressReports (B.physicalReports flags known)
    ⟨B.activeReportsEquiv flags known hW (Classical.choice hW)⟩

noncomputable def compressedCompletionsEquiv (hW : Nonempty (B.ActiveCompletions flags known)) :
    B.ActiveCompletions flags known ≃ (B.physicalCompression flags known hW).graph.AcyclicAssignments :=
  (B.activeReportsEquiv flags known hW).trans (B.physicalCompression flags known hW).completions


/-- A feasible reported box is indexed by the full acyclic assignment
space of its completely compressed graph, and by inactive matchings. -/
noncomputable def compressedPhysicalProfile (hW : Nonempty (B.ActiveCompletions flags known)) :
    ((B.physicalCompression flags known hW).graph.AcyclicAssignments ×
      B.InactiveCompletions flags known) ↪ MarkedProfile (↥region) d :=
  (((B.compressedCompletionsEquiv flags known hW).symm.toEmbedding).prodMap
    (Function.Embedding.refl _)).trans (B.physicalProfile flags known)

theorem mem_compressedPhysicalProfile_iff (hW : Nonempty (B.ActiveCompletions flags known))
    (w : MarkedProfile (↥region) d) :
    w ∈ Finset.univ.map (B.compressedPhysicalProfile flags known hW) ↔
      B.ObservedProfile flags known w := by
  rw [← B.mem_physicalProfile_iff flags known]
  constructor
  · intro h
    obtain ⟨⟨Q,I⟩,_,rfl⟩ := Finset.mem_map.mp h
    exact Finset.mem_map.mpr ⟨((B.compressedCompletionsEquiv flags known hW).symm Q,I),
      Finset.mem_univ _,rfl⟩
  · intro h
    obtain ⟨⟨P,I⟩,_,rfl⟩ := Finset.mem_map.mp h
    refine Finset.mem_map.mpr ⟨((B.compressedCompletionsEquiv flags known hW) P,I),
      Finset.mem_univ _,?_⟩
    change B.physicalProfile flags known ((B.compressedCompletionsEquiv flags known hW).symm
      ((B.compressedCompletionsEquiv flags known hW) P), I) = _
    rw [Equiv.symm_apply_apply]

/-- The conditional finite marked-profile law is uniform on *all*
acyclic assignments of the reported compressed graph. -/
theorem compressedPhysicalProfile_cond (p : ℝ) (hW : Nonempty (B.ActiveCompletions flags known))
    (D : Finset (B.physicalCompression flags known hW).graph.AcyclicAssignments)
    (hpos : markedProfileLaw (↥region) d p
      (Finset.univ.map (B.compressedPhysicalProfile flags known hW)) ≠ 0) :
    (markedProfileLaw (↥region) d p)[
      (↑((D ×ˢ (Finset.univ : Finset (B.InactiveCompletions flags known))).map
        (B.compressedPhysicalProfile flags known hW)) : Set (MarkedProfile (↥region) d)) |
      (↑(Finset.univ.map (B.compressedPhysicalProfile flags known hW)) : Set (MarkedProfile (↥region) d))] =
      (D.card : ℝ≥0∞) /
        (Fintype.card (B.physicalCompression flags known hW).graph.AcyclicAssignments : ℝ≥0∞) := by
  refine markedProfileLaw_cond_product p (flags := flags)
    (B.compressedPhysicalProfile flags known hW) ?_ D hpos
  intro x
  exact B.physicalProfile_respectsMarks flags known
    ((B.compressedCompletionsEquiv flags known hW).symm x.1,x.2)


/-- Every physical report lies outside the marked kept core. Its arrival
and departure are ports at the same physical vertex. -/
theorem report_outside_core (core : Finset (Site d))
    (hmarked : ∀ x : region, x.val ∈ core → flags x = true)
    (hknown : ∀ (x : region) v, (known x v).isSome ↔ x.val ∉ core)
    {a : B.graph.Arrival} {b : B.graph.Departure}
    (hp : (a,b) ∈ B.physicalReports flags known) :
    (B.arrivalPort a).val.1 = (B.departurePort b).val.1 ∧ (B.arrivalPort a).val.1 ∉ core := by
  rcases (B.mem_physicalReports flags known a b).mp hp with ⟨heq,⟨hflag, _⟩ | hsome⟩ |
      ⟨heq,⟨hflag, _⟩ | hsome⟩
  · exact ⟨heq, fun hc => Bool.noConfusion (hflag.symm.trans (hmarked ⟨_, (B.arrivalPort a).property.1⟩ hc))⟩
  · exact ⟨heq, (hknown ⟨_, (B.arrivalPort a).property.1⟩ _).1
      (Option.isSome_iff_exists.mpr ⟨_, hsome⟩)⟩
  · refine ⟨heq.symm, fun hc => ?_⟩
    have hd : (B.departurePort b).val.1 ∈ core := by rwa [heq]
    exact Bool.noConfusion (hflag.symm.trans (hmarked ⟨_, (B.departurePort b).property.1⟩ hd))
  · refine ⟨heq.symm, fun hc => ?_⟩
    have hd : (B.departurePort b).val.1 ∈ core := by rwa [heq]
    exact (hknown ⟨_, (B.departurePort b).property.1⟩ _).1
      (Option.isSome_iff_exists.mpr ⟨_, hsome⟩) hd

/-- A physical report prescribes the actual matching partner whenever
blank sites and the specified known partners agree with the field. -/
theorem report_matching (ω : Environment d)
    (hblank : ∀ x : region, flags x = false → ω x.val = Matching.straight d)
    (hhonest : ∀ (x : region) v w, known x v = some w → ω x.val v = w)
    {a : B.graph.Arrival} {b : B.graph.Departure}
    (hp : (a,b) ∈ B.physicalReports flags known) :
    ω (B.arrivalPort a).val.1 (B.arrivalPort a).val.2 = (B.departurePort b).val.2 := by
  let i := B.arrivalPort a
  let o := B.departurePort b
  rcases (B.mem_physicalReports flags known a b).mp hp with
    ⟨_,⟨hf,hp⟩ | hp⟩ | ⟨heq,⟨hf,hp⟩ | hp⟩
  · rw [hblank ⟨i.val.1,i.property.1⟩ hf]
    exact hp
  · exact hhonest ⟨i.val.1,i.property.1⟩ _ _ hp
  · have hw : ω o.val.1 o.val.2 = i.val.2 := by
      rw [hblank ⟨o.val.1,o.property.1⟩ hf]
      exact hp
    have heq' : o.val.1 = i.val.1 := heq
    rw [heq'] at hw
    change ω i.val.1 i.val.2 = o.val.2
    rw [← hw]
    exact (ω i.val.1).property.1 o.val.2
  · have hw : ω o.val.1 o.val.2 = i.val.2 := hhonest ⟨o.val.1,o.property.1⟩ _ _ hp
    have heq' : o.val.1 = i.val.1 := heq
    rw [heq'] at hw
    change ω i.val.1 i.val.2 = o.val.2
    rw [← hw]
    exact (ω i.val.1).property.1 o.val.2

/-- The report starts are exactly boundary sources and departures whose
physical site is kept. Every port at a forgotten site is reported; no
port at a kept marked site is reported. -/
theorem isReportStart_iff_kept (core : Finset (Site d))
    (hmarked : ∀ x : region, x.val ∈ core → flags x = true)
    (hknown : ∀ (x : region) v, (known x v).isSome ↔ x.val ∉ core)
    (P : B.graph.DirectedAssignment) (hP : B.ActiveReport flags known P) (e : B.Label) :
    B.graph.IsReportStart (B.physicalReports flags known) e ↔
      ∀ x, B.graph.tail e = some x → x ∈ core := by
  constructor
  · intro hs x hx
    by_contra hc
    let b : B.graph.Departure := ⟨e, by rw [hx]; simp⟩
    let a := P.pair.symm b
    let z := B.departurePort b
    have htail := B.tail_departurePort b
    change B.graph.tail e = _ at htail
    have hz : z.val.1 = x := Option.some.inj (htail.symm.trans hx)
    have hsite : z.val.1 ∉ core := hz.symm ▸ hc
    have hk := (hknown ⟨z.val.1,z.property.1⟩ z.val.2).2 hsite
    have hex : ∃ v, known ⟨z.val.1,z.property.1⟩ z.val.2 = some v :=
      Option.isSome_iff_exists.mp hk
    obtain ⟨v,hv⟩ := hex
    have ho := hP ⟨z.val.1,z.property.1⟩ ⟨z.val.2,z.property.2.1⟩
    have hae := B.activePairing_out P b
    have hh := (B.mem_physicalReports flags known a b).mpr (Or.inr (by
      change reportedPartner flags known z.val z.property.1 (B.arrivalPort a).val
      unfold reportedPartner
      have hv' := ho.2 v hv
      rw [← hae]
      exact ⟨rfl, Or.inr (by rwa [hv'])⟩))
    exact hs (a,b) hh rfl
  · intro h p hp hep
    rcases p with ⟨a,b⟩
    obtain ⟨hs,hc⟩ := B.report_outside_core flags known core hmarked hknown hp
    exact hc (hs.symm ▸ h _ (hep ▸ B.tail_departurePort b))

/-- The last arrow of a compressed route arrives at a kept site or
at an actual terminal. -/
theorem isReportEnd_iff_kept (core : Finset (Site d))
    (hmarked : ∀ x : region, x.val ∈ core → flags x = true)
    (hknown : ∀ (x : region) v, (known x v).isSome ↔ x.val ∉ core)
    (P : B.graph.DirectedAssignment) (hP : B.ActiveReport flags known P) (e : B.Label) :
    B.graph.IsReportEnd (B.physicalReports flags known) e ↔
      ∀ x, B.graph.head e = some x → x ∈ core := by
  constructor
  · intro hs x hx
    by_contra hc
    let a : B.graph.Arrival := ⟨e, by rw [hx]; simp⟩
    let b := P.pair a
    let z := B.arrivalPort a
    have hhead := B.head_arrivalPort a
    change B.graph.head e = _ at hhead
    have hz : z.val.1 = x := Option.some.inj (hhead.symm.trans hx)
    have hsite : z.val.1 ∉ core := hz.symm ▸ hc
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp ((hknown ⟨z.val.1,z.property.1⟩ z.val.2).2 hsite)
    have hi := hP ⟨z.val.1,z.property.1⟩ ⟨z.val.2,z.property.2.1⟩
    have hae := B.activePairing_in P a
    have hh := (B.mem_physicalReports flags known a b).mpr (Or.inl (by
      change reportedPartner flags known z.val z.property.1 (B.departurePort b).val
      unfold reportedPartner
      have hv' := hi.2 v hv
      rw [← hae]
      exact ⟨rfl, Or.inr (by rwa [hv'])⟩))
    exact hs (a,b) hh rfl
  · intro h p hp hep
    rcases p with ⟨a,b⟩
    exact (B.report_outside_core flags known core hmarked hknown hp).2
      (h _ (hep ▸ B.head_arrivalPort a))

end LorentzMirror.Retention.BoxOrientation
