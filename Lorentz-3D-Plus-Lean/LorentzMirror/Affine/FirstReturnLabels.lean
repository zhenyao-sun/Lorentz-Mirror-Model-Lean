import LorentzMirror.Moments.PhysicalExposureBridge
import LorentzMirror.Escape.Retention.FairPhysicalExposure

namespace LorentzMirror.Moments.CutVolume

open Retention

variable {d : ℕ} (V : CutVolume d) (ω : Environment d) (s : V.PathSigns ω) (core : Finset (Site d))
variable (flags : V.sites → Bool)
  (hblank : ∀ x, flags x = false → ω x.val = Matching.straight d)
  (hcore : ∀ x : V.sites, x.val ∈ core → flags x = true)

local notation "B" => V.exposureBoxOrientation ω s
local notation "C" => V.exposureCompression ω s core flags hblank

include hblank hcore in
/-- Elementary departure labels of the exposure start a physical
first-return jump exactly when the departure is terminal or at the kept
core. The stopping test keeps the physical terminal dart itself. -/
theorem elementary_reportStart_iff_stop (e : (B).Label) :
    (B).graph.IsReportStart ((B).physicalReports flags (V.exposureKnown ω core)) e ↔
      (V.alternating ω core).turn (V.elementaryLabelDart ω s e) = V.elementaryLabelDart ω s e := by
  let W := Classical.choice (V.exposure_feasible ω s core flags hblank)
  have hk (x : V.sites) (v : Port d) : (V.exposureKnown ω core x v).isSome ↔ x.val ∉ core := by
    classical
    by_cases hx : x.val ∈ core <;> simp [exposureKnown, hx]
  rw [(B).isReportStart_iff_kept flags (V.exposureKnown ω core) core hcore hk W.val W.property.2]
  classical
  cases e with
  | inr e =>
    constructor
    · intro _
      apply Subtype.ext
      rfl
    · intro _ x hx
      change none = some x at hx
      contradiction
  | inl e =>
    have hh : (∀ x, (B).graph.tail (.inl e) = some x → x ∈ core) ↔ e.val.1 ∈ core := by simp [BoxOrientation.graph]
    rw [hh, Subtype.ext_iff]
    change _ ↔ V.exposedTurn ω core (.inl (⟨e.val.1, e.property.1⟩, e.val.2)) =
      .inl (⟨e.val.1, e.property.1⟩, e.val.2)
    -- The equivalence is oriented from being a core departure to being a stop.
    by_cases h : e.val.1 ∈ core
    · simp [exposedTurn, h]
    · have hne := (ω e.val.1).property.2 e.val.2
      simp [exposedTurn, scatter, h, hne]

/-- Retagging an elementary arrow by its stopping dart preserves the
chosen full physical path orientation. -/
def startLabelToJump
    (e : {a : (B).Label // (B).graph.IsReportStart ((B).physicalReports flags (V.exposureKnown ω core)) a}) :
    V.Arrow ω core (V.orientationFromSigns ω core s) :=
  ⟨⟨V.elementaryLabelDart ω s e.val, (V.elementary_reportStart_iff_stop ω s core flags hblank hcore e.val).1 e.property⟩,
    V.elementaryLabelDart_forward ω s e.val⟩

/-- The departure label determines the first-return jump uniquely. Every
forward physical first-return jump, including a direct terminal jump,
has its elementary start label in the exposure. -/
noncomputable def startLabelJumpEquiv :
    {a : (B).Label // (B).graph.IsReportStart ((B).physicalReports flags (V.exposureKnown ω core)) a} ≃
      V.Arrow ω core (V.orientationFromSigns ω core s) := by
  apply Equiv.ofBijective (V.startLabelToJump ω s core flags hblank hcore)
  refine ⟨?_, ?_⟩
  · intro a b he
    apply Subtype.ext
    apply V.elementaryArrow_injective ω s
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun e : V.Arrow ω core (V.orientationFromSigns ω core s) => e.val.val) he
  · intro j
    let elem : V.Arrow ω V.sites (V.orientationFromSigns ω V.sites s) :=
      ⟨V.elementaryJump ω j.val.val, j.property⟩
    obtain ⟨e, he⟩ := V.elementaryArrow_surjective ω s elem
    have hd : V.elementaryLabelDart ω s e = j.val.val :=
      congrArg (fun a : V.Arrow ω V.sites (V.orientationFromSigns ω V.sites s) => a.val.val) he
    have hs := (V.elementary_reportStart_iff_stop ω s core flags hblank hcore e).2
      (by rw [hd]; exact j.val.property)
    exact ⟨⟨e, hs⟩, Subtype.ext (Subtype.ext hd)⟩

noncomputable def exposureRouteStarts : (B).graph.RouteStarts C := by
  classical
  exact (B).graph.compressReports_routeStarts _ _

/-- Actual selected first-return arrows correspond bijectively to the
labels of the fair compressed graph. The correspondence uses the initial
physical dart, retaining its terminal identity and its orientation. -/
noncomputable def exposureJumpLabelEquiv :
    (C).Label ≃ V.Arrow ω core (V.orientationFromSigns ω core s) :=
  (V.exposureRouteStarts ω s core flags hblank).equiv.trans
    (V.startLabelJumpEquiv ω s core flags hblank hcore)


theorem exposureJumpLabel_first (e : (C).Label) :
    ((C).route e).head? = some
      ((V.startLabelJumpEquiv ω s core flags hblank hcore).symm
        (V.exposureJumpLabelEquiv ω s core flags hblank hcore e)).val := by
  simpa [exposureJumpLabelEquiv] using (V.exposureRouteStarts ω s core flags hblank).head_eq e

theorem exposureJumpLabel_dart (e : (C).Label) :
    (V.exposureJumpLabelEquiv ω s core flags hblank hcore e).val.val =
      V.elementaryLabelDart ω s ((V.exposureRouteStarts ω s core flags hblank).equiv e).val := rfl

theorem exposureJumpLabel_tail_site (e : (C).Label) :
    V.vertexSite (V.tail ω core (V.exposureJumpLabelEquiv ω s core flags hblank hcore e).val) =
      (C).graph.tail e := by
  rw [(V.exposureRouteStarts ω s core flags hblank).tail_eq]
  exact V.elementaryLabel_tail_site ω s ((V.exposureRouteStarts ω s core flags hblank).equiv e).val

/-- The incoming port of a reported elementary label is its actual crossing
partner, including the inward crossing from a cut terminal. -/
theorem elementaryLabel_cross_arrival (a : (B).graph.Arrival) :
    V.cross (V.elementaryLabelDart ω s a.val).val =
      .inl (⟨((B).arrivalPort a).val.1, ((B).arrivalPort a).property.1⟩,
        ((B).arrivalPort a).val.2) := by
  classical
  rcases a with ⟨a, ha⟩
  cases a with
  | inr a => rfl
  | inl a =>
    let x : V.PortAt := (⟨a.val.1,a.property.1⟩,a.val.2)
    change V.cross (.inl x) = _
    have hk : physicalBond x.state ∈ keptBonds V.sites V.cuts := by
      by_contra hn
      change physicalBond a.val ∉ keptBonds V.sites V.cuts at hn
      change (if physicalBond a.val ∈ keptBonds V.sites V.cuts
        then some (reverseState a.val).1 else none) ≠ none at ha
      exact ha (ite_eq_right hn)
    rw [cross, dite_eq_right (mt (V.terminated_iff_not_kept x).1 (not_not_intro hk))]
    rfl

theorem elementaryLabel_departure (a : (B).graph.Departure) :
    (V.elementaryLabelDart ω s a.val).val =
      .inl (⟨((B).departurePort a).val.1, ((B).departurePort a).property.1⟩,
        ((B).departurePort a).val.2) := by
  rcases a with ⟨a, ha⟩
  cases a with
  | inl a => rfl
  | inr a => exact (ha rfl).elim

private theorem exposureKnown_isSome (x : V.sites) (v : Port d) :
    (V.exposureKnown ω core x v).isSome ↔ x.val ∉ core := by
  classical
  by_cases hx : x.val ∈ core <;> simp [exposureKnown, hx]

include hblank hcore in
/-- The physical step continues through each pinned report. The destination
dart of that step is outside the core, hence is not yet a first-return stop. -/
theorem exposure_pinned_step {e f : (B).Label}
    (hp : (B).graph.PinnedNext ((B).physicalReports flags (V.exposureKnown ω core)) e f) :
    let A := V.alternating ω core
    A.step (V.elementaryLabelDart ω s e) = V.elementaryLabelDart ω s f ∧
      A.turn (V.elementaryLabelDart ω s f) ≠ V.elementaryLabelDart ω s f := by
  classical
  obtain ⟨⟨a,b⟩, hp, rfl, rfl⟩ := hp
  have ⟨hs, ho⟩ := (B).report_outside_core flags (V.exposureKnown ω core) core hcore
    (V.exposureKnown_isSome ω core) hp
  let i := (B).arrivalPort a
  let o := (B).departurePort b
  have hm : ω i.val.1 i.val.2 = o.val.2 :=
    (B).report_matching flags (V.exposureKnown ω core) ω hblank (by
      intro x v w hw
      by_cases hx : x.val ∈ core <;> simp [exposureKnown, hx] at hw
      exact hw) hp
  have ho' : o.val.1 ∉ core := by rw [← hs]; exact ho
  constructor
  · apply Subtype.ext
    change V.exposedTurn ω core (V.cross (V.elementaryLabelDart ω s a.val).val) = _
    rw [V.elementaryLabel_cross_arrival ω s a, V.elementaryLabel_departure ω s b]
    simp only [exposedTurn, ho, ite_false, scatter]
    exact congrArg Sum.inl (Prod.ext (Subtype.ext hs) hm)
  · intro h
    have hd := congrArg Subtype.val h
    change V.exposedTurn ω core (V.elementaryLabelDart ω s b.val).val = _ at hd
    rw [V.elementaryLabel_departure ω s b] at hd
    change V.exposedTurn ω core (.inl (⟨o.val.1,o.property.1⟩,o.val.2)) = _ at hd
    simp only [exposedTurn, ite_eq_right ho', scatter] at hd
    have he := congrArg Prod.snd (Sum.inl.inj hd)
    exact (ω o.val.1).property.2 o.val.2 he

noncomputable def exposureRouteFinal : (B).graph.RouteFinal (C) := by
  classical
  exact (B).graph.compressReports_routeFinal _ _

include hblank hcore in
/-- The last elementary arrow is at a physical stopping cross. At a
terminal it is the actual terminal dart rather than a site surrogate. -/
theorem elementary_reportEnd_cross_stop (e : (B).Label)
    (he : (B).graph.IsReportEnd ((B).physicalReports flags (V.exposureKnown ω core)) e) :
    let A := V.alternating ω core
    A.turn (A.cross (V.elementaryLabelDart ω s e)) = A.cross (V.elementaryLabelDart ω s e) := by
  classical
  let W := Classical.choice (V.exposure_feasible ω s core flags hblank)
  have h := ((B).isReportEnd_iff_kept flags (V.exposureKnown ω core) core hcore
    (V.exposureKnown_isSome ω core) W.val W.property.2 e).1 he
  apply Subtype.ext
  change V.exposedTurn ω core (V.cross (V.elementaryLabelDart ω s e).val) = _
  by_cases hh : (B).graph.head e = none
  · cases e with
    | inr a =>
      change some a.val.val.1 = none at hh
      contradiction
    | inl a =>
      let x : V.PortAt := (⟨a.val.1,a.property.1⟩,a.val.2)
      have ht : V.IsTerminated x := by
        apply (V.terminated_iff_not_kept x).2
        intro hk
        change physicalBond a.val ∈ keptBonds V.sites V.cuts at hk
        change (if physicalBond a.val ∈ keptBonds V.sites V.cuts
          then some (reverseState a.val).1 else none) = none at hh
        rw [ite_eq_left hk] at hh
        contradiction
      change V.exposedTurn ω core (V.cross (.inl x)) = V.cross (.inl x)
      rw [cross, dite_eq_left ht]
      rfl
  · let a : (B).graph.Arrival := ⟨e,hh⟩
    have hc : ((B).arrivalPort a).val.1 ∈ core := h _ ((B).head_arrivalPort a)
    change V.exposedTurn ω core (V.cross (V.elementaryLabelDart ω s a.val).val) =
      V.cross (V.elementaryLabelDart ω s a.val).val
    rw [V.elementaryLabel_cross_arrival ω s a]
    simp only [exposedTurn, ite_eq_left hc]

private theorem report_route_iterates {α β : Type*} (A : Alternating α)
    (dart : β → α) (pinned : β → β → Prop)
    (step : ∀ a b, pinned a b → A.step (dart a) = dart b ∧ A.turn (dart b) ≠ dart b) :
    ∀ (xs : List β) (a b : β),
    (a :: xs).IsChain pinned → (a :: xs).getLast? = some b →
    A.step^[xs.length] (dart a) = dart b ∧
      ∀ k, 0 < k → k ≤ xs.length → A.turn (A.step^[k] (dart a)) ≠ A.step^[k] (dart a) := by
  intro xs
  induction xs with
  | nil =>
    intro a b _ h
    simp at h
    subst b
    refine ⟨rfl, fun k hk hle => ?_⟩
    simp at hle
    omega
  | cons c xs ih =>
    intro a b h hl
    have hc := step a c (h.rel_head? (by simp : c ∈ (c :: xs).head?))
    obtain ⟨hfinal, hins⟩ := ih c b h.tail (by simpa using hl)
    constructor
    · simpa only [List.length_cons, Function.iterate_succ_apply, hc.1] using hfinal
    · intro k hk hle
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
      rw [Function.iterate_succ_apply, hc.1]
      by_cases hzero : k = 0
      · simpa [hzero] using hc.2
      · exact hins k (Nat.pos_of_ne_zero hzero) (by simpa using hle)

/-- A compressed physical route has exactly the first-return length,
and its final crossing is the exact physical opposite dart. -/
theorem exposureJumpLabel_firstReturn (e : (C).Label) :
    let A := V.alternating ω core
    let j := (V.exposureJumpLabelEquiv ω s core flags hblank hcore e).val
    let finish := V.elementaryLabelDart ω s ((V.exposureRouteFinal ω s core flags hblank).last e)
    A.length j = ((C).route e).length ∧ (A.opposite j).val = A.cross finish := by
  classical
  let A := V.alternating ω core
  let j := (V.exposureJumpLabelEquiv ω s core flags hblank hcore e).val
  let a := ((V.exposureRouteStarts ω s core flags hblank).equiv e).val
  let finish := (V.exposureRouteFinal ω s core flags hblank).last e
  let dart := V.elementaryLabelDart ω s
  have hhead := (V.exposureRouteStarts ω s core flags hblank).head_eq e
  change ((C).route e).head? = some a at hhead
  obtain ⟨xs,hxs⟩ := List.head?_eq_some_iff.mp hhead
  have hlast := (V.exposureRouteFinal ω s core flags hblank).last_eq e
  rw [hxs] at hlast
  have hc : ((C).route e).IsChain
      ((B).graph.PinnedNext ((B).physicalReports flags (V.exposureKnown ω core))) :=
    (B).graph.compressReports_route_chain _ _ e
  rw [hxs] at hc
  have ⟨hi, hnon⟩ := report_route_iterates A dart _ (fun _ _ =>
    V.exposure_pinned_step ω s core flags hblank hcore) xs a finish hc hlast
  have hstop : A.turn (A.cross (dart finish)) = A.cross (dart finish) :=
    V.elementary_reportEnd_cross_stop ω s core flags hblank hcore finish
      ((V.exposureRouteFinal ω s core flags hblank).end_unpinned e)
  have hstart : j.val = dart a := rfl
  have hend : A.step^[xs.length + 1] j.val = A.cross (dart finish) := by
    rw [hstart, Function.iterate_succ_apply', hi]
    exact hstop
  have hlen : A.length j = xs.length + 1 := by
    apply le_antisymm (A.length_le_of_hit j (Nat.succ_pos _) (by rw [hend]; exact hstop))
    apply Nat.le_of_not_gt
    intro hlt
    have hj := (A.opposite j).property
    change A.turn (A.step^[A.length j] j.val) = A.step^[A.length j] j.val at hj
    rw [hstart] at hj
    exact hnon (A.length j) (A.length_pos j) (Nat.le_of_lt_succ hlt) hj
  change A.length j = ((C).route e).length ∧ (A.step^[A.length j] j.val) = A.cross (dart finish)
  rw [hxs, List.length_cons, hlen]
  exact ⟨rfl,hend⟩

/-- Both endpoints of the oriented first-return arrow have the actual
compressed incidence. Terminal identities are retained by the dart theorem. -/
theorem exposureJumpLabel_head_site (e : (C).Label) :
    V.vertexSite (V.head ω core (V.exposureJumpLabelEquiv ω s core flags hblank hcore e).val) =
      (C).graph.head e := by
  let finish := (V.exposureRouteFinal ω s core flags hblank).last e
  rw [(V.exposureRouteFinal ω s core flags hblank).head_eq]
  change V.vertexSite (V.endpoint ((V.alternating ω core).opposite
    (V.exposureJumpLabelEquiv ω s core flags hblank hcore e).val).val.val) = (B).graph.head finish
  rw [show ((V.alternating ω core).opposite
    (V.exposureJumpLabelEquiv ω s core flags hblank hcore e).val).val =
      (V.alternating ω core).cross (V.elementaryLabelDart ω s finish) from
    (V.exposureJumpLabel_firstReturn ω s core flags hblank hcore e).2]
  have hh := V.elementaryLabel_head_site ω s finish
  change V.vertexSite (V.endpoint (V.reverseJump ω V.sites
    (V.elementaryJump ω (V.elementaryLabelDart ω s finish))).val.val) = _ at hh
  rw [V.elementaryJump_reverse_val] at hh
  exact hh

/-- The compressed source retains its original cut dart, even at a
boundary site shared by several terminals. -/
theorem exposureJumpLabel_source_dart (b : (B).graph.Source) :
    (V.exposureJumpLabelEquiv ω s core flags hblank hcore ((C).source b).val).val.val =
      V.elementaryLabelDart ω s b.val := by
  rw [V.exposureJumpLabel_dart]
  rw [(V.exposureRouteStarts ω s core flags hblank).source_eq]

/-- The sink of a compressed route retains the individual arriving cut
dart and not just its boundary site or its absent head. -/
theorem exposureJumpLabel_sink_dart (b : (B).graph.Sink) :
    let A := V.alternating ω core
    (A.opposite (V.exposureJumpLabelEquiv ω s core flags hblank hcore ((C).sink b).val).val).val =
      A.cross (V.elementaryLabelDart ω s b.val) := by
  dsimp only
  rw [(V.exposureJumpLabel_firstReturn ω s core flags hblank hcore ((C).sink b).val).2]
  rw [(V.exposureRouteFinal ω s core flags hblank).sink_eq]

end LorentzMirror.Moments.CutVolume
