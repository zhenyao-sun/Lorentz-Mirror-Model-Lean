module

public import Lorentz.Exposure
public import Lorentz.NetworkIncidence
public import Lorentz.NetworkEndpoint

@[expose] public section

namespace Lorentz.Network
open Lorentz.Exposure

/-- An active vertex keeps its lattice location. Every outward cut
stub has its own boundary leaf, including stubs at the same site. -/
abbrev ExposedVertex (inside active : Finset Vertex) :=
  {x : Vertex // x ∈ inside ∩ active} ⊕ {a : WireEnd inside active // a.dart.tail ∉ inside}

noncomputable instance {inside active : Finset Vertex} : Fintype (ExposedVertex inside active) :=
  Fintype.ofFinite _

namespace ExposedWire

variable {inside active : Finset Vertex}

noncomputable def endIndex (inside active : Finset Vertex) :
    WireEnd inside active ≃ Fin (Nat.card (WireEnd inside active)) := by
  letI := Fintype.ofFinite (WireEnd inside active)
  exact Fintype.equivFinOfCardEq Nat.card_eq_fintype_card.symm

def activeLocation (a : WireEnd inside active) (h : a.dart.tail ∈ inside) :
    {x : Vertex // x ∈ inside ∩ active} :=
  ⟨a.dart.tail, Finset.mem_inter.mpr ⟨h, by
    by_contra hn
    exact a.atStop (Finset.mem_sdiff.mpr ⟨h, hn⟩)⟩⟩

def endVertex (a : WireEnd inside active) : ExposedVertex inside active :=
  if h : a.dart.tail ∈ inside then .inl (activeLocation a h) else .inr ⟨a, h⟩

theorem endVertex_eq_inl_iff (a : WireEnd inside active)
    (v : {x : Vertex // x ∈ inside ∩ active}) :
    endVertex a = .inl v ↔ a.dart.tail = v.val := by
  unfold endVertex
  split
  · exact ⟨fun h => congrArg Subtype.val (Sum.inl.inj h), fun h => congrArg Sum.inl (Subtype.ext h)⟩
  · rename_i h
    constructor
    · intro he
      contradiction
    · intro he
      exact (h (he.symm ▸ (Finset.mem_inter.mp v.property).1)).elim

theorem endVertex_eq_inr_iff (a : WireEnd inside active)
    (v : {a : WireEnd inside active // a.dart.tail ∉ inside}) :
    endVertex a = .inr v ↔ a = v.val := by
  unfold endVertex
  split
  · rename_i h
    constructor
    · intro he
      contradiction
    · intro he
      exact (v.property (he ▸ h)).elim
  · exact ⟨fun h => congrArg Subtype.val (Sum.inr.inj h),
      fun h => congrArg Sum.inr (Subtype.ext h)⟩

/-- Outward incidence at an active site in a prescribed direction. -/
def activeEnd (v : {x : Vertex // x ∈ inside ∩ active}) (d : Direction) : WireEnd inside active where
  dart := ⟨v.val, d⟩
  atStop := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp v.property).2
  crossesOrInside := Or.inl (Finset.mem_inter.mp v.property).1

def pairingColor : Fin 3 → Pairing
  | 0 => .straight
  | 1 => .turnEN
  | _ => .turnES

theorem pairingColor_bijective : Function.Bijective pairingColor := by decide

noncomputable def pairingColorEquiv : Fin 3 ≃ Pairing :=
  Equiv.ofBijective pairingColor pairingColor_bijective

theorem pairingColor_mate_injective (d : Direction) :
    Function.Injective (fun c => (pairingColor c).mate d) := by
  cases d <;> decide

theorem pairingColor_mate_range (d e : Direction) :
    (∃ c, (pairingColor c).mate d = e) ↔ e ≠ d := by
  cases d <;> cases e <;> decide

variable (ω : Config)

noncomputable def otherIndex (i : Fin (Nat.card (WireEnd inside active))) :
    Fin (Nat.card (WireEnd inside active)) :=
  endIndex inside active (((endIndex inside active).symm i).other ω)

theorem otherIndex_involutive : Function.Involutive (otherIndex (inside := inside) (active := active) ω) := by
  intro i
  simp [otherIndex, WireEnd.other_other]

theorem otherIndex_ne (i : Fin (Nat.card (WireEnd inside active))) :
    otherIndex ω i ≠ i := by
  intro h
  have he := congrArg (endIndex inside active).symm h
  exact ((endIndex inside active).symm i).other_ne_self ω (by simpa [otherIndex] using he)

theorem other_agree_inactive (a : WireEnd inside active) {ω ω' : Config}
    (h : ∀ x ∈ spliceInterior inside active, ω x = ω' x) : a.other ω = a.other ω' := by
  apply WireEnd.dart_injective
  change (a.lastDart ω).reverse = (a.lastDart ω').reverse
  congr 1
  unfold WireEnd.lastDart
  split
  · rename_i hinside
    let t : CutStub (spliceInterior inside active) := ⟨a.dart, hinside, a.atStop⟩
    have hread : ∀ x ∈ t.readSites ω, ω x = ω' x :=
      fun x hx => h x (t.readSites_subset ω hx)
    change (successor ω)^[t.exitIndex ω] a.dart = (successor ω')^[t.exitIndex ω'] a.dart
    rw [← t.exitIndex_eq_of_agree_on_reads hread]
    exact t.iterate_eq_of_agree_along
      (fun j hj => h _ (t.head_before_exitIndex ω hj)) _ le_rfl
  · rfl

theorem otherIndex_agree_inactive {ω ω' : Config}
    (h : ∀ x ∈ spliceInterior inside active, ω x = ω' x) :
    otherIndex (inside := inside) (active := active) ω = otherIndex ω' := by
  funext i
  unfold otherIndex
  rw [other_agree_inactive _ h]

abbrev Wires (inside active : Finset Vertex) (ω : Config) :=
  OrderedWire (otherIndex (inside := inside) (active := active) ω)

noncomputable def endEquiv :
    Incidence (Wires inside active ω) ≃ WireEnd inside active :=
  (incidenceEquiv (otherIndex_involutive ω) (otherIndex_ne ω)).trans (endIndex inside active).symm

theorem endEquiv_reverse (d : Incidence (Wires inside active ω)) :
    endEquiv ω (Exterior.reverseDart d) = (endEquiv ω d).other ω := by
  change (endIndex inside active).symm (incidenceEnd (otherIndex ω) (d.1, !d.2)) =
    ((endIndex inside active).symm (incidenceEnd (otherIndex ω) d)).other ω
  rw [incidenceEnd_reverse (otherIndex_involutive ω)]
  simp [otherIndex]

/-- The two orientations use the actual endpoints of the physical
spliced wire. Boundary leaves are separate vertices. -/
noncomputable def exterior : Exterior (ExposedVertex inside active) (Wires inside active ω) where
  tail e := endVertex (endEquiv ω (e, false))
  head e := endVertex (endEquiv ω (e, true))

theorem depart_exterior (d : Incidence (Wires inside active ω)) :
    (exterior ω).depart d = endVertex (endEquiv ω d) := by
  rcases d with ⟨e, b⟩
  cases b <;> rfl

theorem arrive_exterior (d : Incidence (Wires inside active ω)) :
    (exterior ω).arrive d = endVertex ((endEquiv ω d).other ω) := by
  rw [Exterior.arrive, depart_exterior, endEquiv_reverse]

theorem degree_eq_dart_card (v : ExposedVertex inside active) :
    (exterior ω).degree v = Fintype.card {d : Incidence (Wires inside active ω) //
      (exterior ω).depart d = v} := by
  let e : {d : Incidence (Wires inside active ω) // (exterior ω).depart d = v} ≃
      {w : Wires inside active ω // (exterior ω).tail w = v} ⊕
      {w : Wires inside active ω // (exterior ω).head w = v} :=
    { toFun := fun d => if h : d.val.2 then
        .inr ⟨d.val.1, by simpa [Exterior.depart, h] using d.property⟩
      else .inl ⟨d.val.1, by simpa [Exterior.depart, h] using d.property⟩
      invFun := fun w => match w with
        | .inl w => ⟨(w.val, false), w.property⟩
        | .inr w => ⟨(w.val, true), w.property⟩
      left_inv := by
        rintro ⟨⟨w, b⟩, h⟩
        cases b <;> rfl
      right_inv := by
        intro w
        cases w <;> rfl }
  rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_subtype, Fintype.card_subtype]
  rfl

theorem active_degree (v : {x : Vertex // x ∈ inside ∩ active}) :
    (exterior ω).degree (.inl v) = 4 := by
  rw [degree_eq_dart_card]
  let e : Direction ≃ {d : Incidence (Wires inside active ω) //
      (exterior ω).depart d = .inl v} :=
    { toFun := fun d => ⟨(endEquiv ω).symm (activeEnd v d), by
        rw [depart_exterior, Equiv.apply_symm_apply, endVertex_eq_inl_iff]
        rfl⟩
      invFun := fun d => (endEquiv ω d.val).dart.direction
      left_inv := fun d => by simp [activeEnd]
      right_inv := fun d => by
        apply Subtype.ext
        apply (endEquiv ω).injective
        simp only [Equiv.apply_symm_apply]
        apply WireEnd.dart_injective
        refine Dart.ext ?_ rfl
        have hd := d.property
        rw [depart_exterior, endVertex_eq_inl_iff] at hd
        exact hd.symm }
  rw [← Fintype.card_congr e]
  decide

theorem boundary_degree (v : {a : WireEnd inside active // a.dart.tail ∉ inside}) :
    (exterior ω).degree (.inr v) = 1 := by
  rw [degree_eq_dart_card]
  let terminus := (endEquiv ω).symm v.val
  have e : {d : Incidence (Wires inside active ω) // (exterior ω).depart d = .inr v} ≃
      {d : Incidence (Wires inside active ω) // d = terminus} :=
    Equiv.subtypeEquivRight (fun d => by
      rw [depart_exterior, endVertex_eq_inr_iff]
      exact ((endEquiv ω).eq_symm_apply).symm)
  rw [Fintype.card_congr e, Fintype.card_subtype_eq]

noncomputable def activeHead (d : Incidence (Wires inside active ω)) : Option (ExposedVertex inside active) :=
  match (exterior ω).arrive d with
  | .inl v => some (.inl v)
  | .inr _ => none

noncomputable def actualForward (d : Incidence (Wires inside active ω)) (c : Fin 3) :
    Incidence (Wires inside active ω) :=
  match (exterior ω).arrive d with
  | .inl v => (endEquiv ω).symm (activeEnd v
    ((pairingColor c).mate ((endEquiv ω d).other ω).dart.direction))
  | .inr _ => d

theorem activeHead_eq_some (d : Incidence (Wires inside active ω)) (v : ExposedVertex inside active)
    (h : activeHead ω d = some v) :
    ∃ z : {x : Vertex // x ∈ inside ∩ active}, (exterior ω).arrive d = .inl z ∧ v = .inl z := by
  unfold activeHead at h
  cases he : (exterior ω).arrive d with
  | inl z => exact ⟨z, rfl, (Option.some.inj (by simpa only [he] using h)).symm⟩
  | inr z => simp [he] at h

noncomputable def portTrace : (exterior (inside := inside) (active := active) ω).PortTrace where
  trace := {head := activeHead ω, forward := actualForward ω}
  head_vertex d v h := by
    obtain ⟨z, hd, rfl⟩ := activeHead_eq_some ω d v h
    exact hd
  forward_injective d v h := by
    obtain ⟨z, hd, _⟩ := activeHead_eq_some ω d v h
    intro a b he
    simp only [actualForward, hd] at he
    have hre := (endEquiv ω).symm.injective he
    exact pairingColor_mate_injective _ (congrArg (fun e : WireEnd inside active => e.dart.direction) hre)
  forward_range d v h e := by
    obtain ⟨z, hd, rfl⟩ := activeHead_eq_some ω d v h
    let p := (endEquiv ω d).other ω
    let q := endEquiv ω e
    have hp : p.dart.tail = z.val := by
      apply (endVertex_eq_inl_iff p z).mp
      rwa [← arrive_exterior]
    have heq : e = Exterior.reverseDart d ↔ q = p := by
      change e = Exterior.reverseDart d ↔ endEquiv ω e = (endEquiv ω d).other ω
      rw [← endEquiv_reverse]
      exact (endEquiv ω).injective.eq_iff.symm
    change (∃ c, actualForward ω d c = e) ↔
      (exterior ω).depart e = Sum.inl z ∧ e ≠ Exterior.reverseDart d
    rw [depart_exterior, endVertex_eq_inl_iff, ne_eq, heq]
    constructor
    · rintro ⟨c, hc⟩
      have he : activeEnd z ((pairingColor c).mate p.dart.direction) = q := by
        simpa only [actualForward, hd, Equiv.symm_apply_eq] using hc
      refine ⟨congrArg (fun a : WireEnd inside active => a.dart.tail) he |>.symm, ?_⟩
      intro hqp
      rw [hqp] at he
      exact (pairingColor c).mate_ne _ (congrArg (fun a : WireEnd inside active => a.dart.direction) he)
    · rintro ⟨hq, hne⟩
      have hdir : q.dart.direction ≠ p.dart.direction := by
        intro he
        apply hne
        exact WireEnd.dart_injective (Dart.ext (hq.trans hp.symm) he)
      obtain ⟨c, hc⟩ := (pairingColor_mate_range p.dart.direction q.dart.direction).2 hdir
      refine ⟨c, ?_⟩
      simp only [actualForward, hd, Equiv.symm_apply_eq]
      exact WireEnd.dart_injective (Dart.ext hq.symm hc)

/-- Follow the exposed inactive wire, then apply the actual pairing at
the fresh head. This identifies the abstract forward step with the
outward physical dart of the next wire. -/
theorem forward_dart (d : Incidence (Wires inside active ω))
    (v : {x : Vertex // x ∈ inside ∩ active}) (h : (exterior ω).arrive d = .inl v)
    (c : Fin 3) :
    (endEquiv ω ((portTrace ω).trace.forward d c)).dart =
      ⟨((endEquiv ω d).lastDart ω).head,
        (pairingColor c).mate ((endEquiv ω d).lastDart ω).reverse.direction⟩ := by
  have hv := (endVertex_eq_inl_iff ((endEquiv ω d).other ω) v).mp ((arrive_exterior ω d).symm.trans h)
  change (endEquiv ω (actualForward ω d c)).dart = _
  simp only [actualForward, h, Equiv.apply_symm_apply, activeEnd]
  exact Dart.ext hv.symm rfl

/-- Read the color of each active head from the actual physical
completion. Boundary entries are never read. -/
noncomputable def completionColors (η : Config) : ExposedVertex inside active → Fin 3
  | .inl v => pairingColorEquiv.symm (η v.val)
  | .inr _ => 0

theorem step_dart_eq_successor (η : Config)
    (s : TraceNetwork.State (ExposedVertex inside active) (Incidence (Wires inside active ω)))
    (v : {x : Vertex // x ∈ inside ∩ active})
    (hf : (portTrace ω).trace.freshHead s = some (.inl v)) :
    (endEquiv ω ((portTrace ω).trace.step s (completionColors η)).dart).dart =
      successor η ((endEquiv ω s.dart).lastDart ω) := by
  have hv := (portTrace ω).head_vertex _ _ ((portTrace ω).fresh_head_is_head hf)
  have hl := (endVertex_eq_inl_iff ((endEquiv ω s.dart).other ω) v).mp
    ((arrive_exterior ω s.dart).symm.trans hv)
  change ((endEquiv ω s.dart).lastDart ω).head = v.val at hl
  simp only [TraceNetwork.step, TraceNetwork.advance, chosenColor, hf, Option.elim]
  rw [forward_dart ω s.dart v hv]
  have he : pairingColor (completionColors η (.inl v)) = η v.val :=
    pairingColorEquiv.apply_symm_apply _
  change (⟨((endEquiv ω s.dart).lastDart ω).head,
      (pairingColor (completionColors η (.inl v))).mate
        ((endEquiv ω s.dart).lastDart ω).reverse.direction⟩ : Dart) =
    ⟨((endEquiv ω s.dart).lastDart ω).head,
      (η ((endEquiv ω s.dart).lastDart ω).head).mate
        ((endEquiv ω s.dart).lastDart ω).reverse.direction⟩
  rw [he, hl]

/-- The physical completion has unique nonbacktracking predecessors
between active heads, including at loops and parallel wires. -/
theorem forward_injective_at_active (η : Config)
    {d d' : Incidence (Wires inside active ω)}
    {v v' : {x : Vertex // x ∈ inside ∩ active}}
    (hd : (exterior ω).arrive d = .inl v) (hd' : (exterior ω).arrive d' = .inl v')
    (h : actualForward ω d (completionColors η (.inl v)) =
      actualForward ω d' (completionColors η (.inl v'))) : d = d' := by
  let incoming := fun d : Incidence (Wires inside active ω) => (endEquiv ω d).lastDart ω
  have htail (a : Incidence (Wires inside active ω))
      (x : {x : Vertex // x ∈ inside ∩ active}) (hx : (exterior ω).arrive a = .inl x) :
      (incoming a).head = x.val :=
    (endVertex_eq_inl_iff ((endEquiv ω a).other ω) x).mp
      ((arrive_exterior ω a).symm.trans hx)
  have hnext (a : Incidence (Wires inside active ω))
      (x : {x : Vertex // x ∈ inside ∩ active}) (hx : (exterior ω).arrive a = .inl x) :
      (endEquiv ω (actualForward ω a (completionColors η (.inl x)))).dart =
        successor η (incoming a) := by
    change (endEquiv ω ((portTrace ω).trace.forward a (completionColors η (.inl x)))).dart = _
    rw [forward_dart ω a x hx]
    have he : pairingColor (completionColors η (.inl x)) = η x.val :=
      pairingColorEquiv.apply_symm_apply _
    change (⟨(incoming a).head, (pairingColor (completionColors η (.inl x))).mate
      (incoming a).reverse.direction⟩ : Dart) = _
    rw [he, ← htail a x hx]
    rfl
  have hi : incoming d = incoming d' :=
    (successor η).injective ((hnext d v hd).symm.trans ((congrArg (fun a =>
      (endEquiv ω a).dart) h).trans (hnext d' v' hd')))
  apply (endEquiv ω).injective
  have he : (endEquiv ω d).other ω = (endEquiv ω d').other ω :=
    WireEnd.dart_injective (congrArg Dart.reverse hi)
  simpa only [WireEnd.other_other] using congrArg (fun a : WireEnd inside active => a.other ω) he

/-- Equality of ordinary edge names is exactly equality of physical
unordered wire identifiers. -/
theorem same_wireId_iff (d d' : Incidence (Wires inside active ω)) :
    d.1 = d'.1 ↔ (endEquiv ω d).wireId ω = (endEquiv ω d').wireId ω := by
  rw [WireEnd.wireId_eq_iff, ← endEquiv_reverse, (endEquiv ω).injective.eq_iff,
    (endEquiv ω).injective.eq_iff]
  constructor
  · rcases d with ⟨i, b⟩
    rcases d' with ⟨j, c⟩
    dsimp only
    rintro rfl
    cases b <;> cases c <;> simp [Exterior.reverseDart]
  · rintro (h | h)
    · exact congrArg Prod.fst h
    · have he := congrArg Prod.fst h
      exact he

theorem fresh_step_from_active (η : Config)
    (s : TraceNetwork.State (ExposedVertex inside active) (Incidence (Wires inside active ω)))
    (h : (portTrace ω).trace.freshHead s ≠ none) :
    ∃ v : {x : Vertex // x ∈ inside ∩ active},
      (exterior ω).arrive s.dart = .inl v ∧
      ((portTrace ω).trace.step s (completionColors η)).dart =
        actualForward ω s.dart (completionColors η (.inl v)) ∧
      (exterior ω).depart ((portTrace ω).trace.step s (completionColors η)).dart = .inl v := by
  cases hf : (portTrace ω).trace.freshHead s with
  | none => exact (h hf).elim
  | some x =>
    obtain ⟨v, ha, rfl⟩ := activeHead_eq_some ω s.dart x ((portTrace ω).fresh_head_is_head hf)
    have hd : ((portTrace ω).trace.step s (completionColors η)).dart =
        actualForward ω s.dart (completionColors η (.inl v)) := by
      simp only [TraceNetwork.step, TraceNetwork.advance, chosenColor, hf, Option.elim]
      rfl
    refine ⟨v, ha, hd, ?_⟩
    have hh := (portTrace ω).fresh_head_is_head hf
    exact (((portTrace ω).forward_range s.dart _ hh _).mp ⟨_, hd.symm⟩).1

/-- Two prefixes from cut stubs cannot meet in a directed exposed wire
while all steps on each prefix have been fresh. Equality forces the
same time and the same initial dart. -/
theorem live_prefix_unique (η : Config)
    (s t : TraceNetwork.State (ExposedVertex inside active) (Incidence (Wires inside active ω)))
    (hs : ∃ v, (exterior ω).depart s.dart = .inr v)
    (ht : ∃ v, (exterior ω).depart t.dart = .inr v)
    (n m : ℕ)
    (hn : ∀ k < n, (portTrace ω).trace.freshHead
      ((portTrace ω).trace.run s (completionColors η) k) ≠ none)
    (hm : ∀ k < m, (portTrace ω).trace.freshHead
      ((portTrace ω).trace.run t (completionColors η) k) ≠ none)
    (h : ((portTrace ω).trace.run s (completionColors η) n).dart =
      ((portTrace ω).trace.run t (completionColors η) m).dart) :
    n = m ∧ s.dart = t.dart := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => exact ⟨rfl, h⟩
    | succ m =>
      obtain ⟨v, _, _, hv⟩ := fresh_step_from_active ω η _ (hm m (Nat.lt_succ_self m))
      obtain ⟨w, hw⟩ := hs
      have he : (exterior ω).depart s.dart = .inl v := (congrArg ((exterior ω).depart) h).trans hv
      rw [hw] at he
      contradiction
  | succ n ih =>
    obtain ⟨v, ha, hs', hv⟩ := fresh_step_from_active ω η _ (hn n (Nat.lt_succ_self n))
    cases m with
    | zero =>
      obtain ⟨w, hw⟩ := ht
      have he : (exterior ω).depart t.dart = .inl v := (congrArg ((exterior ω).depart) h).symm.trans hv
      rw [hw] at he
      contradiction
    | succ m =>
      obtain ⟨v', ha', ht', _⟩ := fresh_step_from_active ω η _ (hm m (Nat.lt_succ_self m))
      have he := forward_injective_at_active ω η ha ha' (hs'.symm.trans (h.trans ht'))
      obtain ⟨heq, hstart⟩ := ih m
        (fun k hk => hn k (Nat.lt_succ_of_lt hk)) (fun k hk => hm k (Nat.lt_succ_of_lt hk)) he
      exact ⟨congrArg Nat.succ heq, hstart⟩

/-- Across all distinct cut starts, listed fresh-prefix visits to a
given physical active head are bounded by its four directed ends. -/
theorem live_prefix_head_multiplicity [DecidableEq I] (η : Config)
    (start : I → TraceNetwork.State (ExposedVertex inside active) (Incidence (Wires inside active ω)))
    (hstart : Function.Injective (fun i => (start i).dart))
    (hboundary : ∀ i, ∃ v, (exterior ω).depart (start i).dart = .inr v)
    (visits : Finset (I × ℕ))
    (hlive : ∀ p ∈ visits, ∀ k < p.2, (portTrace ω).trace.freshHead
      ((portTrace ω).trace.run (start p.1) (completionColors η) k) ≠ none)
    (v : {x : Vertex // x ∈ inside ∩ active}) :
    (visits.filter (fun p => (exterior ω).arrive
      ((portTrace ω).trace.run (start p.1) (completionColors η) p.2).dart = .inl v)).card ≤ 4 := by
  classical
  let dart := fun p : I × ℕ => ((portTrace ω).trace.run (start p.1) (completionColors η) p.2).dart
  let hit := visits.filter (fun p => (exterior ω).arrive (dart p) = .inl v)
  let ends := Finset.univ.filter (fun d : Incidence (Wires inside active ω) =>
    (exterior ω).depart d = .inl v)
  let incoming := fun p => Exterior.reverseDart (dart p)
  have hinj : Set.InjOn incoming ↑hit := by
    intro p hp q hq he
    have hrev (d : Incidence (Wires inside active ω)) : Exterior.reverseDart (Exterior.reverseDart d) = d := by
      rcases d with ⟨w, b⟩
      cases b <;> rfl
    have hsame := congrArg Exterior.reverseDart he
    change Exterior.reverseDart (Exterior.reverseDart (dart p)) =
      Exterior.reverseDart (Exterior.reverseDart (dart q)) at hsame
    simp only [hrev] at hsame
    obtain ⟨htime, hdart⟩ := live_prefix_unique ω η (start p.1) (start q.1)
      (hboundary p.1) (hboundary q.1) p.2 q.2
      (hlive p (Finset.mem_filter.mp hp).1) (hlive q (Finset.mem_filter.mp hq).1) hsame
    exact Prod.ext (hstart hdart) htime
  have hsub : hit.image incoming ⊆ ends := by
    intro d hd
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
  have hdegree : ends.card = 4 := by
    change (Finset.univ.filter (fun d : Incidence (Wires inside active ω) =>
      (exterior ω).depart d = .inl v)).card = 4
    rw [← Fintype.card_subtype, ← degree_eq_dart_card, active_degree]
  change hit.card ≤ 4
  rw [← hdegree, ← Finset.card_image_of_injOn hinj]
  exact Finset.card_le_card hsub

/-- Boundary colors are unused, so padding the active completion
with any auxiliary colors leaves the entire stopped history unchanged. -/
theorem run_eq_of_agree_active
    (s : TraceNetwork.State (ExposedVertex inside active) (Incidence (Wires inside active ω)))
    {x y : ExposedVertex inside active → Fin 3}
    (h : ∀ v : {v : Vertex // v ∈ inside ∩ active}, x (.inl v) = y (.inl v))
    (n : ℕ) :
    (portTrace ω).trace.run s x n = (portTrace ω).trace.run s y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [TraceNetwork.run, TraceNetwork.run, ← ih]
    let t := (portTrace ω).trace.run s x n
    change (portTrace ω).trace.step t x = (portTrace ω).trace.step t y
    cases hf : (portTrace ω).trace.freshHead t with
    | none => simp [TraceNetwork.step, TraceNetwork.advance, hf]
    | some v =>
      obtain ⟨a, _, rfl⟩ := activeHead_eq_some ω t.dart v ((portTrace ω).fresh_head_is_head hf)
      simp [TraceNetwork.step, TraceNetwork.advance, chosenColor, hf, h]

end ExposedWire
end Lorentz.Network
