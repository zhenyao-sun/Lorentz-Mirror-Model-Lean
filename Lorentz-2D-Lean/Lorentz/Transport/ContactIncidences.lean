module

public import Lorentz.Transport.ContactWire

@[expose] public section

namespace Lorentz.Transport

open Exposure Surgery Network Network.ExposedWire

variable {inside active : Finset Vertex}

/-- The endpoints with tail different from the temporary contact survive
in all three physical graphs. The equivalence preserves the directed bond. -/
def uncutContactEnd (x : Vertex) (a : WireEnd inside (insert x active))
    (ha : a.dart.tail ≠ x) : WireEnd inside active where
  dart := a.dart
  atStop := fun h ↦ a.atStop (by simpa [spliceInterior,ha] using h)
  crossesOrInside := a.crossesOrInside

def cutContactEnd (x : Vertex) (a : WireEnd inside active) : WireEnd inside (insert x active) where
  dart := a.dart
  atStop := fun h ↦ a.atStop (Finset.mem_sdiff.mpr
    ⟨(Finset.mem_sdiff.mp h).1,fun hh ↦ (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_of_mem hh)⟩)
  crossesOrInside := a.crossesOrInside

theorem cutContactEnd_tail_ne (x : Vertex) (hx : x ∈ inside) (hnot : x ∉ active)
    (a : WireEnd inside active) : (cutContactEnd x a).dart.tail ≠ x := by
  intro h
  exact a.atStop (h.symm ▸ Finset.mem_sdiff.mpr ⟨hx,hnot⟩)

@[simp] theorem cutContactEnd_uncut (x : Vertex) (a : WireEnd inside (insert x active))
    (ha : a.dart.tail ≠ x) : cutContactEnd x (uncutContactEnd x a ha) = a :=
  WireEnd.dart_injective rfl

@[simp] theorem uncutContactEnd_cut (x : Vertex) (a : WireEnd inside active)
    (ha : (cutContactEnd x a).dart.tail ≠ x) : uncutContactEnd x (cutContactEnd x a) ha = a :=
  WireEnd.dart_injective rfl

theorem uncutContactEnd_eq_cast (x : Vertex) (hnot : x ∉ active)
    (a : WireEnd inside (insert x active)) (ha : a.dart.tail ≠ x) :
    uncutContactEnd x a ha =
      ((Finset.erase_insert hnot) ▸ survivingWireEnd x a ha : WireEnd inside active) := by
  apply WireEnd.dart_injective
  change a.dart = _
  have proj {A B : Finset Vertex} (hh : A = B) (z : WireEnd inside A) :
      (hh ▸ z : WireEnd inside B).dart = z.dart := by subst B; rfl
  rw [proj]
  rfl

/-- These are the four separately named ports at a contact in the
temporary stopped network, including for parallel wires. -/
def contactSpoke (x : Vertex) (hx : x ∈ inside) (d : Direction) :
    WireEnd inside (insert x active) :=
  ⟨⟨x,d⟩,fun h ↦ (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self _ _),Or.inl hx⟩

theorem contactSpoke_injective (x : Vertex) (hx : x ∈ inside) :
    Function.Injective (contactSpoke (active := active) x hx) := by
  intro i j h
  exact congrArg (fun a : WireEnd inside (insert x active) ↦ a.dart.direction) h

theorem contactSpoke_of_tail (x : Vertex) (hx : x ∈ inside)
    (a : WireEnd inside (insert x active)) (ha : a.dart.tail = x) :
    contactSpoke x hx a.dart.direction = a :=
  WireEnd.dart_injective (Dart.ext ha.symm rfl)

theorem cutContactEnd_hits_iff (ω : Config) (x : Vertex) (hx : x ∈ inside)
    (a : WireEnd inside active) :
    ((cutContactEnd x a).lastDart ω).head = x ↔
      ∃ d, (cutContactEnd x a).other ω = contactSpoke x hx d := by
  constructor
  · intro ha
    exact ⟨_,(contactSpoke_of_tail x hx ((cutContactEnd x a).other ω) ha).symm⟩
  · rintro ⟨d,h⟩
    exact congrArg (fun z : WireEnd inside (insert x active) ↦ z.dart.tail) h

/-- The physical four-spoke case is detected before reading the pairing
at the contact. Each spoke has its own distinct surviving outer end. -/
def ContactOpenSpokes (ω : Config) (x : Vertex) (hx : x ∈ inside) : Prop :=
  ∀ d, ((contactSpoke (active := active) x hx d).other ω).dart.tail ≠ x

noncomputable def contactOuterPort (ω : Config) (x : Vertex) (hx : x ∈ inside)
    (hopen : ContactOpenSpokes (active := active) ω x hx) :
      Direction ↪ WireEnd inside active where
  toFun d := uncutContactEnd x ((contactSpoke x hx d).other ω) (hopen d)
  inj' := by
    intro d e h
    have h' := congrArg (cutContactEnd x) h
    simp only [cutContactEnd_uncut] at h'
    have h'' := congrArg (fun a : WireEnd inside (insert x active) ↦ a.other ω) h'
    simpa only [WireEnd.other_other] using contactSpoke_injective x hx
      (show contactSpoke (active := active) x hx d = contactSpoke x hx e from by
        simpa only [WireEnd.other_other] using h'')

theorem cutContactEnd_outerPort (ω : Config) (x : Vertex) (hx : x ∈ inside)
    (hopen : ContactOpenSpokes (active := active) ω x hx) (d : Direction) :
      cutContactEnd x (contactOuterPort ω x hx hopen d) = (contactSpoke x hx d).other ω :=
  cutContactEnd_uncut _ _ (hopen d)

theorem cutContactEnd_hits_iff_outerPort (ω : Config) (x : Vertex) (hx : x ∈ inside)
    (hopen : ContactOpenSpokes (active := active) ω x hx) (a : WireEnd inside active) :
    ((cutContactEnd x a).lastDart ω).head = x ↔ ∃ d, a = contactOuterPort ω x hx hopen d := by
  rw [cutContactEnd_hits_iff ω x hx]
  constructor
  · rintro ⟨d,hd⟩
    refine ⟨d, WireEnd.dart_injective ?_⟩
    have hh := congrArg (fun z : WireEnd inside (insert x active) ↦ z.other ω) hd
    rw [WireEnd.other_other] at hh
    exact congrArg (fun z : WireEnd inside (insert x active) ↦ z.dart) hh
  · rintro ⟨d,rfl⟩
    exact ⟨d,by rw [cutContactEnd_outerPort, WireEnd.other_other]⟩

/-- Every exterior incidence outside the four named ports has the exact
same opposite endpoint in the input and either switched output. -/
theorem contact_other_eq_of_not_outerPort (ω : Config) (x : Vertex)
    (hx : x ∈ inside) (hnot : x ∉ active) (hopen : ContactOpenSpokes (active := active) ω x hx)
    (p : Pairing) (a : WireEnd inside active) (h : ∀ d, a ≠ contactOuterPort ω x hx hopen d) :
      a.other (switch ω x p) = a.other ω := by
  have hend : ((cutContactEnd x a).lastDart ω).head ≠ x := by
    intro he
    obtain ⟨d,hd⟩ := (cutContactEnd_hits_iff_outerPort ω x hx hopen a).mp he
    exact h d hd
  have htail := cutContactEnd_tail_ne x hx hnot a
  have hs := contactWire_unchanged ω x hx hnot p (cutContactEnd x a) htail hend
  dsimp only at hs
  rwa [← uncutContactEnd_eq_cast x hnot _ htail, uncutContactEnd_cut] at hs

/-- The actual three endpoint matchings at the four outer ports are
read directly from the local physical pairing. -/
theorem contact_outerPort_other_switch (ω : Config) (x : Vertex)
    (hx : x ∈ inside) (hnot : x ∉ active) (hopen : ContactOpenSpokes (active := active) ω x hx)
    (p : Pairing) (d : Direction) :
      (contactOuterPort ω x hx hopen d).other (switch ω x p) =
        contactOuterPort ω x hx hopen (p.mate d) := by
  let start := (contactSpoke (active := active) x hx d).other ω
  let leave := contactSpoke (active := active) x hx (p.mate d)
  have ha : (start.lastDart ω).head = x := by
    have he := congrArg (fun z : WireEnd inside (insert x active) ↦ z.dart.tail)
      (WireEnd.other_other (contactSpoke (active := active) x hx d) ω)
    exact he
  have hport : leave.dart = successor (switch ω x p) (start.lastDart ω) := by
    have hrev := congrArg (fun z : WireEnd inside (insert x active) ↦ z.dart.direction)
      (WireEnd.other_other (contactSpoke (active := active) x hx d) ω)
    change (start.lastDart ω).direction.opposite = d at hrev
    apply Dart.ext ha.symm
    change p.mate d = (switch ω x p (start.lastDart ω).head).mate (start.lastDart ω).direction.opposite
    rw [ha,switch_at,hrev]
  have htail : start.dart.tail ≠ x := hopen d
  have hend : (leave.lastDart ω).head ≠ x := hopen (p.mate d)
  have hh := contactWire_reconnect ω x hx hnot p start leave htail ha hport hend
  dsimp only at hh
  rw [← uncutContactEnd_eq_cast x hnot _ htail, ← uncutContactEnd_eq_cast x hnot _ hend] at hh
  exact hh

theorem contact_outerPort_other (ω : Config) (x : Vertex)
    (hx : x ∈ inside) (hnot : x ∉ active) (hopen : ContactOpenSpokes (active := active) ω x hx)
    (d : Direction) :
      (contactOuterPort ω x hx hopen d).other ω =
        contactOuterPort ω x hx hopen ((ω x).mate d) := by
  have he : switch ω x (ω x) = ω := by
    funext y
    by_cases h : y = x
    · subst y
      exact switch_at _ _ _
    · exact switch_eq_of_ne _ _ _ _ h
  simpa only [he] using contact_outerPort_other_switch ω x hx hnot hopen (ω x) d

end Lorentz.Transport
