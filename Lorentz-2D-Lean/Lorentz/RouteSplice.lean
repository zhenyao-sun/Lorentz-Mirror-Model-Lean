module

public import Lorentz.RouteInverse

@[expose] public section

namespace Lorentz.Surgery

open Function

theorem follows_getElem_iterate (ω : Config) (e : Dart) (l : List Dart)
    (hfirst : l.head? = some e) (h : TraceSegment.follows ω l) :
    ∀ n (hn : n < l.length), l[n] = (successor ω)^[n] e := by
  change l.IsChain (fun d f ↦ successor ω d = f) at h
  rw [List.isChain_iff_getElem] at h
  intro n
  induction n with
  | zero =>
    intro hn
    cases l with
    | nil => simp at hn
    | cons hd tl => simpa using hfirst
  | succ n ih =>
    intro hn
    rw [← h n hn, ih (by omega), iterate_succ_apply']

/-- A followed list starting at an inward stub is exactly an initial segment
of the terminal trace if all of its non-final darts end inside the cut. -/
theorem isPrefix_cutTrace {inside : Finset Vertex} (a : CutStub inside) (ω : Config)
    (l : List Dart) (hfirst : l.head? = some a.dart) (hf : TraceSegment.follows ω l)
    (hinside : ∀ i (hi : i + 1 < l.length), (l[i]'(by omega)).head ∈ inside) :
    List.IsPrefix l (a.trace ω) := by
  have hget := follows_getElem_iterate ω a.dart l hfirst hf
  have hlen : l.length ≤ (a.trace ω).length := by
    by_contra! hlong
    have hi : a.exitIndex ω + 1 < l.length := by simpa using hlong
    have hx := hinside (a.exitIndex ω) hi
    rw [hget] at hx
    exact a.head_exitIndex ω hx
  apply List.prefix_iff_getElem.mpr
  refine ⟨hlen, fun i hi ↦ ?_⟩
  rw [hget, a.trace_getElem]

/-- Derive the exact inverse replay from a finite geometric splice ending
on the tag. No information beyond that tag is needed in the proof. -/
theorem traceBeforeTag_eq_of_followed_prefix {inside : Finset Vertex} (a : CutStub inside)
    (ω : Config) (tag hit : Dart) (l : List Dart)
    (hfirst : (l ++ [hit]).head? = some a.dart)
    (hfollow : TraceSegment.follows ω (l ++ [hit]))
    (hinside : ∀ d ∈ l, d.head ∈ inside)
    (hhit : hit.bond = tag.bond) (hbefore : ∀ d ∈ l, d.bond ≠ tag.bond) :
    traceBeforeTag a ω tag = l := by
  have hp := isPrefix_cutTrace a ω (l ++ [hit]) hfirst hfollow (by
    intro i hi
    have hil : i < l.length := by simpa using hi
    simpa only [List.getElem_append_left hil] using
      hinside l[i] (List.getElem_mem (l := l) hil))
  refine traceBeforeTag_of_split a ω tag hit l ((a.trace ω).drop (l ++ [hit]).length) ?_ hhit hbefore
  simpa only [List.append_assoc, List.singleton_append] using (List.prefix_iff_eq_append.mp hp).symm

/-- A closed followed list yields periodicity of each of its occurrences.
The proof also covers a tag supplied in the opposite orientation. -/
theorem periodic_of_closed_trace (ω : Config) (first tag : Dart) (rest : List Dart)
    (h : TraceSegment.follows ω ((first :: rest) ++ [first]))
    (htag : ∃ d ∈ first :: rest, d.bond = tag.bond) : Periodic ω tag := by
  have hh : ((first :: rest) ++ [first]).head? = some first := by simp
  have hget := follows_getElem_iterate ω first ((first :: rest) ++ [first]) hh h
  have hperiod : IsPeriodicPt (successor ω) (first :: rest).length first := by
    have hn : (first :: rest).length < ((first :: rest) ++ [first]).length := by simp
    have he := hget (first :: rest).length hn
    rw [List.getElem_append_right (by rfl)] at he
    change (successor ω)^[((first :: rest).length)] first = first
    simpa using he.symm
  obtain ⟨d, hd, hb⟩ := htag
  obtain ⟨i, hi, hdi⟩ := List.getElem_of_mem hd
  have hi' : i < ((first :: rest) ++ [first]).length := lt_of_lt_of_le hi (by simp)
  have he := hget i hi'
  rw [List.getElem_append_left hi, hdi] at he
  have hdper : Periodic ω d := ⟨(first :: rest).length, by simp, he ▸ hperiod.apply_iterate i⟩
  rcases (Dart.bond_eq_iff d tag).mp hb with rfl | hd
  · exact hdper
  · exact (periodic_reverse ω tag).mp (hd ▸ hdper)

/-- Follow the old darts through two switches. Each followed adjacent pair
has either the old successor away from the two sites, or the prescribed
port match at its own changed site. This formulation permits several
passes in a candidate list while selecting the exact transition source. -/
theorem follows_twoSwitch {ω : Config} {x y : Vertex} (hxy : x ≠ y)
    (p q : Pairing) (l : List Dart)
    (h : l.IsChain (fun a b ↦
      (a.head = x ∧ b.tail = x ∧ p.mate a.direction.opposite = b.direction) ∨
      (a.head = y ∧ b.tail = y ∧ q.mate a.direction.opposite = b.direction) ∨
      (a.head ≠ x ∧ a.head ≠ y ∧ successor ω a = b))) :
    TraceSegment.follows (switch (switch ω x p) y q) l := by
  apply h.imp
  intro a b hr
  rcases hr with ⟨ha, hb, hp⟩ | ⟨ha, hb, hq⟩ | ⟨ha, hb, he⟩
  · rw [successor_switch_eq_of_ne _ _ _ _ (by simpa [ha] using hxy)]
    exact successor_switch_at ω x p a b ha hb hp
  · exact successor_switch_at (switch ω x p) y q a b ha hb hq
  · rw [successor_switch_eq_of_ne _ _ _ _ hb, successor_switch_eq_of_ne _ _ _ _ ha, he]

/-- A local two-switch join with a checked closing dart yields periodicity
of the tagged physical bond in the switched field. -/
theorem periodic_after_twoSwitch {ω : Config} {x y : Vertex} (hxy : x ≠ y)
    (p q : Pairing) (first tag : Dart) (rest : List Dart)
    (h : ((first :: rest) ++ [first]).IsChain (fun a b ↦
      (a.head = x ∧ b.tail = x ∧ p.mate a.direction.opposite = b.direction) ∨
      (a.head = y ∧ b.tail = y ∧ q.mate a.direction.opposite = b.direction) ∨
      (a.head ≠ x ∧ a.head ≠ y ∧ successor ω a = b)))
    (htag : ∃ d ∈ first :: rest, d.bond = tag.bond) :
    Periodic (switch (switch ω x p) y q) tag :=
  periodic_of_closed_trace _ first tag rest (follows_twoSwitch hxy p q _ h) htag

/-- Swap the outgoing partners of two distinct incoming passages. -/
def crossPairing (old : Pairing) (a b : Direction) : Pairing :=
  pairingFor a (old.mate b)

theorem crossPairing_mates (old : Pairing) (a b : Direction) (hne : a ≠ b)
    (hsep : old.mate a ≠ b) :
    (crossPairing old a b).mate a = old.mate b ∧
      (crossPairing old a b).mate b = old.mate a ∧ crossPairing old a b ≠ old := by
  cases old <;> cases a <;> cases b <;>
    simp_all [crossPairing, pairingFor, Pairing.mate, Direction.opposite]

theorem contact_consumes_ports (old : Pairing) (a b : Direction) (hne : a ≠ b)
    (hsep : old.mate a ≠ b) (d : Direction) :
    d = a ∨ d = b ∨ d = old.mate a ∨ d = old.mate b := by
  cases old <;> cases a <;> cases b <;> cases d <;>
    simp_all [Pairing.mate, Direction.opposite]

theorem dart_eq_of_head_direction_eq (a b : Dart) (hh : a.head = b.head)
    (hd : a.direction = b.direction) : a = b := by
  apply Dart.ext _ hd
  change a.tail + a.direction.step = b.tail + b.direction.step at hh
  rw [hd] at hh
  exact add_right_cancel hh

/-- Two different old passages at a common head use all four ports. Thus
an earlier trace avoiding their four physical bonds cannot visit the switch. -/
theorem contact_consumes_bonds (ω : Config) (a b d : Dart)
    (hh : a.head = b.head) (hd : d.head = a.head)
    (hne : a.direction.opposite ≠ b.direction.opposite)
    (hsep : (ω a.head).mate a.direction.opposite ≠ b.direction.opposite) :
    d.bond = a.bond ∨ d.bond = b.bond ∨
      d.bond = (successor ω a).bond ∨ d.bond = (successor ω b).bond := by
  rcases contact_consumes_ports (ω a.head) a.direction.opposite b.direction.opposite
    hne hsep d.direction.opposite with h | h | h | h
  · left
    congr 1
    exact dart_eq_of_head_direction_eq d a hd (by simpa using congrArg Direction.opposite h)
  · right; left
    congr 1
    exact dart_eq_of_head_direction_eq d b (hd.trans hh) (by simpa using congrArg Direction.opposite h)
  · right; right; left
    apply (Dart.bond_eq_iff _ _).mpr (Or.inr ?_)
    apply dart_eq_of_head_direction_eq
    · simpa only [Dart.head_reverse, successor_tail] using hd
    · change d.direction = ((ω a.head).mate a.direction.opposite).opposite
      simpa only [Direction.opposite_opposite] using congrArg Direction.opposite h
  · right; right; right
    apply (Dart.bond_eq_iff _ _).mpr (Or.inr ?_)
    apply dart_eq_of_head_direction_eq
    · simpa only [Dart.head_reverse, successor_tail] using hd.trans hh
    · change d.direction = ((ω b.head).mate b.direction.opposite).opposite
      rw [← hh]
      simpa only [Direction.opposite_opposite] using congrArg Direction.opposite h

/-- A concrete switch of the two old routes swaps their continuations. -/
theorem cross_successors (ω : Config) (a b : Dart) (hh : a.head = b.head)
    (hne : a.direction.opposite ≠ b.direction.opposite)
    (hsep : (ω a.head).mate a.direction.opposite ≠ b.direction.opposite) :
    let p := crossPairing (ω a.head) a.direction.opposite b.direction.opposite
    successor (switch ω a.head p) a = successor ω b ∧
      successor (switch ω a.head p) b = successor ω a ∧ p ≠ ω a.head := by
  let p := crossPairing (ω a.head) a.direction.opposite b.direction.opposite
  obtain ⟨ha, hb, hp⟩ := crossPairing_mates (ω a.head) a.direction.opposite
    b.direction.opposite hne hsep
  refine ⟨successor_switch_at ω a.head p a (successor ω b) rfl
    ((successor_tail ω b).trans hh.symm) ?_,
    successor_switch_at ω a.head p b (successor ω a) hh.symm (successor_tail ω a) hb, hp⟩
  change p.mate a.direction.opposite = (ω b.head).mate b.direction.opposite
  rw [← hh]
  exact ha

theorem dart_head_ne_tail (d : Dart) : d.head ≠ d.tail := by
  rcases d with ⟨⟨x, y⟩, a⟩
  cases a <;> simp [Dart.head, Direction.step]

/-- The two contact ports belong to different local passages whenever
the two followed lists use disjoint bond supports. -/
theorem contact_port_hypotheses_of_disjoint (ω : Config) (left right : List Dart)
    (a b : Dart) (ha : a ∈ left) (ha' : successor ω a ∈ left) (hb : b ∈ right)
    (hh : a.head = b.head)
    (hdis : Disjoint (TraceSegment.support left) (TraceSegment.support right)) :
    a.direction.opposite ≠ b.direction.opposite ∧
      (ω a.head).mate a.direction.opposite ≠ b.direction.opposite := by
  have hAl : a.bond ∈ TraceSegment.support left :=
    List.mem_toFinset.mpr (List.mem_map_of_mem ha)
  have hAl' : (successor ω a).bond ∈ TraceSegment.support left :=
    List.mem_toFinset.mpr (List.mem_map_of_mem ha')
  have hBr : b.bond ∈ TraceSegment.support right :=
    List.mem_toFinset.mpr (List.mem_map_of_mem hb)
  constructor
  · intro hn
    have he := dart_eq_of_head_direction_eq a b hh (by simpa using congrArg Direction.opposite hn)
    exact Finset.disjoint_left.mp hdis (he ▸ hAl) hBr
  · intro hn
    have he : successor ω a = b.reverse := Dart.ext
      ((successor_tail ω a).trans hh) hn
    rw [he, Dart.bond_reverse] at hAl'
    exact Finset.disjoint_left.mp hdis hAl' hBr

/-- The contact is visited only once in each of the two bond-simple paths.
Here the left path is oriented into its chosen switch occurrence. -/
theorem contact_unique_left_arrival (ω : Config) (left right : List Dart)
    (a b d : Dart) (ha : a ∈ left) (ha' : successor ω a ∈ left)
    (hb : b ∈ right) (hb' : successor ω b ∈ right)
    (hd : d ∈ left) (hh : a.head = b.head) (hdh : d.head = a.head)
    (hnodup : (left.map Dart.bond).Nodup)
    (hdis : Disjoint (TraceSegment.support left) (TraceSegment.support right)) :
    d = a := by
  have ⟨hne, hsep⟩ := contact_port_hypotheses_of_disjoint ω left right a b ha ha' hb hh hdis
  have hdl : d.bond ∈ TraceSegment.support left :=
    List.mem_toFinset.mpr (List.mem_map_of_mem hd)
  rcases contact_consumes_bonds ω a b d hh hdh hne hsep with he | he | he | he
  · exact List.inj_on_of_nodup_map hnodup hd ha he
  · exact (Finset.disjoint_left.mp hdis (he ▸ hdl)
      (List.mem_toFinset.mpr (List.mem_map_of_mem hb))).elim
  · have he' := List.inj_on_of_nodup_map hnodup hd ha' he
    have hloop : (successor ω a).head = (successor ω a).tail :=
      (he' ▸ hdh).trans (successor_tail ω a).symm
    exact (dart_head_ne_tail _ hloop).elim
  · exact (Finset.disjoint_left.mp hdis (he ▸ hdl)
      (List.mem_toFinset.mpr (List.mem_map_of_mem hb'))).elim

/-- A directed leg of a closing operation, with explicit occurrences at
the two endpoints. Interior transition sources avoid the switch sites. -/
structure ClosingLeg (ω : Config) (x y : Vertex) where
  darts : List Dart
  first : Dart
  last : Dart
  head_eq : darts.head? = some first
  last_eq : darts.getLast? = some last
  followed : TraceSegment.follows ω darts
  avoids : ∀ d ∈ darts.dropLast, d.head ≠ x ∧ d.head ≠ y
  from_site : first.tail = x
  to_site : last.head = y

theorem ClosingLeg.follows_after_switches {ω : Config} {x y : Vertex}
    (leg : ClosingLeg ω x y) (p q : Pairing) :
    TraceSegment.follows (switch (switch ω x p) y q) leg.darts :=
  follows_switch_of_avoids (switch ω x p) y q leg.darts
    (follows_switch_of_avoids ω x p leg.darts leg.followed (fun d hd ↦ (leg.avoids d hd).1))
    (fun d hd ↦ (leg.avoids d hd).2)

/-- The tagged leg and the oppositely oriented route leg close at the
two switched sites. The tagged bond is therefore periodic in the output. -/
theorem rooted_cycle_of_joined_legs {ω : Config} {x y : Vertex} (hxy : x ≠ y)
    (tagged : ClosingLeg ω x y) (route : ClosingLeg ω y x) (p q : Pairing) (tag : Dart)
    (hp : p.mate route.last.direction.opposite = tagged.first.direction)
    (hq : q.mate tagged.last.direction.opposite = route.first.direction)
    (htag : ∃ d ∈ tagged.darts, d.bond = tag.bond) :
    Periodic (switch (switch ω x p) y q) tag := by
  let ν := switch (switch ω x p) y q
  have hfirst : successor ν route.last = tagged.first := by
    have hne : route.last.head ≠ y := by rw [route.to_site]; exact hxy
    change successor (switch (switch ω x p) y q) route.last = tagged.first
    rw [successor_switch_eq_of_ne _ _ _ _ hne]
    exact successor_switch_at ω x p _ _ route.to_site tagged.from_site hp
  have hsecond : successor ν tagged.last = route.first :=
    successor_switch_at (switch ω x p) y q _ _ tagged.to_site route.from_site hq
  have htagged := tagged.follows_after_switches p q
  have hroute := route.follows_after_switches q p
  rw [switch_comm ω hxy.symm q p] at hroute
  have hchain : TraceSegment.follows ν (tagged.darts ++ route.darts) := by
    apply List.isChain_append.mpr ⟨htagged, hroute, ?_⟩
    intro a ha b hb
    rw [tagged.last_eq, Option.mem_def, Option.some.injEq] at ha
    rw [route.head_eq, Option.mem_def, Option.some.injEq] at hb
    simpa [ha, hb] using hsecond
  have hroute_ne : route.darts ≠ [] := by
    intro he
    have hh := route.head_eq
    simp [he] at hh
  have hclosed : TraceSegment.follows ν ((tagged.darts ++ route.darts) ++ [tagged.first]) := by
    apply List.isChain_append.mpr ⟨hchain, List.IsChain.singleton _, ?_⟩
    intro a ha b hb
    rw [List.getLast?_append_of_ne_nil _ hroute_ne, route.last_eq,
      Option.mem_def, Option.some.injEq] at ha
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
    simpa [ha, hb] using hfirst
  have hh : (tagged.darts ++ route.darts).head? = some tagged.first := by
    simp [List.head?_append, tagged.head_eq]
  cases he : tagged.darts ++ route.darts with
  | nil => simp [he] at hh
  | cons a rest =>
    have ha : a = tagged.first := by simpa [he] using hh
    subst a
    rw [he] at hclosed
    obtain ⟨d, hd, ht⟩ := htag
    have hm : d ∈ tagged.darts ++ route.darts := List.mem_append_left _ hd
    rw [he] at hm
    exact periodic_of_closed_trace ν tagged.first tag rest hclosed ⟨d, hm, ht⟩

/-- When a followed circuit is presented starting at the tag, the sites
tested by the rooted decoder are precisely the heads of its darts.
The presentation may traverse the circuit more than once. -/
theorem cycleSites_eq_of_closed_trace (ω : Config) (tag : Dart) (rest : List Dart)
    (h : TraceSegment.follows ω ((tag :: rest) ++ [tag])) :
    cycleSites ω tag = ((tag :: rest).map Dart.head).toFinset := by
  have hget := follows_getElem_iterate ω tag _ (by simp : ((tag :: rest) ++ [tag]).head? = some tag) h
  let m := (tag :: rest).length
  have hm : IsPeriodicPt (successor ω) m tag := by
    have he := hget m (by simp [m])
    rw [List.getElem_append_right (by rfl)] at he
    change (successor ω)^[m] tag = tag
    simpa [m] using he.symm
  have hmpos : 0 < m := by simp [m]
  have hp := hm.minimalPeriod_pos hmpos
  have hple := hm.minimalPeriod_le hmpos
  ext x
  simp only [cycleSites, Finset.mem_image, Finset.mem_range, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨n, hn, rfl⟩
    have hi : n < (tag :: rest).length := hn.trans_le hple
    have hd := hget n (lt_of_lt_of_le hi (by simp))
    rw [List.getElem_append_left hi] at hd
    exact ⟨(tag :: rest)[n], List.getElem_mem hi, congrArg Dart.head hd⟩
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem hd
    have hdi := hget i (lt_of_lt_of_le hi (by simp))
    rw [List.getElem_append_left hi, he] at hdi
    refine ⟨i % minimalPeriod (successor ω) tag, Nat.mod_lt _ hp, ?_⟩
    rw [iterate_mod_minimalPeriod_eq, ← hdi]

end Lorentz.Surgery
