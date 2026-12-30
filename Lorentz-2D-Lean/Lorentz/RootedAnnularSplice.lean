module

public import Lorentz.RootedAnnularContacts
public import Lorentz.StripSwitch

@[expose] public section

namespace Lorentz.Surgery

open Geometry Function
open scoped Classical

/-- A contact between two old passages is switched by pairing their
incoming ports to one another. The other two ports also pair together. -/
private theorem closeContact_mates (old : Pairing) (a b : Direction)
    (hne : a ≠ b) (hsep : old.mate a ≠ b) :
    let p := pairingFor a b
    p.mate a = b ∧ p.mate b = a ∧ p.mate (old.mate a) = old.mate b ∧
      p.mate (old.mate b) = old.mate a ∧ p ≠ old := by
  cases old <;> cases a <;> cases b <;>
    simp_all [pairingFor,Pairing.mate,Direction.opposite]

private theorem closeContact_successors (ω : Config) (a b : Dart)
    (hh : a.head = b.head) (hne : a.direction.opposite ≠ b.direction.opposite)
    (hsep : (ω a.head).mate a.direction.opposite ≠ b.direction.opposite) :
    let p := pairingFor a.direction.opposite b.direction.opposite
    let τ := switch ω a.head p
    successor τ a = b.reverse ∧ successor τ b = a.reverse ∧
      successor τ (successor ω a).reverse = successor ω b ∧
      successor τ (successor ω b).reverse = successor ω a ∧ p ≠ ω a.head := by
  let p := pairingFor a.direction.opposite b.direction.opposite
  let τ := switch ω a.head p
  obtain ⟨ha,hb,hc,hd,hne'⟩ :=
    closeContact_mates (ω a.head) a.direction.opposite b.direction.opposite hne hsep
  refine ⟨successor_switch_at ω a.head p _ _ rfl hh.symm ha,
    successor_switch_at ω a.head p _ _ hh.symm rfl hb, ?_, ?_, hne'⟩
  · apply successor_switch_at ω a.head p _ _
      (by rw [Dart.head_reverse,successor_tail]) ((successor_tail ω b).trans hh.symm)
    change p.mate ((ω a.head).mate a.direction.opposite).opposite.opposite =
      (ω b.head).mate b.direction.opposite
    rwa [Direction.opposite_opposite,← hh]
  · apply successor_switch_at ω a.head p _ _
      (by rw [Dart.head_reverse,successor_tail,hh]) (successor_tail ω a)
    change p.mate ((ω b.head).mate b.direction.opposite).opposite.opposite =
      (ω a.head).mate a.direction.opposite
    rwa [Direction.opposite_opposite,← hh]

private theorem follows_append_at {ω : Config} {L R : List Dart} {a b : Dart}
    (hL : TraceSegment.follows ω L) (hR : TraceSegment.follows ω R)
    (ha : L.getLast? = some a) (hb : R.head? = some b) (hs : successor ω a = b) :
    TraceSegment.follows ω (L ++ R) := by
  apply List.isChain_append.mpr ⟨hL,hR,?_⟩
  intro x hx y hy
  simp only [ha,hb,Option.mem_def,Option.some.injEq] at hx hy
  simpa [hx,hy] using hs

private theorem follows_prefix {ω : Config} {L R : List Dart}
    (h : TraceSegment.follows ω (L ++ R)) : TraceSegment.follows ω L :=
  (List.isChain_append.mp h).1

private theorem follows_suffix {ω : Config} {L R : List Dart}
    (h : TraceSegment.follows ω (L ++ R)) : TraceSegment.follows ω R :=
  (List.isChain_append.mp h).2.1

/-- Decompose a terminal trace into the segment ending at the selected
interior arrival and the nonempty continuation leaving it. -/
structure TerminalContactCut {inside : Finset Vertex} (ω : Config) (stub : CutStub inside)
    (a : Dart) where
  before : List Dart
  after : List Dart
  trace_eq : stub.trace ω = (before ++ [a]) ++ after
  after_ne : after ≠ []

theorem TerminalContactCut.ends {inside : Finset Vertex} {ω : Config} {stub : CutStub inside}
    {a : Dart} (K : TerminalContactCut ω stub a) :
    K.after.head? = some (successor ω a) := by
  obtain ⟨b,t,hs⟩ := List.exists_cons_of_ne_nil K.after_ne
  have h := stub.trace_follows ω
  rw [K.trace_eq,hs] at h
  have hj := (List.isChain_append.mp h).2.2 a (by simp) b (by simp)
  simpa only [hs,List.head?_cons,hj]

theorem TerminalContactCut.arrivals {inside : Finset Vertex} {ω : Config} {stub : CutStub inside}
    {a : Dart} (K : TerminalContactCut ω stub a) :
    a ∈ (stub.trace ω).dropLast ∧ successor ω a ∈ stub.trace ω := by
  obtain ⟨b,t,hs⟩ := List.exists_cons_of_ne_nil K.after_ne
  have ht := K.ends
  rw [hs,List.head?_cons,Option.some.injEq] at ht
  rw [K.trace_eq,hs,List.dropLast_append_cons]
  exact ⟨List.mem_append_left _ (by simp),List.mem_append_right _ (by simp [ht])⟩

/-- The two possible forward pieces at an interior contact are supplied
by the original trace, including the particular occurrence index. -/
theorem exists_terminalContactCut {inside : Finset Vertex} (ω : Config)
    (stub : CutStub inside) (a : Dart) (ha : a ∈ (stub.trace ω).dropLast) :
    Nonempty (TerminalContactCut ω stub a) := by
  obtain ⟨pre, post, h⟩ := terminal_trace_split_at stub ω a ha
  exact ⟨⟨pre,successor ω a :: post,by simpa using h,by simp⟩⟩

/-- Compute both roles of a contact between two actual terminal traces.
The two inward traces exchange the *reversed* opposing prefixes. This
is the local pairing used by the fixed-bond closing surgery. -/
theorem terminal_trace_after_closeContact {inside : Finset Vertex} {ω : Config}
    (left right : CutStub inside) (a b : Dart)
    (K : TerminalContactCut ω left a) (L : TerminalContactCut ω right b)
    (hh : a.head = b.head)
    (hdis : Disjoint (TraceSegment.support (left.trace ω)) (TraceSegment.support (right.trace ω))) :
    let p := pairingFor a.direction.opposite b.direction.opposite
    left.trace (switch ω a.head p) =
      (K.before ++ [a]) ++ ((L.before ++ [b]).reverse.map Dart.reverse) ∧ p ≠ ω a.head := by
  let p := pairingFor a.direction.opposite b.direction.opposite
  let out := switch ω a.head p
  let pre := K.before ++ [a]
  let post := (L.before ++ [b]).reverse.map Dart.reverse
  have ha0 := K.arrivals
  have hb0 := L.arrivals
  have ha := List.mem_of_mem_dropLast ha0.1
  have hb := List.mem_of_mem_dropLast hb0.1
  obtain ⟨hne,hsep⟩ := contact_port_hypotheses_of_disjoint ω _ _ a b ha ha0.2 hb hh hdis
  have hports := closeContact_successors ω a b hh hne hsep
  have hlast : pre.getLast? = some a := by simp [pre]
  have hhead : post.head? = some b.reverse := by simp [post,List.reverse_append]
  have hstart : pre.head? = some left.dart := by
    have he := terminal_head?_eq left ω
    rw [K.trace_eq] at he
    simpa [pre,List.head?_append] using he
  have hend : post.getLast? = some right.dart.reverse := by
    have he := terminal_head?_eq right ω
    rw [L.trace_eq] at he
    have h' : (L.before ++ [b]).head? = some right.dart := by simpa [List.head?_append] using he
    change ((L.before ++ [b]).reverse.map Dart.reverse).getLast? = _
    rw [List.getLast?_map,List.getLast?_reverse,h']
    rfl
  have hl : TraceSegment.follows ω pre := by
    have h := left.trace_follows ω
    rw [K.trace_eq] at h
    exact follows_prefix h
  have hr : TraceSegment.follows ω post := by
    have h := right.trace_follows ω
    rw [L.trace_eq] at h
    exact follows_reverse ω _ (follows_prefix h)
  have hpre (d : Dart) (hd : d ∈ pre.dropLast) : d.head ≠ a.head := by
    intro hdhead
    have hd' : d ∈ K.before := by simpa [pre,List.dropLast_concat] using hd
    have ht := left.trace_bond_nodup ω
    rw [K.trace_eq, List.append_assoc, List.singleton_append, List.map_append,List.nodup_append] at ht
    have hdL : d ∈ left.trace ω := by rw [K.trace_eq]; simp [hd']
    have he := contact_unique_left_arrival ω _ _ a b d ha ha0.2 hb hb0.2 hdL hh hdhead
      (left.trace_bond_nodup ω) hdis
    exact ht.2.2 _ (List.mem_map_of_mem hd') _ (by simp) (congrArg Dart.bond he)
  have hpost (d : Dart) (hd : d ∈ post.dropLast) : d.head ≠ a.head := by
    intro hdhead
    obtain ⟨e,he,hed⟩ := List.mem_map.mp (List.mem_of_mem_dropLast hd)
    have he' : e ∈ right.trace ω := by
      rw [L.trace_eq]
      exact List.mem_append_left _ (List.mem_reverse.mp he)
    have htail : e.tail = b.head := by
      rw [← hed,Dart.head_reverse] at hdhead
      exact hdhead.trans hh
    obtain ⟨t,ht,het⟩ := List.getElem_of_mem he'
    by_cases ht0 : t = 0
    · subst t
      rw [right.trace_getElem,iterate_zero_apply] at het
      exact right.tail_outside (het.symm ▸ htail.symm ▸ terminal_dropLast_head_inside right ω hb0.1)
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht0
      have hj : j < (right.trace ω).length := by omega
      let c := (right.trace ω)[j]
      have hc : successor ω c = e := by
        dsimp [c]
        rw [← het,right.trace_getElem,← iterate_succ_apply' (f := successor ω),right.trace_getElem]
      have hhead' : c.head = b.head := by rw [← successor_tail ω c,hc,htail]
      have hcb := contact_unique_left_arrival ω _ _ b a c hb hb0.2 ha ha0.2
        (List.getElem_mem hj) hh.symm hhead' (right.trace_bond_nodup ω) hdis.symm
      have hafter : e ∈ L.after := by
        have hx : e = successor ω b := hc.symm.trans (congrArg (successor ω) hcb)
        exact List.mem_of_getElem? (i := 0) (by rw [← List.head?_eq_getElem?, L.ends, ← hx])
      have hn := right.trace_bond_nodup ω
      rw [L.trace_eq,List.map_append,List.nodup_append] at hn
      exact hn.2.2 _ (List.mem_map_of_mem (List.mem_reverse.mp he)) _
        (List.mem_map_of_mem hafter) rfl
  have hf : TraceSegment.follows out (pre ++ post) :=
    follows_append_at (follows_switch_of_avoids ω a.head p pre hl hpre)
      (follows_switch_of_avoids ω a.head p post hr hpost) hlast hhead hports.1
  have hread (d : Dart) (hd : d ∈ (pre ++ post).dropLast) : d.head ∈ inside := by
    have hpost_ne : post ≠ [] := by intro he; rw [he] at hhead; cases hhead
    have hparts : (pre ++ post).dropLast = pre ++ post.dropLast := by
      obtain ⟨c,r,hr⟩ := List.exists_cons_of_ne_nil hpost_ne
      simp [hr,List.dropLast_append_cons]
    rw [hparts,List.mem_append] at hd
    rcases hd with hd | hd
    · apply terminal_dropLast_head_inside left ω
      obtain ⟨c,r,hr⟩ := List.exists_cons_of_ne_nil K.after_ne
      rw [K.trace_eq,hr,List.dropLast_append_cons]
      exact List.mem_append_left _ hd
    · -- Reversing the prefix makes the old inward dart its outgoing last dart.
      obtain ⟨e,he,hde⟩ := List.mem_map.mp (List.mem_of_mem_dropLast hd)
      have hne : e ≠ right.dart := by
        intro h
        have hq : d = right.dart.reverse := hde.symm.trans (congrArg Dart.reverse h)
        have hn := right.trace_bond_nodup ω
        rw [L.trace_eq,List.map_append,List.nodup_append] at hn
        have hn' : (post.map Dart.bond).Nodup := by
          simpa only [post,List.map_map,Function.comp_def,Dart.bond_reverse,List.map_reverse,
            List.nodup_reverse] using hn.1
        have hlastD : post = post.dropLast ++ [right.dart.reverse] :=
          (List.dropLast_append_getLast? _ (by rw [hend]; rfl)).symm
        rw [hlastD,List.map_append,List.nodup_append] at hn'
        exact hn'.2.2 _ (List.mem_map_of_mem hd) _ (by simp [hq]) (congrArg Dart.bond hq)
      have heR : e ∈ right.trace ω := by
        rw [L.trace_eq]
        exact List.mem_append_left _ (List.mem_reverse.mp he)
      obtain ⟨t,ht,heq⟩ := List.getElem_of_mem heR
      have hp : 0 < t := by
        by_contra! h
        have ht0 : t = 0 := by omega
        subst t
        rw [right.trace_getElem,iterate_zero_apply] at heq
        exact hne heq.symm
      rw [← hde,Dart.head_reverse,← heq,right.trace_getElem]
      exact CutStub.iterate_tail_inside right ω t hp (by simpa using ht)
  change left.trace out = pre ++ post ∧ _
  refine ⟨(eq_cutTrace_of_follows_exit left _ _ (by simp [List.head?_append,hstart]) hf ?_ ?_).symm,
    hports.2.2.2.2⟩
  · intro i hi
    apply hread
    have hi' : i < (pre ++ post).dropLast.length := by rw [List.length_dropLast]; omega
    simpa only [List.getElem_dropLast] using List.getElem_mem (l := (pre ++ post).dropLast) hi'
  · refine ⟨right.dart.reverse,?_ ,?_⟩
    · have hpost_ne : post ≠ [] := by intro he; rw [he] at hend; cases hend
      simp [List.getLast?_append_of_ne_nil _ hpost_ne,hend]
    · rw [Dart.head_reverse]
      exact right.tail_outside

/-- Two old arrivals in a bond-simple trace use all four ports at their
common site. Every arrival at that site in the trace is one of the two. -/
theorem two_arrivals_cover_site {ω : Config} {L : List Dart}
    {a b : Dart} (ha : a ∈ L) (hb : b ∈ L) (ha' : successor ω a ∈ L)
    (hb' : successor ω b ∈ L) (hne : a ≠ b) (hh : a.head = b.head)
    (hL : (L.map Dart.bond).Nodup) :
    a.direction.opposite ≠ b.direction.opposite ∧
    (ω a.head).mate a.direction.opposite ≠ b.direction.opposite ∧
    ∀ d ∈ L, d.head = a.head → d = a ∨ d = b := by
  have hd : a.direction.opposite ≠ b.direction.opposite := by
    intro he
    exact hne (dart_eq_of_head_direction_eq a b hh (by simpa using congrArg Direction.opposite he))
  have hsep : (ω a.head).mate a.direction.opposite ≠ b.direction.opposite := by
    intro he
    have hbRev : successor ω a = b.reverse :=
      Dart.ext ((successor_tail ω a).trans hh) he
    have heq : (successor ω a).bond = b.bond := (congrArg Dart.bond hbRev).trans b.bond_reverse
    have heq' := List.inj_on_of_nodup_map hL ha' hb heq
    exact b.reverse_ne (hbRev.symm.trans heq')
  refine ⟨hd,hsep,?_⟩
  intro d hmem he
  rcases contact_consumes_bonds ω a b d hh he hd hsep with h | h | h | h
  · exact Or.inl (List.inj_on_of_nodup_map hL hmem ha h)
  · exact Or.inr (List.inj_on_of_nodup_map hL hmem hb h)
  · have h' := List.inj_on_of_nodup_map hL hmem ha' h
    exact (dart_head_ne_tail _ ((h' ▸ he).trans (successor_tail ω a).symm)).elim
  · have h' := List.inj_on_of_nodup_map hL hmem hb' h
    exact (dart_head_ne_tail _ (((h' ▸ he).trans hh).trans (successor_tail ω b).symm)).elim

/-- Switching two arrivals of one terminal trace closes the intervening
part into a circuit and leaves the concatenated outer pieces terminal.
The returned closed list keeps the original dart incidences. -/
theorem terminal_trace_close_between {inside : Finset Vertex} (ω : Config)
    (stub : CutStub inside) (a b : Dart) (before between after : List Dart)
    (htrace : stub.trace ω = ((before ++ [a]) ++ (between ++ [b])) ++ after)
    (hafter : after ≠ []) (hh : a.head = b.head) :
    let p := crossPairing (ω a.head) a.direction.opposite b.direction.opposite
    let out := switch ω a.head p
    stub.trace out = (before ++ [a]) ++ after ∧
      TraceSegment.follows out ((between ++ [b]) ++ [successor ω a]) ∧ p ≠ ω a.head := by
  let P := before ++ [a]
  let C := between ++ [b]
  let p := crossPairing (ω a.head) a.direction.opposite b.direction.opposite
  let out := switch ω a.head p
  have htrace' : stub.trace ω = P ++ C ++ after := htrace
  let hcutB : TerminalContactCut ω stub b :=
    ⟨P ++ between,after,by simpa only [P,C,List.append_assoc] using htrace',hafter⟩
  let hcutA : TerminalContactCut ω stub a :=
    ⟨before,C ++ after,by simpa only [P,List.append_assoc] using htrace',
      by simp [C]⟩
  have hn := stub.trace_bond_nodup ω
  rw [htrace',List.map_append,List.map_append,List.nodup_append,List.nodup_append] at hn
  have mP : a.bond ∈ P.map Dart.bond := by simp [P]
  have mC : b.bond ∈ C.map Dart.bond := by simp [C]
  have ha : a ∈ stub.trace ω := List.mem_of_mem_dropLast hcutA.arrivals.1
  have hb : b ∈ stub.trace ω := List.mem_of_mem_dropLast hcutB.arrivals.1
  have hab : a ≠ b := fun h => hn.1.2.2 _ mP _ mC (congrArg Dart.bond h)
  obtain ⟨hne,hsep,hvis⟩ := two_arrivals_cover_site ha hb hcutA.arrivals.2 hcutB.arrivals.2
    hab hh (stub.trace_bond_nodup ω)
  have hswitch := cross_successors ω a b hh hne hsep
  have hP (d : Dart) (hd : d ∈ P.dropLast) : d.head ≠ a.head := by
    intro he
    have hD : d ∈ before := by simpa [P,List.dropLast_concat] using hd
    have hdP : d ∈ P := List.mem_of_mem_dropLast hd
    have hdT : d ∈ stub.trace ω := htrace'.symm ▸ List.mem_append_left _ (List.mem_append_left _ hdP)
    rcases hvis d hdT he with rfl | rfl
    · have hp := hn.1.1
      rw [show P = before ++ [d] from rfl,List.map_append,List.nodup_append] at hp
      exact hp.2.2 _ (List.mem_map_of_mem hD) _ (by simp) rfl
    · exact hn.1.2.2 _ (List.mem_map_of_mem hdP) _ mC rfl
  have hC (d : Dart) (hd : d ∈ C.dropLast) : d.head ≠ a.head := by
    intro he
    have hD : d ∈ between := by simpa [C,List.dropLast_concat] using hd
    have hdC : d ∈ C := List.mem_of_mem_dropLast hd
    have hdT : d ∈ stub.trace ω := htrace'.symm ▸ List.mem_append_left _ (List.mem_append_right _ hdC)
    rcases hvis d hdT he with rfl | rfl
    · exact hn.1.2.2 _ mP _ (List.mem_map_of_mem hdC) rfl
    · have hc := hn.1.2.1
      rw [show C = between ++ [d] from rfl,List.map_append,List.nodup_append] at hc
      exact hc.2.2 _ (List.mem_map_of_mem hD) _ (by simp) rfl
  have hR (d : Dart) (hd : d ∈ after) : d.head ≠ a.head := by
    intro he
    have hdT : d ∈ stub.trace ω := htrace'.symm ▸ List.mem_append_right _ hd
    rcases hvis d hdT he with rfl | rfl
    · exact hn.2.2 _ (List.mem_append_left _ mP) _ (List.mem_map_of_mem hd) rfl
    · exact hn.2.2 _ (List.mem_append_right _ mC) _ (List.mem_map_of_mem hd) rfl
  have hfollow := stub.trace_follows ω
  rw [htrace'] at hfollow
  have hPf := follows_switch_of_avoids ω a.head p P
    (follows_prefix (follows_prefix hfollow)) hP
  have hCf := follows_switch_of_avoids ω a.head p C
    (follows_suffix (follows_prefix hfollow)) hC
  have hRf := follows_switch_of_avoids ω a.head p after (follows_suffix hfollow)
    (fun d hd => hR d (List.mem_of_mem_dropLast hd))
  have hlastP : P.getLast? = some a := by simp [P]
  have hlastC : C.getLast? = some b := by simp [C]
  have hheadC : C.head? = some (successor ω a) := by
    have h := hcutA.ends
    change (C ++ after).head? = _ at h
    cases between <;> simpa [C,List.head?_append] using h
  have hnew : TraceSegment.follows out (P ++ after) :=
    follows_append_at hPf hRf hlastP (show after.head? = some (successor ω b) from hcutB.ends) hswitch.1
  have hclosed : TraceSegment.follows out (C ++ [successor ω a]) :=
    follows_append_at hCf (List.IsChain.singleton _) hlastC rfl hswitch.2.1
  have hstart : (P ++ after).head? = some stub.dart := by
    have h := terminal_head?_eq stub ω
    rw [htrace'] at h
    simpa [P,List.head?_append] using h
  have hdrop (d : Dart) (hd : d ∈ (P ++ after).dropLast) :
      d ∈ (stub.trace ω).dropLast := by
    obtain ⟨e,t,he⟩ := List.exists_cons_of_ne_nil hafter
    rw [htrace',he,List.dropLast_append_cons]
    rw [he,List.dropLast_append_cons,List.mem_append] at hd
    exact hd.elim (fun h => List.mem_append_left _ (List.mem_append_left _ h))
      (fun h => List.mem_append_right _ h)
  change stub.trace out = _ ∧ _ ∧ _
  refine ⟨(eq_cutTrace_of_follows_exit stub _ _ hstart hnew ?_ ?_).symm,hclosed,hswitch.2.2⟩
  · intro i hi
    apply terminal_dropLast_head_inside stub ω
    apply hdrop
    have hi' : i < (P ++ after).dropLast.length := by rw [List.length_dropLast]; omega
    simpa only [List.getElem_dropLast] using List.getElem_mem (l := (P ++ after).dropLast) hi'
  · obtain ⟨d,hd,hdout⟩ := terminal_last_head_outside stub ω
    rw [htrace',List.getLast?_append_of_ne_nil _ hafter] at hd
    exact ⟨d,by rwa [List.getLast?_append_of_ne_nil _ hafter],hdout⟩

end Lorentz.Surgery
