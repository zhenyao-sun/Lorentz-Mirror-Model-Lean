module

public import Lorentz.CircuitTrace
public import Lorentz.RankedSwitchBounds

@[expose] public section

namespace Lorentz.Geometry

open Function Lorentz.Surgery Lorentz.Adaptive
open scoped ENNReal BigOperators

theorem circuitTrace_disjoint_terminal {inside : Finset Vertex}
    (ω : Config) (tag : Dart) (h : Periodic ω tag) (stub : CutStub inside)
    (hbox : ∀ d ∈ circuitTrace ω tag, d.head ∈ inside ∧ d.tail ∈ inside) :
    Disjoint (TraceSegment.support (stub.trace ω)) (TraceSegment.support (circuitTrace ω tag)) := by
  have hh := circuitTrace_head h
  obtain ⟨rest, hrest⟩ : ∃ rest, circuitTrace ω tag = tag :: rest := by
    rcases hc : circuitTrace ω tag with _ | ⟨d, rest⟩
    · simp [hc] at hh
    · rw [hc, List.head?_cons, Option.some.injEq] at hh
      exact ⟨rest, by rw [hh]⟩
  have hc := circuitTrace_follows_closed h
  rw [hrest] at hc hbox
  rw [Finset.disjoint_left]
  intro bond hb hd
  obtain ⟨e, he, hbond⟩ := List.mem_map.mp (List.mem_toFinset.mp hb)
  obtain ⟨d, hd, hd'⟩ := List.mem_map.mp (List.mem_toFinset.mp hd)
  rw [hrest] at hd
  exact closed_inside_excludes_terminal_tag ω tag d rest hc hbox ⟨d, hd, rfl⟩
    ⟨stub, e, he, hbond.trans hd'.symm⟩

/-- The surviving first contact of a rounded supporting return with the
whole followed circuit, before any clocks or activity choices are read. -/
theorem supporting_return_firstContact_circuit {inside : Finset Vertex}
    (stub : CutStub inside) (ω : Config) (tag last : Dart) (hperiodic : Periodic ω tag)
    (hlast : (stub.trace ω).getLast? = some last)
    (p q : Vertex) (walk : List Dart) (hwalk : EdgeWalk p walk q)
    (hsub : ∀ d ∈ walk, d ∈ circuitTrace ω tag) (s xOrigin yOrigin : ℝ) (hs : 0 < s)
    (hline : stub.dart.tail.2 = last.head.2)
    (hbase : stub.dart.tail.1 ≤ p.1 ∧ stub.dart.tail.2 ≤ p.2 ∧ p.1 < last.head.1)
    (hoffset : |(p.1 : ℝ) + 1/2 - xOrigin| ≤ 2 * s)
    (hrow : (p.2 : ℝ) - yOrigin < 21 * s / 4)
    (htube : ∀ d ∈ stub.trace ω, supportTube s
      ((d.point (1/2)).1 - xOrigin, (d.point (1/2)).2 - yOrigin))
    (hfar : ∀ d ∈ stub.trace ω, d.tail.2 ≤ q.2 ∧ d.head.2 ≤ q.2)
    (hinner : ∀ d ∈ walk, stub.dart.tail.2 < d.tail.2 ∧ stub.dart.tail.2 < d.head.2) :
    ∃ base : Arrival, contactWith ((circuitTrace ω tag).map Dart.head).toFinset
      (indexedArrivals (stub.trace ω).dropLast) = some base := by
  let R := (eraseCutTrace stub ω).map Arrival.dart ++ [last]
  let C := circuitTrace ω tag
  let sites := (C.map Dart.head).toFinset
  have hr : EdgeWalk stub.dart.tail R last.head := CutStub.erasedCutTrace_edgeWalk stub ω last hlast
  have hR : R.Sublist (stub.trace ω) := CutStub.erasedCutTrace_append_sublist stub ω last hlast
  obtain ⟨a, ha, b, hb, hc⟩ := supportTube_return_meets_arc_of_offset hr hwalk s xOrigin yOrigin hs hline hbase
    hoffset hrow (fun d hd ↦ htube d (hR.subset hd)) (fun d hd ↦ hfar d (hR.subset hd)) hinner
  have hex : ∃ w, (a.tail = w ∨ a.head = w) ∧ (b.tail = w ∨ b.head = w) := by
    rcases hc with h | h | h | h
    · exact ⟨a.tail, Or.inl rfl, Or.inl h.symm⟩
    · exact ⟨a.tail, Or.inl rfl, Or.inr h.symm⟩
    · exact ⟨a.head, Or.inr rfl, Or.inl h.symm⟩
    · exact ⟨a.head, Or.inr rfl, Or.inr h.symm⟩
  obtain ⟨w, hawa, hawb⟩ := hex
  have hdepth : stub.dart.tail.2 < w.2 := hawb.elim
    (fun he ↦ he ▸ (hinner b hb).1) (fun he ↦ he ▸ (hinner b hb).2)
  have hstart : w ≠ stub.dart.tail := by
    intro he
    rw [he] at hdepth
    exact lt_irrefl _ hdepth
  have hend : w ≠ last.head := by
    intro he
    rw [he, ← hline] at hdepth
    exact lt_irrefl _ hdepth
  obtain ⟨d, hd, hw⟩ := hr.incident_head hstart ⟨a, ha, hawa⟩
  have hret : d ∈ (eraseCutTrace stub ω).map Arrival.dart := by
    rcases List.mem_append.mp hd with hm | hm
    · exact hm
    · exact (hend ((List.mem_singleton.mp hm ▸ hw).symm)).elim
  obtain ⟨ar, har, he⟩ := List.mem_map.mp hret
  have hSite : ar.site = w := (congrArg Dart.head he).trans hw
  obtain ⟨edge, hedge, hEW⟩ := circuitTrace_head_of_incident hperiodic ⟨b, hsub b hb, hawb⟩
  have hhit : ar.site ∈ sites :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨edge, hedge, hEW.trans hSite.symm⟩)
  change ∃ base : Arrival, contactWith sites (indexedArrivals (stub.trace ω).dropLast) = some base
  unfold contactWith
  cases hh : firstContact (fun x ↦ decide (x ∈ sites))
      (erase Arrival.site (indexedArrivals (stub.trace ω).dropLast)) with
  | none =>
    have hn := List.find?_eq_none.mp hh ar har
    simp [hhit] at hn
  | some a => exact ⟨a, rfl⟩

/-- A U-return satisfying the actual supporting geometry supplies a
certified surgery contact for a tagged circuit confined to the cut. The
switch misses the protected rank cut, and its inverse needs only the
supporting line and the original marked bond. -/
theorem supporting_return_switch_circuit {inside small : Finset Vertex}
    (stub : CutStub inside) (ω : Config) (tag last : Dart) (hperiodic : Periodic ω tag)
    (hlast : (stub.trace ω).getLast? = some last)
    (hbox : ∀ d ∈ circuitTrace ω tag, d.head ∈ inside ∧ d.tail ∈ inside)
    (htagSmall : tag.head ∈ small) (havoid : ∀ d ∈ stub.trace ω, d.head ∉ small)
    (p q : Vertex) (walk : List Dart) (hwalk : EdgeWalk p walk q)
    (hsub : ∀ d ∈ walk, d ∈ circuitTrace ω tag) (s xOrigin yOrigin : ℝ) (hs : 0 < s)
    (hline : stub.dart.tail.2 = last.head.2)
    (hbase : stub.dart.tail.1 ≤ p.1 ∧ stub.dart.tail.2 ≤ p.2 ∧ p.1 < last.head.1)
    (hoffset : |(p.1 : ℝ) + 1/2 - xOrigin| ≤ 2 * s)
    (hrow : (p.2 : ℝ) - yOrigin < 21 * s / 4)
    (htube : ∀ d ∈ stub.trace ω, supportTube s
      ((d.point (1/2)).1 - xOrigin, (d.point (1/2)).2 - yOrigin))
    (hfar : ∀ d ∈ stub.trace ω, d.tail.2 ≤ q.2 ∧ d.head.2 ≤ q.2)
    (hinner : ∀ d ∈ walk, stub.dart.tail.2 < d.tail.2 ∧ stub.dart.tail.2 < d.head.2) :
    ∃ c : InteriorContact ω (circuitTrace ω tag) (stub.trace ω), c.site ∈ inside ∧ c.site ∉ small ∧
      ∃ pairing : Pairing, pairing ≠ ω c.site ∧
        ω ∈ circuitCandidatesAtLine inside (switch ω c.site pairing) tag := by
  let C := circuitTrace ω tag
  let sites := (C.map Dart.head).toFinset
  obtain ⟨base, hfirst⟩ := supporting_return_firstContact_circuit stub ω tag last hperiodic hlast p q walk
    hwalk hsub s xOrigin yOrigin hs hline hbase hoffset hrow htube hfar hinner
  let A := base.dart
  have hkeep : base ∈ eraseCutTrace stub ω := List.mem_of_find?_eq_some hfirst
  have hmem := (eraseCutTrace_sublist stub ω).subset hkeep
  have hA : A ∈ (stub.trace ω).dropLast := arrivals_mem_dart hmem
  have hbaseSite : base.site ∈ sites := by
    have hm := List.find?_some (p := fun x : Arrival ↦ decide (x.site ∈ sites)) hfirst
    exact of_decide_eq_true hm
  obtain ⟨B, hB, hBA⟩ := List.mem_map.mp (List.mem_toFinset.mp hbaseSite)
  have hh : A.head = B.head := hBA.symm
  obtain ⟨pre, post, htrace⟩ := terminal_trace_split_at stub ω A hA
  obtain ⟨middle, hrotate, hrotmem, hclosed⟩ := circuitTrace_after_contact hperiodic hB
  have hcycle : TraceSegment.follows ω ((successor ω B :: middle) ++ [B]) := by
    rw [hrotate] at hclosed
    exact (List.isChain_append.mp hclosed).1
  have hcycleN : (((successor ω B :: middle) ++ [B]).map Dart.bond).Nodup := by
    rw [← hrotate]
    exact circuitTrace_bond_nodup ω (successor ω B)
  have hmemC (a : Dart) (ha : a ∈ (successor ω B :: middle) ++ [B]) : a ∈ C :=
    (hrotmem a).mp (hrotate ▸ ha)
  have hdis := circuitTrace_disjoint_terminal ω tag hperiodic stub hbox
  have hdis' : Disjoint (TraceSegment.support (stub.trace ω))
      (TraceSegment.support ((successor ω B :: middle) ++ [B])) := by
    apply hdis.mono_right
    intro bond h
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    exact List.mem_toFinset.mpr (List.mem_map_of_mem (hmemC a ha))
  have ha : A ∈ stub.trace ω := by simp [htrace]
  have ha' : successor ω A ∈ stub.trace ω := by simp [htrace]
  have hb' : successor ω B ∈ C := hmemC _ (by simp)
  have htime : base = ⟨A, pre.length+1⟩ := by
    have hsplit : (stub.trace ω).dropLast = pre ++ A :: (successor ω A :: post).dropLast := by
      rw [htrace, List.dropLast_append_cons, List.dropLast_cons_cons]
    rw [hsplit, indexedArrivals_split, List.mem_append, List.mem_cons] at hmem
    rcases hmem with h | h | h
    · have hdup : A ∈ pre := arrivals_mem_dart h
      have hn := stub.trace_bond_nodup ω
      rw [htrace, List.map_append, List.nodup_append] at hn
      exact (hn.2.2 A.bond (List.mem_map_of_mem hdup) A.bond (by simp) rfl).elim
    · exact h
    · have hdup : A ∈ successor ω A :: post :=
        List.mem_of_mem_dropLast (arrivalsFrom_mem_dart h)
      have hn := stub.trace_bond_nodup ω
      rw [htrace, List.map_append, List.nodup_append, List.map_cons, List.nodup_cons] at hn
      exact (hn.2.1.1 (List.mem_map_of_mem hdup)).elim
  have hhead : A.head ∉ small := havoid _ ha
  have htagC : tag ∈ C := (mem_circuitTrace_iff hperiodic).mpr ⟨0, rfl⟩
  have htagRot : tag ∈ (successor ω B :: middle) ++ [B] := by rwa [← hrotate, hrotmem]
  have htagBody : tag ∈ successor ω B :: middle := by
    rcases List.mem_append.mp htagRot with he | he
    · exact he
    · have he' := List.mem_singleton.mp he
      exact (hhead (hh.trans (congrArg Dart.head he').symm ▸ htagSmall)).elim
  obtain ⟨beforeTag, afterTag, hmark, _⟩ := List.eq_append_cons_of_mem htagBody
  have heFirst : contactWith ((((successor ω B :: middle) ++ [B]).map Dart.head).toFinset)
      (indexedArrivals (stub.trace ω).dropLast) = some ⟨A, pre.length+1⟩ := by
    have hsets : (((successor ω B :: middle) ++ [B]).map Dart.head).toFinset = sites := by
      ext x
      simp only [List.mem_toFinset, List.mem_map, sites]
      rw [← hrotate]
      simp only [hrotmem]
      rfl
    rw [hsets, hfirst, ← htime]
  obtain ⟨hp, hout, hback⟩ := terminal_cycle_insert_and_recover stub ω A B tag tag pre post middle
    htrace hcycle hcycleN (fun d hd ↦ (hbox d (hmemC d hd)).1) hh hdis' heFirst beforeTag afterTag hmark rfl
  let contact : InteriorContact ω C (stub.trace ω) := ⟨B, A, hB, hb', ha, ha', hh.symm⟩
  have hIn : contact.site ∈ inside := by
    change B.head ∈ inside
    rw [← hh]
    exact terminal_dropLast_head_inside stub ω hA
  have hOut : contact.site ∉ small := by
    change B.head ∉ small
    rwa [← hh]
  let pairing := crossPairing (ω A.head) A.direction.opposite B.direction.opposite
  refine ⟨contact, hIn, hOut, pairing, ?_, ?_⟩
  · change pairing ≠ ω B.head
    rwa [← hh]
  · change ω ∈ circuitCandidatesAtLine inside (switch ω B.head pairing) tag
    rw [← hh]
    refine mem_circuitCandidatesAtLine stub ω _ tag ⟨tag, ?_, rfl⟩ hback
    change tag ∈ stub.trace (switch ω A.head
      (crossPairing (ω A.head) A.direction.opposite B.direction.opposite))
    rw [hout]
    simp only [List.mem_append, htagBody, true_or, or_true]


/-- The actual supporting-return family for one tagged circuit and one
outer line. The route count supplies bond-disjoint directed returns. -/
structure SupportingCircuitSupply (inside small : Finset Vertex) (ω : Config) (tag : Dart) where
  circuit : Periodic ω tag
  confined : ∀ d ∈ circuitTrace ω tag, d.head ∈ inside ∧ d.tail ∈ inside
  tagSmall : tag.head ∈ small
  near : Vertex
  far : Vertex
  walk : List Dart
  walkFollows : EdgeWalk near walk far
  walkOnCircuit : ∀ d ∈ walk, d ∈ circuitTrace ω tag
  scale : ℝ
  scale_pos : 0 < scale
  tangentOrigin : ℝ
  depthOrigin : ℝ
  returns : Finset (CutStub inside)
  last : returns → Dart
  last_eq : ∀ a : returns, (a.val.trace ω).getLast? = some (last a)
  line_eq : ∀ a : returns, a.val.dart.tail.2 = (last a).head.2
  bracket : ∀ a : returns, a.val.dart.tail.1 ≤ near.1 ∧ a.val.dart.tail.2 ≤ near.2 ∧ near.1 < (last a).head.1
  offset : |(near.1 : ℝ) + 1/2 - tangentOrigin| ≤ 2 * scale
  nearRow : (near.2 : ℝ) - depthOrigin < 21 * scale / 4
  inTube : ∀ a : returns, ∀ d ∈ a.val.trace ω, supportTube scale
    ((d.point (1/2)).1 - tangentOrigin, (d.point (1/2)).2 - depthOrigin)
  beyondTube : ∀ a : returns, ∀ d ∈ a.val.trace ω, d.tail.2 ≤ far.2 ∧ d.head.2 ≤ far.2
  inner : ∀ a : returns, ∀ d ∈ walk, a.val.dart.tail.2 < d.tail.2 ∧ a.val.dart.tail.2 < d.head.2
  avoidSmall : ∀ a : returns, ∀ d ∈ a.val.trace ω, d.head ∉ small
  disjointReturns : ∀ a b : returns, a ≠ b →
    Disjoint (TraceSegment.support (a.val.trace ω)) (TraceSegment.support (b.val.trace ω))

/-- Each supporting return provides a distinct change site for the same
tagged circuit, so the supply size is retained in the weighted estimate. -/
theorem SupportingCircuitSupply.switches {inside small sites : Finset Vertex}
    (hscope : inside ⊆ sites) {ω : Config} {tag : Dart}
    (supply : SupportingCircuitSupply inside small ω tag) :
    ∃ C : Finset sites, C.card = supply.returns.card ∧ ∀ x ∈ C,
      x.val ∉ small ∧ ∃ pairing : Pairing, pairing ≠ ω x.val ∧
        ω ∈ circuitCandidatesAtLine inside (switch ω x.val pairing) tag := by
  classical
  have he (a : supply.returns) := supporting_return_switch_circuit a.val ω tag (supply.last a)
    supply.circuit (supply.last_eq a) supply.confined supply.tagSmall (supply.avoidSmall a)
    supply.near supply.far supply.walk supply.walkFollows supply.walkOnCircuit supply.scale
    supply.tangentOrigin supply.depthOrigin supply.scale_pos (supply.line_eq a) (supply.bracket a) supply.offset supply.nearRow
    (supply.inTube a) (supply.beyondTube a) (supply.inner a)
  choose c hinside hsmall pairing hp hback using he
  let f (a : supply.returns) : sites := ⟨(c a).site, hscope (hinside a)⟩
  have hinj : Function.Injective f := by
    intro a b hh
    by_contra! hne
    have h₁ := (circuitTrace_disjoint_terminal ω tag supply.circuit a.val supply.confined).symm
    have h₂ := (circuitTrace_disjoint_terminal ω tag supply.circuit b.val supply.confined).symm
    exact ((c a).site_ne (c b) h₁ h₂ (supply.disjointReturns a b hne)) (congrArg Subtype.val hh)
  refine ⟨Finset.univ.image f, by simp [Finset.card_image_of_injOn hinj.injOn], ?_⟩
  intro x hx
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
  exact ⟨hsmall a, pairing a, hp a, hback a⟩

/-- Per-rank circuit-loss probability on the event where the actual
supporting return family is available. Its only multiplicity costs are
four inverse fields per line and the catalog of lines. -/
theorem circuit_loss_of_supporting_returns_of_tagReader {Line : Type*} [Fintype Line] [Nonempty Line]
    (sites small : Finset Vertex) (cut : Line → Finset Vertex) (hcut : ∀ L, cut L ⊆ sites)
    (readTag : Config → Option Dart)
    (hstable : ∀ ω x p, x ∉ small → readTag (switch ω x p) = readTag ω)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (event : Finset (sites → Pairing)) (minimumContacts : ℕ)
    (hgeometry : ∀ f : event, ∃ L : Line, ∃ tag : Dart,
      readTag (extendFilling sites f.val) = some tag ∧
      ∃ supply : SupportingCircuitSupply (cut L) small (extendFilling sites f.val) tag,
        minimumContacts ≤ supply.returns.card) :
    (minimumContacts : ℝ≥0∞) *
      (iidLaw q hq) ((fun (ω : Config) (x : sites) ↦ ω x) ⁻¹' (event : Set (sites → Pairing))) ≤
      4 * finiteEnergy q * (Fintype.card Line : ℝ≥0∞) := by
  classical
  choose L tag htag supply hcount using hgeometry
  have he (f : event) := (supply f).switches (hcut (L f))
  choose candidates hcard hcert using he
  have hpick (f : event) (x : sites) : ∃ pairing : Pairing,
      x ∈ candidates f → pairing ≠ f.val x ∧
        extendFilling sites f.val ∈ circuitCandidatesAtLine (cut (L f))
          (switch (extendFilling sites f.val) x.val pairing) (tag f) := by
    by_cases hx : x ∈ candidates f
    · obtain ⟨_, p, hp, hb⟩ := hcert f x hx
      exact ⟨p, fun _ ↦ ⟨by simpa using hp, hb⟩⟩
    · exact ⟨Pairing.straight, fun h ↦ (hx h).elim⟩
  choose p hp using hpick
  let getC (f : sites → Pairing) : Finset sites := if h : f ∈ event then candidates ⟨f,h⟩ else ∅
  let getL (f : sites → Pairing) (_ : sites) : Line :=
    if h : f ∈ event then L ⟨f,h⟩ else Classical.choice inferInstance
  let getP (f : sites → Pairing) (x : sites) : Pairing := if h : f ∈ event then p ⟨f,h⟩ x else .straight
  refine circuit_loss_weight_of_tagReader sites small cut readTag hstable q hq event minimumContacts
    getC getL getP ?_ ?_ ?_ ?_
  · intro f hf
    simpa only [getC, dite_eq_left hf, hcard] using hcount ⟨f,hf⟩
  · intro f hf x hx
    simp only [getC, dite_eq_left hf] at hx
    exact (hcert ⟨f,hf⟩ x hx).1
  · intro f hf x hx
    simp only [getC, dite_eq_left hf] at hx
    simpa only [getP, dite_eq_left hf] using (hp ⟨f,hf⟩ x hx).1
  · intro f hf x hx
    simp only [getC, dite_eq_left hf] at hx
    refine ⟨tag ⟨f,hf⟩, htag ⟨f,hf⟩, ?_⟩
    simpa only [getL, getP, dite_eq_left hf] using (hp ⟨f,hf⟩ x hx).2


/-- Per-rank circuit-loss probability on the event where the actual
supporting return family is available. Its only multiplicity costs are
four inverse fields per line and the catalog of lines. -/
theorem ranked_circuit_loss_of_supporting_returns {Line : Type*} [Fintype Line] [Nonempty Line]
    (sites small : Finset Vertex) (cut : Line → Finset Vertex) (hcut : ∀ L, cut L ⊆ sites)
    (smallTest : List Dart → Prop) (cap : ℕ) (central : ℤ) (rank : ℕ)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (event : Finset (sites → Pairing)) (minimumContacts : ℕ)
    (hgeometry : ∀ f : event, ∃ L : Line, ∃ tag : Dart,
      rankedCrossingTag small smallTest cap central (extendFilling sites f.val) rank = some tag ∧
      ∃ supply : SupportingCircuitSupply (cut L) small (extendFilling sites f.val) tag,
        minimumContacts ≤ supply.returns.card) :
    (minimumContacts : ℝ≥0∞) *
      (iidLaw q hq) ((fun (ω : Config) (x : sites) ↦ ω x) ⁻¹' (event : Set (sites → Pairing))) ≤
      4 * finiteEnergy q * (Fintype.card Line : ℝ≥0∞) := by
  exact circuit_loss_of_supporting_returns_of_tagReader sites small cut hcut
    (fun ω ↦ rankedCrossingTag small smallTest cap central ω rank)
    (rankedCrossingTag_switch_outside small smallTest cap central rank)
    q hq event minimumContacts hgeometry

end Lorentz.Geometry
