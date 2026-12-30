module

public import Lorentz.StripSwitch
public import Lorentz.SupportContacts
public import Lorentz.LocalCounts.TerminalPaths

@[expose] public section

namespace Lorentz.Geometry

open Lorentz.Surgery

/-- A concrete switch inserts a bond-disjoint circuit into a cut terminal
return. The entire inserted traversal is visible in the new terminal trace. -/
theorem terminal_trace_after_cycle_insert {inside : Finset Vertex}
    (stub : CutStub inside) (ω : Config) (a b : Dart) (pre post middle : List Dart)
    (htrace : stub.trace ω = pre ++ a :: successor ω a :: post)
    (hcycle : TraceSegment.follows ω ((successor ω b :: middle) ++ [b]))
    (hcycleNodup : (((successor ω b :: middle) ++ [b]).map Dart.bond).Nodup)
    (hinside : ∀ d ∈ ((successor ω b :: middle) ++ [b]), d.head ∈ inside)
    (hh : a.head = b.head)
    (hdis : Disjoint (TraceSegment.support (stub.trace ω))
      (TraceSegment.support ((successor ω b :: middle) ++ [b]))) :
    let p := crossPairing (ω a.head) a.direction.opposite b.direction.opposite
    p ≠ ω a.head ∧ stub.trace (switch ω a.head p) =
      (pre ++ [a]) ++ ((successor ω b :: middle) ++ [b]) ++ (successor ω a :: post) := by
  let C := (successor ω b :: middle) ++ [b]
  let p := crossPairing (ω a.head) a.direction.opposite b.direction.opposite
  let out := switch ω a.head p
  have ha : a ∈ stub.trace ω := by simp [htrace]
  have ha' : successor ω a ∈ stub.trace ω := by simp [htrace]
  have hb : b ∈ C := by simp [C]
  have hb' : successor ω b ∈ C := by simp [C]
  obtain ⟨hne,hsep⟩ := contact_port_hypotheses_of_disjoint ω _ C a b ha ha' hb hh hdis
  obtain ⟨haGo,hbGo,hnew⟩ := cross_successors ω a b hh hne hsep
  have huniqueA (d : Dart) (hd : d ∈ stub.trace ω) (he : d.head = a.head) : d = a :=
    contact_unique_left_arrival ω _ _ a b d ha ha' hb hb' hd hh he (stub.trace_bond_nodup ω) hdis
  have huniqueB (d : Dart) (hd : d ∈ C) (he : d.head = a.head) : d = b :=
    contact_unique_left_arrival ω _ _ b a d hb hb' ha ha' hd hh.symm (he.trans hh) hcycleNodup hdis.symm
  let pre' := pre ++ [a]
  let post' := successor ω a :: post
  have htrace' : stub.trace ω = pre' ++ post' := by simpa [pre', post'] using htrace
  have hnd := stub.trace_bond_nodup ω
  rw [htrace, List.map_append, List.nodup_append, List.map_cons, List.nodup_cons] at hnd
  have hpreAvoid : ∀ d ∈ pre'.dropLast, d.head ≠ a.head := by
    intro d hd he
    have hd' : d ∈ pre := by simpa [pre', eq_comm] using hd
    have h := huniqueA d (htrace ▸ List.mem_append_left _ hd') he
    exact hnd.2.2 d.bond (List.mem_map_of_mem hd') a.bond (by simp) (congrArg Dart.bond h)
  have hpostAvoid : ∀ d ∈ post'.dropLast, d.head ≠ a.head := by
    intro d hd he
    have hd' : d ∈ post' := List.mem_of_mem_dropLast hd
    have h := huniqueA d (htrace ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hd')) he
    exact hnd.2.1.1 (congrArg Dart.bond h ▸ List.mem_map_of_mem hd')
  have hCavoid : ∀ d ∈ C.dropLast, d.head ≠ a.head := by
    intro d hd he
    have hd' : d ∈ successor ω b :: middle := by
      change d ∈ ((successor ω b :: middle) ++ [b]).dropLast at hd
      rwa [List.dropLast_concat] at hd
    have h := huniqueB d (List.mem_of_mem_dropLast hd) he
    rw [List.map_append, List.nodup_append] at hcycleNodup
    exact hcycleNodup.2.2 d.bond (List.mem_map_of_mem hd') b.bond (by simp) (congrArg Dart.bond h)
  have hpre : TraceSegment.follows out pre' := follows_switch_of_avoids _ _ _ _
    (List.isChain_append.mp (htrace' ▸ stub.trace_follows ω)).1 hpreAvoid
  have hpost : TraceSegment.follows out post' := follows_switch_of_avoids _ _ _ _
    (List.isChain_append.mp (htrace' ▸ stub.trace_follows ω)).2.1 hpostAvoid
  have hC : TraceSegment.follows out C := follows_switch_of_avoids _ _ _ _ hcycle hCavoid
  have happ : TraceSegment.follows out (pre' ++ C) := by
    refine List.isChain_append.mpr ⟨hpre, hC, ?_⟩
    intro d hd e he
    have ha₀ : d = a := by simpa [pre', eq_comm] using hd
    have hb₀ : e = successor ω b := by simpa [C, eq_comm] using he
    simpa only [ha₀, hb₀] using haGo
  have hfollow : TraceSegment.follows out ((pre' ++ C) ++ post') := by
    refine List.isChain_append.mpr ⟨happ, hpost, ?_⟩
    intro d hd e he
    have hnC : C ≠ [] := by simp [C]
    have hlastC : C.getLast? = some b := by
      exact List.getLast?_concat (l := successor ω b :: middle) (a := b)
    rw [List.getLast?_append_of_ne_nil _ hnC, hlastC] at hd
    have hb₀ : d = b := List.mem_singleton.mp (by simpa only [Option.mem_some_iff, List.mem_singleton, eq_comm] using hd)
    have ha₀ : e = successor ω a := by simpa [post', eq_comm] using he
    simpa only [hb₀, ha₀] using hbGo
  have hfirst : ((pre' ++ C) ++ post').head? = some stub.dart := by
    have hx := terminal_head?_eq stub ω
    rw [htrace'] at hx
    simpa [pre', post', List.head?_append] using hx
  have hdrop : ∀ d ∈ ((pre' ++ C) ++ post').dropLast, d.head ∈ inside := by
    intro d hd
    have hh : d ∈ pre' ∨ d ∈ C ∨ d ∈ post'.dropLast := by
      simpa only [post', List.dropLast_append_cons, List.mem_append, or_assoc] using hd
    rcases hh with he | he | he
    · apply terminal_dropLast_head_inside stub ω
      rw [htrace', show (pre' ++ post').dropLast = pre' ++ post'.dropLast from
        List.dropLast_append_of_ne_nil (by simp [post'])]
      exact List.mem_append_left _ he
    · exact hinside d he
    · apply terminal_dropLast_head_inside stub ω
      rw [htrace', show (pre' ++ post').dropLast = pre' ++ post'.dropLast from
        List.dropLast_append_of_ne_nil (by simp [post'])]
      exact List.mem_append_right _ he
  have hlast : ∃ d ∈ ((pre' ++ C) ++ post').getLast?, d.head ∉ inside := by
    obtain ⟨d, hd, he⟩ := terminal_last_head_outside stub ω
    rw [htrace'] at hd
    exact ⟨d, by simpa only [List.getLast?_append_of_ne_nil _ (show post' ≠ [] by simp [post'])] using hd,
      he⟩
  refine ⟨hnew, ?_⟩
  symm
  apply eq_cutTrace_of_follows_exit stub out _ hfirst hfollow _ hlast
  intro i hi
  have hdi : i < ((pre' ++ C) ++ post').dropLast.length := by
    simp only [List.length_dropLast]
    omega
  exact hdrop _ (by simpa only [List.getElem_dropLast] using
    (List.getElem_mem (l := ((pre' ++ C) ++ post').dropLast) hdi))


private theorem arrivalsFrom_append (n : ℕ) (l r : List Dart) :
    arrivalsFrom n (l ++ r) = arrivalsFrom n l ++ arrivalsFrom (n+l.length) r := by
  simp only [arrivalsFrom, List.zipIdx_append, List.map_append]

private theorem arrivalsFrom_cons (n : ℕ) (d : Dart) (l : List Dart) :
    arrivalsFrom n (d :: l) = ⟨d,n+1⟩ :: arrivalsFrom (n+1) l := by
  simp only [arrivalsFrom, List.zipIdx_cons, List.map_cons]

private theorem arrivalsFrom_time_lower {n : ℕ} {l : List Dart} {a : Arrival}
    (h : a ∈ arrivalsFrom n l) : n < a.time := by
  obtain ⟨⟨d,k⟩, hk, rfl⟩ := List.mem_map.mp h
  have h := List.le_snd_of_mem_zipIdx hk
  dsimp at h ⊢
  omega

/-- A mark inside an inserted excursion recovers the original switch
occurrence, with the actual travel time of the surviving incoming dart. -/
theorem recover_inserted_cycle_base
    (sites : Finset Vertex) (pre post body : List Dart) (a b : Dart) (mark : ℕ)
    (hclose : b.head = a.head)
    (hbefore : ∀ d ∈ pre, d.head ≠ a.head)
    (hafter : ∀ d ∈ post, d.head ≠ a.head)
    (hbody : ∀ d ∈ body, d.head ∈ sites ∧ d.head ≠ a.head)
    (hfirst : contactWith sites (indexedArrivals (pre ++ a :: post)) = some ⟨a,pre.length+1⟩)
    (hmark : pre.length+1 < mark ∧ mark ≤ pre.length+1+body.length+1) :
    recoverBase (eraseFrom Arrival.site [] (indexedArrivals (pre ++ a :: (body ++ b :: post)))) mark =
      some ⟨a, pre.length+1⟩ := by
  let before := indexedArrivals pre
  let base : Arrival := ⟨a,pre.length+1⟩
  let older := eraseFrom Arrival.site [] before
  let after := arrivalsFrom (pre.length+1) post
  let inside := arrivalsFrom (pre.length+1) body
  let close : Arrival := ⟨b,pre.length+1+body.length+1⟩
  let later := arrivalsFrom (pre.length+1+body.length+1) post
  have hpre : base.site ∉ before.map Arrival.site := by
    rintro h
    obtain ⟨d, hd, he⟩ := List.mem_map.mp h
    exact hbefore d.dart (arrivals_mem_dart hd) he
  have hpost : base.site ∉ after.map Arrival.site := by
    rintro h
    obtain ⟨d, hd, he⟩ := List.mem_map.mp h
    exact hafter d.dart (arrivalsFrom_mem_dart hd) he
  rw [indexedArrivals_split] at hfirst
  have hfirst' : contactWith sites (before ++ base :: after) = some base := hfirst
  obtain ⟨_, hmiss, havoid⟩ := firstContact_split before after base hpre hpost hfirst'
  have hfresh : base.site ∉ older.map Arrival.site := by
    rintro h
    obtain ⟨d, hd, he⟩ := List.mem_map.mp h
    apply hpre
    exact List.mem_map.mpr ⟨d, by simpa only [List.append_nil, List.mem_reverse] using
      (eraseFrom_sublist Arrival.site [] before).subset hd, he⟩
  have hpush : eraseFrom Arrival.site [] (before ++ [base]) = base :: older := by
    rw [eraseFrom_append, eraseFrom_cons, eraseFrom_nil]
    exact eraseStep_of_fresh _ _ _ hfresh
  have hin (d : Arrival) (hd : d ∈ inside) : d.site ∉ (base :: older).map Arrival.site := by
    have hb := hbody d.dart (arrivalsFrom_mem_dart hd)
    rintro hm
    rcases List.mem_cons.mp hm with he | hm
    · exact hb.2 he
    · obtain ⟨t, ht, he⟩ := List.mem_map.mp hm
      exact hmiss t ht (he.symm ▸ hb.1)
  have hout (d : Arrival) (hd : d ∈ later) : d.site ∉ (base :: older).map Arrival.site := by
    have h : d.dart ∈ after.map Arrival.dart := by
      rw [arrivalsFrom_map_dart]
      exact arrivalsFrom_mem_dart hd
    obtain ⟨t, ht, he⟩ := List.mem_map.mp h
    have hsame : t.site = d.site := congrArg Dart.head he
    exact hsame ▸ havoid t ht
  have ht (d : Arrival) (hd : d ∈ later) : mark ≤ d.time :=
    hmark.2.trans (arrivalsFrom_time_lower hd).le
  rw [indexedArrivals_split, arrivalsFrom_append, arrivalsFrom_cons]
  change recoverBase (eraseFrom Arrival.site [] (before ++ base :: (inside ++ close :: later))) mark = some base
  rw [show before ++ base :: (inside ++ close :: later) =
    (before ++ [base]) ++ (inside ++ [close] ++ later) by simp [List.append_assoc],
    eraseFrom_append, hpush]
  exact recoverBase_after_excursion hclose hin hout ⟨by dsimp [base]; omega, hmark.1⟩ ht

/-- The proposed old configurations at a marked circuit traversal. -/
noncomputable def markedCircuitCandidates {inside : Finset Vertex} (stub : CutStub inside)
    (output : Config) (mark : ℕ) : Finset Config := by
  classical
  exact match recoverBase (eraseFrom Arrival.site [] (indexedArrivals (stub.trace output).dropLast)) mark with
    | none => ∅
    | some a => (OldChoiceSet (output a.site)).image (switch output a.site)

theorem markedCircuitCandidates_card_le {inside : Finset Vertex} (stub : CutStub inside)
    (output : Config) (mark : ℕ) : (markedCircuitCandidates stub output mark).card ≤ 2 := by
  classical
  unfold markedCircuitCandidates
  split
  · simp
  · exact Finset.card_image_le.trans (card_distinct_old_pairings _).le

/-- Replaying the marked output recovers the concrete old configuration
among the two predecessor pairing choices. -/
theorem mem_markedCircuitCandidates {inside : Finset Vertex} (stub : CutStub inside)
    (ω : Config) (p : Pairing) (a : Dart) (pre post body : List Dart) (b : Dart)
    (sites : Finset Vertex) (mark : ℕ)
    (hp : p ≠ ω a.head)
    (hout : (stub.trace (switch ω a.head p)).dropLast = pre ++ a :: (body ++ b :: post))
    (hclose : b.head = a.head)
    (hbefore : ∀ d ∈ pre, d.head ≠ a.head)
    (hafter : ∀ d ∈ post, d.head ≠ a.head)
    (hbody : ∀ d ∈ body, d.head ∈ sites ∧ d.head ≠ a.head)
    (hfirst : contactWith sites (indexedArrivals (pre ++ a :: post)) = some ⟨a,pre.length+1⟩)
    (hmark : pre.length+1 < mark ∧ mark ≤ pre.length+1+body.length+1) :
    ω ∈ markedCircuitCandidates stub (switch ω a.head p) mark := by
  classical
  have h := recover_inserted_cycle_base sites pre post body a b mark
    hclose hbefore hafter hbody hfirst hmark
  rw [markedCircuitCandidates, hout, h]
  refine Finset.mem_image.mpr ⟨ω a.head, ?_, switch_restore ω a.head p⟩
  rw [mem_oldChoiceSet]
  change ω a.head ≠ switch ω a.head p a.head
  rw [switch_at]
  exact hp.symm


/-- Read the first occurrence of a marked physical bond in either direction.
The original tag supplies the time to the inverse algorithm. -/
noncomputable def terminalTagTime {inside : Finset Vertex} (stub : CutStub inside)
    (ω : Config) (tag : Dart) : Option ℕ :=
  ((indexedArrivals (stub.trace ω).dropLast).find? fun a ↦ decide (a.dart.bond = tag.bond)).map Arrival.time

theorem terminalTagTime_eq_of_split {inside : Finset Vertex} (stub : CutStub inside)
    (ω : Config) (tag hit : Dart) (pre post : List Dart)
    (htrace : (stub.trace ω).dropLast = pre ++ hit :: post)
    (hhit : hit.bond = tag.bond) (hpre : ∀ d ∈ pre, d.bond ≠ tag.bond) :
    terminalTagTime stub ω tag = some (pre.length+1) := by
  have hn : (indexedArrivals pre).find? (fun a ↦ decide (a.dart.bond = tag.bond)) = none := by
    apply List.find?_eq_none.mpr
    intro a ha
    simpa only [decide_eq_true_eq] using hpre _ (arrivals_mem_dart ha)
  rw [terminalTagTime, htrace, indexedArrivals_split, List.find?_append, hn]
  simp [hhit]

/-- Inverse candidates indexed by the original tagged bond and one observed
return, with no additional choice of a marked time. -/
noncomputable def markedCircuitCandidatesAtTag {inside : Finset Vertex}
    (stub : CutStub inside) (output : Config) (tag : Dart) : Finset Config :=
  match terminalTagTime stub output tag with
  | none => ∅
  | some mark => markedCircuitCandidates stub output mark

theorem markedCircuitCandidatesAtTag_card_le {inside : Finset Vertex} (stub : CutStub inside)
    (ω : Config) (tag : Dart) : (markedCircuitCandidatesAtTag stub ω tag).card ≤ 2 := by
  unfold markedCircuitCandidatesAtTag
  split
  · simp
  · exact markedCircuitCandidates_card_le _ _ _

theorem mem_markedCircuitCandidatesAtTag {inside : Finset Vertex} (stub : CutStub inside)
    (ω : Config) (p : Pairing) (a : Dart) (pre post body : List Dart) (b tag hit : Dart)
    (beforeTag afterTag : List Dart) (sites : Finset Vertex)
    (hp : p ≠ ω a.head)
    (hout : (stub.trace (switch ω a.head p)).dropLast = pre ++ a :: (body ++ b :: post))
    (hclose : b.head = a.head)
    (hbefore : ∀ d ∈ pre, d.head ≠ a.head)
    (hafter : ∀ d ∈ post, d.head ≠ a.head)
    (hbody : ∀ d ∈ body, d.head ∈ sites ∧ d.head ≠ a.head)
    (hfirst : contactWith sites (indexedArrivals (pre ++ a :: post)) = some ⟨a,pre.length+1⟩)
    (hbodySplit : body = beforeTag ++ hit :: afterTag) (hhit : hit.bond = tag.bond)
    (hpreTag : ∀ d ∈ pre ++ a :: beforeTag, d.bond ≠ tag.bond) :
    ω ∈ markedCircuitCandidatesAtTag stub (switch ω a.head p) tag := by
  let tagPre := pre ++ a :: beforeTag
  let tagPost := afterTag ++ b :: post
  have htagSplit : (stub.trace (switch ω a.head p)).dropLast = tagPre ++ hit :: tagPost := by
    rw [hout, hbodySplit]
    simp only [tagPre, tagPost, List.append_assoc, List.cons_append]
  have ht := terminalTagTime_eq_of_split stub _ tag hit tagPre tagPost htagSplit hhit hpreTag
  rw [markedCircuitCandidatesAtTag, ht]
  have hmark : pre.length+1 < tagPre.length+1 ∧ tagPre.length+1 ≤ pre.length+1+body.length+1 := by
    simp only [tagPre, hbodySplit, List.length_append, List.length_cons]
    omega
  exact mem_markedCircuitCandidates stub ω p a pre post body b sites _
    hp hout hclose hbefore hafter hbody hfirst hmark


/-- The supporting-line circuit switch and the marked-bond inverse, applied
to the same concrete terminal return and followed loop. -/
theorem terminal_cycle_insert_and_recover {inside : Finset Vertex}
    (stub : CutStub inside) (ω : Config) (a b tag hit : Dart) (pre post middle : List Dart)
    (htrace : stub.trace ω = pre ++ a :: successor ω a :: post)
    (hcycle : TraceSegment.follows ω ((successor ω b :: middle) ++ [b]))
    (hcycleNodup : (((successor ω b :: middle) ++ [b]).map Dart.bond).Nodup)
    (hinside : ∀ d ∈ ((successor ω b :: middle) ++ [b]), d.head ∈ inside)
    (hh : a.head = b.head)
    (hdis : Disjoint (TraceSegment.support (stub.trace ω))
      (TraceSegment.support ((successor ω b :: middle) ++ [b])))
    (hfirst : contactWith ((((successor ω b :: middle) ++ [b]).map Dart.head).toFinset)
      (indexedArrivals (stub.trace ω).dropLast) = some ⟨a,pre.length+1⟩)
    (beforeTag afterTag : List Dart)
    (hmark : successor ω b :: middle = beforeTag ++ hit :: afterTag) (htag : hit.bond = tag.bond) :
    let p := crossPairing (ω a.head) a.direction.opposite b.direction.opposite
    let out := switch ω a.head p
    p ≠ ω a.head ∧
      stub.trace out = (pre ++ [a]) ++ ((successor ω b :: middle) ++ [b]) ++ (successor ω a :: post) ∧
      ω ∈ markedCircuitCandidatesAtTag stub out tag := by
  let body := successor ω b :: middle
  let C := body ++ [b]
  let sites := (C.map Dart.head).toFinset
  let later := (successor ω a :: post).dropLast
  let p := crossPairing (ω a.head) a.direction.opposite b.direction.opposite
  let out := switch ω a.head p
  obtain ⟨hp, hout⟩ := terminal_trace_after_cycle_insert stub ω a b pre post middle
    htrace hcycle hcycleNodup hinside hh hdis
  refine ⟨hp, hout, ?_⟩
  have hsplit : (stub.trace out).dropLast = pre ++ a :: (body ++ b :: later) := by
    rw [hout, List.dropLast_append_cons]
    simp only [body, later, List.append_assoc, List.cons_append, List.nil_append]
  have hfirst' : contactWith sites (indexedArrivals (pre ++ a :: later)) = some ⟨a,pre.length+1⟩ := by
    rw [htrace, List.dropLast_append_cons, List.dropLast_cons_cons] at hfirst
    exact hfirst
  have htagMember : hit ∈ C := by
    change hit ∈ body ++ [b]
    apply List.mem_append_left
    rw [show body = beforeTag ++ hit :: afterTag from hmark]
    simp
  have hcarry (d : Dart) (hd : d ∈ stub.trace ω) : d.bond ≠ tag.bond := by
    intro he
    exact Finset.disjoint_left.mp hdis
      (List.mem_toFinset.mpr (List.mem_map.mpr ⟨d, hd, he⟩))
      (List.mem_toFinset.mpr (List.mem_map.mpr ⟨hit, htagMember, htag⟩))
  have ha : a ∈ stub.trace ω := by simp [htrace]
  have ha' : successor ω a ∈ stub.trace ω := by simp [htrace]
  have hb : b ∈ C := by simp [C]
  have hb' : successor ω b ∈ C := by simp [C, body]
  have hnd := stub.trace_bond_nodup ω
  rw [htrace, List.map_append, List.nodup_append, List.map_cons, List.nodup_cons] at hnd
  have hbefore (d : Dart) (hd : d ∈ pre) : d.head ≠ a.head := by
    intro he
    have hd' : d ∈ stub.trace ω := by simp [htrace, hd]
    have h := contact_unique_left_arrival ω _ C a b d ha ha' hb hb' hd' hh he
      (stub.trace_bond_nodup ω) hdis
    exact hnd.2.2 d.bond (List.mem_map_of_mem hd) a.bond (by simp) (congrArg Dart.bond h)
  have hafter (d : Dart) (hd : d ∈ later) : d.head ≠ a.head := by
    intro he
    have hd₀ : d ∈ successor ω a :: post := List.mem_of_mem_dropLast hd
    have hd' : d ∈ stub.trace ω := htrace ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hd₀)
    have h := contact_unique_left_arrival ω _ C a b d ha ha' hb hb' hd' hh he
      (stub.trace_bond_nodup ω) hdis
    exact hnd.2.1.1 (congrArg Dart.bond h ▸ List.mem_map_of_mem hd₀)
  have hbody (d : Dart) (hd : d ∈ body) : d.head ∈ sites ∧ d.head ≠ a.head := by
    have hdc : d ∈ C := List.mem_append_left _ hd
    refine ⟨List.mem_toFinset.mpr (List.mem_map_of_mem hdc), ?_⟩
    intro he
    have h := contact_unique_left_arrival ω C _ b a d hb hb' ha ha' hdc hh.symm
      (he.trans hh) hcycleNodup hdis.symm
    change ((body ++ [b]).map Dart.bond).Nodup at hcycleNodup
    rw [List.map_append, List.nodup_append] at hcycleNodup
    exact hcycleNodup.2.2 d.bond (List.mem_map_of_mem hd) b.bond (by simp) (congrArg Dart.bond h)
  apply mem_markedCircuitCandidatesAtTag stub ω p a pre later body b tag hit beforeTag afterTag sites
    hp hsplit hh.symm hbefore hafter hbody hfirst' hmark htag
  intro d hd
  rcases List.mem_append.mp hd with hpre | hrest
  · exact hcarry d (by simp [htrace, hpre])
  · rcases List.mem_cons.mp hrest with he | hbt
    · exact hcarry d (by simp [htrace, he])
    · intro hdtag
      have hnd : ((body ++ [b]).map Dart.bond).Nodup := hcycleNodup
      rw [List.map_append, List.nodup_append] at hnd
      have hn := hnd.1
      rw [show body = beforeTag ++ hit :: afterTag from hmark, List.map_append, List.nodup_append] at hn
      exact hn.2.2 d.bond (List.mem_map_of_mem hbt) hit.bond (by simp) (hdtag.trans htag.symm)


/-- Terminal starts on the physical path containing a tagged bond.
There are at most two, corresponding to the two travel directions. -/
noncomputable def terminalStartsThroughTag (inside : Finset Vertex) (ω : Config) (tag : Dart) :
    Finset (CutStub inside) := by
  classical
  exact Finset.univ.filter fun s : CutStub inside ↦ ∃ d ∈ s.trace ω, d.bond = tag.bond

theorem terminalStartsThroughTag_card_le (inside : Finset Vertex) (ω : Config) (tag : Dart) :
    (terminalStartsThroughTag inside ω tag).card ≤ 2 := by
  classical
  let S := terminalStartsThroughTag inside ω tag
  by_cases hn : S.Nonempty
  · obtain ⟨base, hb⟩ := hn
    obtain ⟨e, he, ht⟩ := (Finset.mem_filter.mp hb).2
    have hsub : S ⊆ {base, reverseStub base ω} := by
      intro t ht'
      obtain ⟨d, hd, hdt⟩ := (Finset.mem_filter.mp ht').2
      rcases eq_or_reverse_of_shared_bond ω t base d e hd he (hdt.trans ht.symm) with h | h
      · simp [h]
      · simp [h]
    exact (Finset.card_le_card hsub).trans (by
      calc
        _ ≤ ({reverseStub base ω} : Finset (CutStub inside)).card + 1 := Finset.card_insert_le _ _
        _ = 2 := by simp)
  · have he := Finset.not_nonempty_iff_eq_empty.mp hn
    change S.card ≤ 2
    simp [he]

/-- The line and original tagged bond determine a bounded predecessor list,
without recording which supporting return was chosen. -/
noncomputable def circuitCandidatesAtLine (inside : Finset Vertex) (out : Config) (tag : Dart) :
    Finset Config := by
  classical
  exact (terminalStartsThroughTag inside out tag).biUnion (fun s ↦ markedCircuitCandidatesAtTag s out tag)

theorem circuitCandidatesAtLine_card_le (inside : Finset Vertex) (out : Config) (tag : Dart) :
    (circuitCandidatesAtLine inside out tag).card ≤ 4 := by
  classical
  unfold circuitCandidatesAtLine
  refine (Finset.card_biUnion_le).trans ?_
  calc
    _ ≤ ∑ _ ∈ terminalStartsThroughTag inside out tag, 2 :=
      Finset.sum_le_sum (fun s _ ↦ markedCircuitCandidatesAtTag_card_le s out tag)
    _ = (terminalStartsThroughTag inside out tag).card * 2 := by simp
    _ ≤ 4 := by
      have h := terminalStartsThroughTag_card_le inside out tag
      omega

theorem mem_circuitCandidatesAtLine {inside : Finset Vertex} (stub : CutStub inside)
    (old out : Config) (tag : Dart) (htag : ∃ d ∈ stub.trace out, d.bond = tag.bond)
    (hback : old ∈ markedCircuitCandidatesAtTag stub out tag) :
    old ∈ circuitCandidatesAtLine inside out tag := by
  classical
  exact Finset.mem_biUnion.mpr ⟨stub, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htag⟩, hback⟩

end Lorentz.Geometry
