module

public import Lorentz.ErasedWalk

@[expose] public section

namespace Lorentz.Geometry

open Lorentz.Surgery

/-- Every incident vertex of an edge walk other than the initial vertex
is the head of a dart of the walk. -/
theorem EdgeWalk.incident_head {u v w : Vertex} {l : List Dart}
    (hl : EdgeWalk u l v) (hne : w ≠ u)
    (h : ∃ d ∈ l, d.tail = w ∨ d.head = w) : ∃ d ∈ l, d.head = w := by
  induction hl with
  | nil _ => simp at h
  | @cons d l v hw ih =>
    by_cases he : d.head = w
    · exact ⟨d, by simp, he⟩
    · obtain ⟨a, ha, hsite⟩ := h
      have hal : a ∈ l := by
        rcases List.mem_cons.mp ha with rfl | hl
        · exact (hsite.elim (fun h' ↦ hne h'.symm) he).elim
        · exact hl
      obtain ⟨b, hb, hbh⟩ := ih (Ne.symm he) ⟨a, hal, hsite⟩
      exact ⟨b, List.mem_cons_of_mem _ hb, hbh⟩

theorem terminalSites_of_incident {inside : Finset Vertex} (a : CutStub inside) (ω : Config)
    {w : Vertex} (hw : w ∈ inside)
    (h : ∃ d ∈ a.trace ω, d.tail = w ∨ d.head = w) : w ∈ terminalSites a ω := by
  obtain ⟨last, hlast, hout⟩ := terminal_last_head_outside a ω
  have hl := edgeWalk_of_followed (a.trace_follows ω) (terminal_head?_eq a ω)
    (show (a.trace ω).getLast? = some last from hlast)
  obtain ⟨d, hd, he⟩ := hl.incident_head (fun hh ↦ a.tail_outside (hh ▸ hw)) h
  have hpre : d ∈ (a.trace ω).dropLast := by
    have htrace := List.dropLast_append_getLast? last hlast
    rw [← htrace, List.mem_append] at hd
    rcases hd with hd | hd
    · exact hd
    · have hh : d = last := List.mem_singleton.mp hd
      exact (hout ((hh ▸ he).symm ▸ hw)).elim
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨d, hpre, he⟩)

/-- A transverse terminal walk forces an actual first contact in the
chronological erasure of the horizontal terminal walk. Boundary dart
endpoints are kept in the spanning geometry and excluded from the switch. -/
theorem strip_overlap_firstContact {inside : Finset Vertex}
    (left right : CutStub inside) (ω : Config) (leftLast rightLast : Dart)
    (hlast : (left.trace ω).getLast? = some leftLast)
    (hrlast : (right.trace ω).getLast? = some rightLast)
    (hstrip : ∀ d ∈ right.trace ω,
      (left.dart.tail.1 < d.tail.1 ∧ d.tail.1 < leftLast.head.1) ∧
      (left.dart.tail.1 < d.head.1 ∧ d.head.1 < leftLast.head.1))
    (hub : right.dart.tail.2 < left.dart.tail.2)
    (hua : left.dart.tail.2 ≤ rightLast.head.2)
    (hbelow : ∀ d ∈ left.trace ω, right.dart.tail.2 < d.tail.2 ∧ right.dart.tail.2 < d.head.2)
    (habove : ∀ d ∈ left.trace ω, d.tail.2 ≤ rightLast.head.2 ∧ d.head.2 ≤ rightLast.head.2) :
    ∃ base : Arrival,
      contactWith (terminalSites right ω) (indexedArrivals (left.trace ω).dropLast) = some base := by
  let L := (eraseCutTrace left ω).map Arrival.dart ++ [leftLast]
  have hl : EdgeWalk left.dart.tail L leftLast.head :=
    CutStub.erasedCutTrace_edgeWalk left ω leftLast hlast
  have hR := edgeWalk_of_followed (right.trace_follows ω) (terminal_head?_eq right ω) hrlast
  have hsub : L.Sublist (left.trace ω) := CutStub.erasedCutTrace_append_sublist left ω leftLast hlast
  obtain ⟨a, ha, b, hb, hc⟩ := strip_overlap_walks_meet hl hR
    (fun d hd ↦ ⟨⟨(hstrip d hd).1.1.le, (hstrip d hd).1.2⟩,
      ⟨(hstrip d hd).2.1.le, (hstrip d hd).2.2⟩⟩) hub hua
    (fun d hd ↦ hbelow d (hsub.subset hd)) (fun d hd ↦ habove d (hsub.subset hd))
  have hmeet : ∃ w : Vertex, (a.tail = w ∨ a.head = w) ∧ (b.tail = w ∨ b.head = w) := by
    rcases hc with h | h | h | h
    · exact ⟨a.tail, Or.inl rfl, Or.inl h.symm⟩
    · exact ⟨a.tail, Or.inl rfl, Or.inr h.symm⟩
    · exact ⟨a.head, Or.inr rfl, Or.inl h.symm⟩
    · exact ⟨a.head, Or.inr rfl, Or.inr h.symm⟩
  obtain ⟨w, hla, hra⟩ := hmeet
  have hright : w.1 < leftLast.head.1 := by
    rcases hra with ht | hh
    · exact ht ▸ (hstrip b hb).1.2
    · exact hh ▸ (hstrip b hb).2.2
  have hleft : left.dart.tail.1 < w.1 := by
    rcases hra with ht | hh
    · exact ht ▸ (hstrip b hb).1.1
    · exact hh ▸ (hstrip b hb).2.1
  have hnotLast : w ≠ leftLast.head := by
    intro hh
    rw [hh] at hright
    exact (lt_irrefl _) hright
  have hnotStart : w ≠ left.dart.tail := by
    intro hh
    rw [hh] at hleft
    exact (lt_irrefl _) hleft
  obtain ⟨d, hd, hdh⟩ := hl.incident_head hnotStart ⟨a, ha, hla⟩
  change d ∈ (eraseCutTrace left ω).map Arrival.dart ++ [leftLast] at hd
  have hd' : d ∈ (eraseCutTrace left ω).map Arrival.dart := by
    rcases List.mem_append.mp hd with hm | hm
    · exact hm
    · exact (hnotLast ((List.mem_singleton.mp hm ▸ hdh).symm)).elim
  obtain ⟨base, hbase, he⟩ := List.mem_map.mp hd'
  have hsite : base.site = w := congrArg Dart.head he |>.trans hdh
  have hinside : w ∈ inside := by
    have hu := (eraseCutTrace_sublist left ω).subset hbase
    have hm : base.dart ∈ (left.trace ω).dropLast := by
      rw [← map_indexedArrivals_dart (left.trace ω).dropLast]
      exact List.mem_map_of_mem hu
    exact hsite ▸ terminal_dropLast_head_inside left ω hm
  have hhit : base.site ∈ terminalSites right ω :=
    hsite ▸ terminalSites_of_incident right ω hinside ⟨b, hb, hra⟩
  unfold contactWith
  cases hh : firstContact (fun x ↦ decide (x ∈ terminalSites right ω))
      (erase Arrival.site (indexedArrivals (left.trace ω).dropLast)) with
  | none =>
    have hn := List.find?_eq_none.mp hh base hbase
    simp [hhit] at hn
  | some hit => exact ⟨hit, rfl⟩

/-- A specified interior arrival determines the pre-switch prefix and
the old continuation as actual sublists of a terminal trace. -/
theorem terminal_trace_split_at {inside : Finset Vertex} (stub : CutStub inside) (ω : Config)
    (a : Dart) (ha : a ∈ (stub.trace ω).dropLast) :
    ∃ pre post, stub.trace ω = pre ++ a :: (successor ω a) :: post := by
  let L := stub.trace ω
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem ha
  have hi' : i+1 < L.length := by
    change i < L.dropLast.length at hi
    rw [List.length_dropLast] at hi
    omega
  rw [List.getElem_dropLast] at he
  have hf := (List.isChain_iff_getElem.mp (stub.trace_follows ω)) i hi'
  refine ⟨L.take i, L.drop (i+2), ?_⟩
  change L = L.take i ++ a :: (successor ω a) :: L.drop (i+2)
  change L[i] = a at he
  change successor ω L[i] = L[i+1] at hf
  conv_lhs => rw [← List.take_append_drop i L]
  rw [List.drop_eq_getElem_cons (show i < L.length by omega),
    List.drop_eq_getElem_cons hi', ← hf, he]


def arrivalsFrom (start : ℕ) (l : List Dart) : List Arrival :=
  (l.zipIdx start).map fun (d,i) ↦ ⟨d,i+1⟩

theorem indexedArrivals_split (pre post : List Dart) (a : Dart) :
    indexedArrivals (pre ++ a :: post) =
      indexedArrivals pre ++ ⟨a, pre.length+1⟩ :: arrivalsFrom (pre.length+1) post := by
  simp only [indexedArrivals, arrivalsFrom, List.zipIdx_append, Nat.zero_add, List.zipIdx_cons,
    List.map_append, List.map_cons]

theorem arrivalsFrom_map_dart (start : ℕ) (l : List Dart) :
    (arrivalsFrom start l).map Arrival.dart = l := by
  simp [arrivalsFrom, List.map_map, Function.comp_def]

theorem arrivals_mem_dart {l : List Dart} {a : Arrival} (ha : a ∈ indexedArrivals l) :
    a.dart ∈ l := by
  rw [← map_indexedArrivals_dart l]
  exact List.mem_map_of_mem ha

theorem arrivalsFrom_mem_dart {start : ℕ} {l : List Dart} {a : Arrival}
    (ha : a ∈ arrivalsFrom start l) : a.dart ∈ l := by
  rw [← arrivalsFrom_map_dart start l]
  exact List.mem_map_of_mem ha

theorem crossPairing_comm_of_disjoint (p : Pairing) (a b : Direction)
    (hne : a ≠ b) (hsep : p.mate a ≠ b) :
    crossPairing p a b = crossPairing p b a := by
  cases p <;> cases a <;> cases b <;>
    simp_all [crossPairing, pairingFor, Pairing.mate, Direction.opposite]

private theorem dropLast_of_contact_split (pre post : List Dart) (a b : Dart) :
    (pre ++ a :: b :: post).dropLast = pre ++ a :: (b :: post).dropLast := by
  rw [List.dropLast_append_cons, List.dropLast_cons_cons]

private theorem terminalSites_split {inside : Finset Vertex} (a : CutStub inside)
    (ω : Config) (pre post : List Dart) (base next : Dart)
    (h : a.trace ω = pre ++ base :: next :: post) (x : Vertex) :
    x ∈ terminalSites a ω ↔ ∃ d ∈ pre ++ base :: (next :: post).dropLast, d.head = x := by
  simp only [terminalSites, h, dropLast_of_contact_split, List.mem_toFinset, List.mem_map]

/-- The first surviving contact of two bond-disjoint terminal paths gives
a concrete switch, the two actual output terminal lists, and an inverse
record with at most two candidate input configurations. -/
theorem firstContact_terminal_switch_with_inverse {inside : Finset Vertex}
    (left right : CutStub inside) (ω : Config) (base : Arrival)
    (hfirst : contactWith (terminalSites right ω) (indexedArrivals (left.trace ω).dropLast) = some base)
    (hdis : Disjoint (TraceSegment.support (left.trace ω)) (TraceSegment.support (right.trace ω))) :
    ∃ b : Dart, ∃ pre post before rest : List Dart,
      base.site = b.head ∧
      left.trace ω = pre ++ base.dart :: (successor ω base.dart) :: rest ∧
      right.trace ω = before ++ b :: (successor ω b) :: post ∧
      let p := crossPairing (ω base.site) base.dart.direction.opposite b.direction.opposite
      let output := switch ω base.site p
      p ≠ ω base.site ∧
      left.trace output = pre ++ base.dart :: (successor ω b) :: post ∧
      right.trace output = before ++ b :: (successor ω base.dart) :: rest ∧
      ω ∈ oneSwitchCandidates left output (terminalSites right output) := by
  let a := base.dart
  have hkeep : base ∈ eraseCutTrace left ω := List.mem_of_find?_eq_some hfirst
  have hread := (eraseCutTrace_sublist left ω).subset hkeep
  have ham : a ∈ (left.trace ω).dropLast := arrivals_mem_dart hread
  have hbs : base.site ∈ terminalSites right ω := by simpa using List.find?_some hfirst
  obtain ⟨b, hbm, hh⟩ := List.mem_map.mp (List.mem_toFinset.mp hbs)
  have hab : a.head = b.head := hh.symm
  obtain ⟨pre, rest, hl⟩ := terminal_trace_split_at left ω a ham
  obtain ⟨before, post, hr⟩ := terminal_trace_split_at right ω b hbm
  let p := crossPairing (ω base.site) a.direction.opposite b.direction.opposite
  let output := switch ω base.site p
  have ha : a ∈ left.trace ω := by simp [hl]
  have ha' : successor ω a ∈ left.trace ω := by simp [hl]
  have hb : b ∈ right.trace ω := by simp [hr]
  have hb' : successor ω b ∈ right.trace ω := by simp [hr]
  obtain ⟨hne,hsep⟩ := contact_port_hypotheses_of_disjoint ω _ _ a b ha ha' hb hab hdis
  have hod : p ≠ ω base.site :=
    (cross_successors ω a b hab hne hsep).2.2
  have hleft : left.trace output = pre ++ a :: (successor ω b) :: post :=
    terminal_trace_after_cross_switch left right ω a b pre post rest before hl hr hab hdis
  have hright : right.trace output = before ++ b :: (successor ω a) :: rest := by
    have he := terminal_trace_after_cross_switch right left ω b a before rest post pre hr hl hab.symm hdis.symm
    dsimp only at he
    rwa [← hab, crossPairing_comm_of_disjoint _ _ _ hne hsep |> Eq.symm] at he
  have hlinj (d : Dart) (hd : d ∈ left.trace ω) (he : d.head = a.head) : d = a :=
    contact_unique_left_arrival ω _ _ a b d ha ha' hb hb' hd hab he (left.trace_bond_nodup ω) hdis
  have hrinj (d : Dart) (hd : d ∈ right.trace ω) (he : d.head = a.head) : d = b :=
    contact_unique_left_arrival ω _ _ b a d hb hb' ha ha' hd hab.symm (he.trans hab)
      (right.trace_bond_nodup ω) hdis.symm
  have hlnd := left.trace_bond_nodup ω
  have hrnd := right.trace_bond_nodup ω
  rw [hl, List.map_append, List.nodup_append, List.map_cons, List.nodup_cons] at hlnd
  rw [hr, List.map_append, List.nodup_append, List.map_cons, List.nodup_cons] at hrnd
  have hbefore (d : Dart) (hd : d ∈ pre) : d.head ≠ a.head := by
    intro he
    have h := hlinj d (hl ▸ List.mem_append_left _ hd) he
    exact hlnd.2.2 d.bond (List.mem_map_of_mem hd) a.bond (by simp) (congrArg Dart.bond h)
  have hafter (d : Dart) (hd : d ∈ (successor ω a) :: rest) : d.head ≠ a.head := by
    intro he
    have h := hlinj d (hl ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hd)) he
    exact hlnd.2.1.1 (congrArg Dart.bond h ▸ List.mem_map_of_mem hd)
  have hpost (d : Dart) (hd : d ∈ (successor ω b) :: post) : d.head ≠ a.head := by
    intro he
    have h := hrinj d (hr ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hd)) he
    exact hrnd.2.1.1 (congrArg Dart.bond h ▸ List.mem_map_of_mem hd)
  let oldSuffix := (successor ω a :: rest).dropLast
  let newSuffix := (successor ω b :: post).dropLast
  let oldAfter := arrivalsFrom (pre.length+1) oldSuffix
  let newAfter := arrivalsFrom (pre.length+1) newSuffix
  have oldSplit : indexedArrivals (left.trace ω).dropLast =
      indexedArrivals pre ++ ⟨a, pre.length+1⟩ :: oldAfter := by
    rw [hl, dropLast_of_contact_split, indexedArrivals_split]
  have newSplit : indexedArrivals (left.trace output).dropLast =
      indexedArrivals pre ++ ⟨a, pre.length+1⟩ :: newAfter := by
    rw [hleft, dropLast_of_contact_split, indexedArrivals_split]
  have hA : base = ⟨a, pre.length+1⟩ := by
    rw [oldSplit, List.mem_append, List.mem_cons] at hread
    rcases hread with hread | he | hread
    · exact (hbefore _ (arrivals_mem_dart hread) rfl).elim
    · exact he
    · exact (hafter _ (List.mem_of_mem_dropLast (arrivalsFrom_mem_dart hread)) rfl).elim
  have hbefore' : base.site ∉ (indexedArrivals pre).map Arrival.site := by
    rintro h
    obtain ⟨d, hd, he⟩ := List.mem_map.mp h
    exact hbefore _ (arrivals_mem_dart hd) he
  have hafter' : base.site ∉ oldAfter.map Arrival.site := by
    rintro h
    obtain ⟨d, hd, he⟩ := List.mem_map.mp h
    exact hafter _ (List.mem_of_mem_dropLast (arrivalsFrom_mem_dart hd)) he
  have hfirst' : contactWith (terminalSites right ω) (indexedArrivals pre ++ base :: oldAfter) =
      some base := by
    have he : indexedArrivals (left.trace ω).dropLast =
        indexedArrivals pre ++ base :: oldAfter := oldSplit.trans (congrArg
          (fun t ↦ indexedArrivals pre ++ t :: oldAfter) hA.symm)
    rwa [← he]
  have hnew : base.site ∈ terminalSites right output :=
    (terminalSites_split right output before rest b (successor ω a) hright _).mpr
      ⟨b, by simp, hh⟩
  have hnewSites (x : Vertex) (hx : x ∈ terminalSites right output) :
      x ∈ terminalSites right ω ∨ ∃ d ∈ oldAfter, d.site = x := by
    obtain ⟨d, hd, he⟩ := (terminalSites_split right output before rest b
      (successor ω a) hright x).mp hx
    rcases List.mem_append.mp hd with hd | hd
    · exact Or.inl ((terminalSites_split right ω before post b (successor ω b) hr x).mpr
        ⟨d, List.mem_append_left _ hd, he⟩)
    · rcases List.mem_cons.mp hd with he' | hd
      · exact Or.inl ((terminalSites_split right ω before post b (successor ω b) hr x).mpr
          ⟨d, by simp [he'], he⟩)
      · have h : d ∈ oldAfter.map Arrival.dart := by rwa [arrivalsFrom_map_dart]
        obtain ⟨ar, har, rfl⟩ := List.mem_map.mp h
        exact Or.inr ⟨ar, har, he⟩
  have hreplace (d : Arrival) (hd : d ∈ newAfter) :
      d.site ≠ base.site ∧ (d.site ∈ terminalSites right ω ∨ ∃ ar ∈ oldAfter, ar.site = d.site) :=
    ⟨hpost _ (List.mem_of_mem_dropLast (arrivalsFrom_mem_dart hd)),
      Or.inl ((terminalSites_split right ω before post b (successor ω b) hr _).mpr
        ⟨d.dart, List.mem_append_right _ (List.mem_cons_of_mem _ (arrivalsFrom_mem_dart hd)), rfl⟩)⟩
  have hc := ContactPrefix.of_firstContact_changed_target _ _ _ base hbefore' hafter' hfirst'
    hnew hnewSites hreplace
  have hnewTrace : indexedArrivals (left.trace output).dropLast = indexedArrivals pre ++ base :: newAfter :=
    newSplit.trans (congrArg (fun t ↦ indexedArrivals pre ++ t :: newAfter) hA.symm)
  refine ⟨b, pre, post, before, rest, hab, hl, hr, hod, hleft, hright, ?_⟩
  exact mem_oneSwitchCandidates left ω (terminalSites right output) base p hod (hnewTrace.symm ▸ hc)


/-- A witnessed switch joins the two strip prefixes to opposite suffixes.
The new paths have the same inward starts and exchange their last darts. -/
theorem strip_overlap_terminal_switch {inside : Finset Vertex}
    (left right : CutStub inside) (ω : Config) (leftLast rightLast : Dart)
    (hlast : (left.trace ω).getLast? = some leftLast)
    (hrlast : (right.trace ω).getLast? = some rightLast)
    (hstrip : ∀ d ∈ right.trace ω,
      (left.dart.tail.1 < d.tail.1 ∧ d.tail.1 < leftLast.head.1) ∧
      (left.dart.tail.1 < d.head.1 ∧ d.head.1 < leftLast.head.1))
    (hub : right.dart.tail.2 < left.dart.tail.2)
    (hua : left.dart.tail.2 ≤ rightLast.head.2)
    (hbelow : ∀ d ∈ left.trace ω, right.dart.tail.2 < d.tail.2 ∧ right.dart.tail.2 < d.head.2)
    (habove : ∀ d ∈ left.trace ω, d.tail.2 ≤ rightLast.head.2 ∧ d.head.2 ≤ rightLast.head.2)
    (hdis : Disjoint (TraceSegment.support (left.trace ω)) (TraceSegment.support (right.trace ω))) :
    ∃ x ∈ inside, ∃ p : Pairing, p ≠ ω x ∧
      let output := switch ω x p
      (left.trace output).getLast? = some rightLast ∧
      (right.trace output).getLast? = some leftLast ∧
      ω ∈ oneSwitchCandidates left output (terminalSites right output) := by
  obtain ⟨base, hbase⟩ := strip_overlap_firstContact left right ω leftLast rightLast
    hlast hrlast hstrip hub hua hbelow habove
  obtain ⟨b, pre, post, before, rest, _, hl, hr, hp, hl', hr', hinv⟩ :=
    firstContact_terminal_switch_with_inverse left right ω base hbase hdis
  have hkeep : base ∈ eraseCutTrace left ω := List.mem_of_find?_eq_some hbase
  have hmem := arrivals_mem_dart ((eraseCutTrace_sublist left ω).subset hkeep)
  refine ⟨base.site, terminal_dropLast_head_inside left ω hmem, _, hp, ?_, ?_, hinv⟩
  · rw [hl']
    rw [hr] at hrlast
    simpa only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_cons_cons] using hrlast
  · rw [hr']
    rw [hl] at hlast
    simpa only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_cons_cons] using hlast

end Lorentz.Geometry
