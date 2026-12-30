module

public import Lorentz.ExposureForwardArrival
public import Lorentz.TerminalPacking

@[expose] public section

namespace Lorentz.Exposure

open Function Surgery

private theorem successor_reverse_successor (ω : Config) (e : Dart) :
    successor ω (successor ω e).reverse = e.reverse := by
  rw [reverse_successor, Equiv.apply_symm_apply]

private theorem crossPairing_mates_reverse (old : Pairing) (u v : Direction)
    (hne : u ≠ v) (hsep : old.mate u ≠ v) :
    crossPairing old (old.mate u) (old.mate v) = crossPairing old u v := by
  cases old <;> cases u <;> cases v <;>
    simp_all [crossPairing, pairingFor, Pairing.mate, Direction.opposite]

theorem crossPairing_comm (old : Pairing) (u v : Direction)
    (hne : u ≠ v) (hsep : old.mate u ≠ v) : crossPairing old v u = crossPairing old u v := by
  cases old <;> cases u <;> cases v <;>
    simp_all [crossPairing, pairingFor, Pairing.mate, Direction.opposite]

theorem terminal_getLast_eq {inside : Finset Vertex} (a : CutStub inside) (ω : Config) :
    (a.trace ω).getLast? = some ((successor ω)^[a.exitIndex ω] a.dart) := by
  rw [List.getLast?_eq_getElem?, CutStub.trace_length, Nat.add_sub_cancel,
    List.getElem?_eq_getElem (by simp), a.trace_getElem]

/-- Equality of nonempty terminal suffixes fixes the exact outgoing
window stub through which either passage leaves. -/
theorem entrance_end_eq_of_trace_suffix {inside : Finset Vertex} (a b : CutStub inside)
    (ω ω' : Config) (ap bp suffix : List Dart) (hSuffix : suffix ≠ [])
    (ha : a.trace ω = ap ++ suffix) (hb : b.trace ω' = bp ++ suffix) :
    reverseStub a ω = reverseStub b ω' := by
  have h : (a.trace ω).getLast? = (b.trace ω').getLast? := by
    rw [ha, hb, List.getLast?_append_of_ne_nil _ hSuffix, List.getLast?_append_of_ne_nil _ hSuffix]
  rw [terminal_getLast_eq, terminal_getLast_eq, Option.some.injEq] at h
  exact LocalCounts.stub_eq_of_dart_eq (congrArg Dart.reverse h)

private theorem trace_support_disjoint_of_two {A B C T : List Dart}
    (hA : Disjoint (TraceSegment.support A) (TraceSegment.support C))
    (hB : Disjoint (TraceSegment.support B) (TraceSegment.support C))
    (hT : ∀ d ∈ T, d ∈ A ∨ d ∈ B) :
    Disjoint (TraceSegment.support T) (TraceSegment.support C) := by
  rw [Finset.disjoint_left]
  intro x hx hc
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
  rcases hT d hd with h | h
  · exact Finset.disjoint_left.mp hA (List.mem_toFinset.mpr (List.mem_map_of_mem h)) hc
  · exact Finset.disjoint_left.mp hB (List.mem_toFinset.mpr (List.mem_map_of_mem h)) hc

theorem reverse_support {inside : Finset Vertex} (a : CutStub inside) (ω : Config) :
    TraceSegment.support ((reverseStub a ω).trace ω) = TraceSegment.support (a.trace ω) := by
  unfold TraceSegment.support
  rw [reverseStub_trace, List.map_map]
  simp only [Function.comp_def, Dart.bond_reverse, List.map_reverse, List.toFinset_reverse]

/-- An indexed interior arrival gives the two pieces needed by the
switch. This applies even when the contact occurs immediately after the
inward crossing or immediately before the outward crossing. -/
theorem terminal_trace_split_at_arrival {inside : Finset Vertex} (a : CutStub inside) (ω : Config)
    (j : ℕ) (hj : j < a.exitIndex ω) :
    let d := (successor ω)^[j] a.dart
    ∃ pre post : List Dart, pre.length = j ∧
      a.trace ω = pre ++ d :: successor ω d :: post := by
  let l := a.trace ω
  have hj' : j + 1 < l.length := by simpa [l] using hj
  have hj₀ : j < l.length := by omega
  refine ⟨l.take j, l.drop (j + 2), by simp [Nat.min_eq_left hj₀.le], ?_⟩
  change l = l.take j ++ (successor ω)^[j] a.dart :: successor ω ((successor ω)^[j] a.dart) :: _
  conv_lhs => rw [← List.take_append_drop j l]
  rw [List.drop_eq_getElem_cons hj₀, List.drop_eq_getElem_cons hj', a.trace_getElem,
    a.trace_getElem, iterate_succ_apply']

theorem terminalSites_eq_readSites {inside : Finset Vertex} (a : CutStub inside) (ω : Config) :
    terminalSites a ω = a.readSites ω := by
  ext x
  simp only [terminalSites, List.mem_toFinset, List.mem_map, CutStub.readSites, Finset.mem_image,
    Finset.mem_range]
  constructor
  · rintro ⟨e, he, rfl⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    exact ⟨j, by simpa using hj, by rw [List.getElem_dropLast, a.trace_getElem]⟩
  · rintro ⟨j, hj, rfl⟩
    have hj' : j < (a.trace ω).dropLast.length := by simpa using hj
    exact ⟨_, List.getElem_mem hj', by rw [List.getElem_dropLast, a.trace_getElem]⟩

/-- At a contact of two bond-disjoint terminal paths, the marked arrival
is the only arrival at that vertex on its oriented terminal trace. -/
theorem entrance_uniqueContactIndex {inside : Finset Vertex} (a b : CutStub inside) (ω : Config)
    {j k : ℕ} (hj : j < a.exitIndex ω) (hk : k < b.exitIndex ω)
    (hsite : ((successor ω)^[j] a.dart).head = ((successor ω)^[k] b.dart).head)
    (hdis : Disjoint (TraceSegment.support (a.trace ω)) (TraceSegment.support (b.trace ω))) :
    ∀ n < a.exitIndex ω, ((successor ω)^[n] a.dart).head = ((successor ω)^[j] a.dart).head → n = j := by
  let u := (successor ω)^[j] a.dart
  let v := (successor ω)^[k] b.dart
  obtain ⟨pre, post, _, ha⟩ := terminal_trace_split_at_arrival a ω j hj
  obtain ⟨pre', post', _, hb⟩ := terminal_trace_split_at_arrival b ω k hk
  change a.trace ω = pre ++ u :: successor ω u :: post at ha
  change b.trace ω = pre' ++ v :: successor ω v :: post' at hb
  intro n hn he
  have hn' : n < (a.trace ω).length := by simp; omega
  have hj' : j < (a.trace ω).length := by simp; omega
  have hmember : ((successor ω)^[n] a.dart) ∈ a.trace ω := by
    rw [← a.trace_getElem ω n hn']
    exact List.getElem_mem _
  have hd := contact_unique_left_arrival ω (a.trace ω) (b.trace ω) u v
    ((successor ω)^[n] a.dart) (by simp [ha]) (by simp [ha]) (by simp [hb]) (by simp [hb])
    hmember hsite he (a.trace_bond_nodup ω) hdis
  apply ((a.trace_bond_nodup ω).getElem_inj_iff (i := n) (j := j)
    (hi := by simpa using hn') (hj := by simpa using hj')).mp
  simp only [List.getElem_map, CutStub.trace_getElem]
  exact congrArg Dart.bond hd

/-- A selected first contact supplies concrete indexed arrivals on both
physical terminal paths and the exact two splits for the pairing change. -/
theorem entrance_firstContact_splits {inside : Finset Vertex} (route arm : CutStub inside)
    (ω : Config) (hit : Arrival)
    (hfirst : contactWith (terminalSites arm ω) (nominationArrivals route ω) = some hit) :
    ∃ (j k : ℕ) (armHit : Dart) (routePre routePost armPre armPost : List Dart),
      hit.time = j + 1 ∧ j < route.exitIndex ω ∧ k < arm.exitIndex ω ∧
      hit.dart = (successor ω)^[j] route.dart ∧ armHit = (successor ω)^[k] arm.dart ∧
      hit.site = armHit.head ∧ routePre.length = j ∧ armPre.length = k ∧
      route.trace ω = routePre ++ hit.dart :: successor ω hit.dart :: routePost ∧
      arm.trace ω = armPre ++ armHit :: successor ω armHit :: armPost := by
  classical
  have hfind : (eraseCutTrace route ω).find? (fun a ↦ decide (a.site ∈ terminalSites arm ω)) =
      some hit := hfirst
  have hhit : hit ∈ nominationArrivals route ω :=
    (eraseCutTrace_sublist route ω).subset (List.mem_of_find?_eq_some hfind)
  have hsite : hit.site ∈ terminalSites arm ω :=
    of_decide_eq_true (List.find?_some (p := fun a : Arrival ↦ decide (a.site ∈ terminalSites arm ω)) hfind)
  obtain ⟨j, hj, he⟩ := List.getElem_of_mem hhit
  rw [nominationArrivals_getElem] at he
  have hje : j < route.exitIndex ω := by simpa using hj
  obtain ⟨d, hd, hs⟩ := List.mem_map.mp (List.mem_toFinset.mp hsite)
  obtain ⟨k, hk, hdk⟩ := List.getElem_of_mem hd
  rw [List.getElem_dropLast, arm.trace_getElem] at hdk
  have hke : k < arm.exitIndex ω := by simpa using hk
  obtain ⟨rp, rq, hrp, hroute⟩ := terminal_trace_split_at_arrival route ω j hje
  obtain ⟨ap, aq, hap, harm⟩ := terminal_trace_split_at_arrival arm ω k hke
  exact ⟨j, k, d, rp, rq, ap, aq, (congrArg Arrival.time he).symm, hje, hke,
    (congrArg Arrival.dart he).symm, hdk.symm, hs.symm, hrp, hap,
    by rw [show hit.dart = (successor ω)^[j] route.dart from (congrArg Arrival.dart he).symm]
       exact hroute,
    by simpa only [hdk] using harm⟩

/-- The outer trace replays to its local passage if its preceding bonds
avoid the four incident bonds of the contact. These bonds exhaust the
ports because the two original passages have disjoint supports. -/
theorem entrance_replay_before_contact {inside : Finset Vertex} (a b : CutStub inside)
    (ω : Config) (u v start : Dart) (hu : u ∈ a.trace ω) (hu' : successor ω u ∈ a.trace ω)
    (hv : v ∈ b.trace ω) (hsite : u.head = v.head)
    (hdis : Disjoint (TraceSegment.support (a.trace ω)) (TraceSegment.support (b.trace ω)))
    (n : ℕ) (p : Pairing)
    (hbefore : ∀ j < n, let d := (successor ω)^[j] start
      d.bond ≠ u.bond ∧ d.bond ≠ v.bond ∧
        d.bond ≠ (successor ω u).bond ∧ d.bond ≠ (successor ω v).bond) :
    ∀ j ≤ n, (successor (Surgery.switch ω u.head p))^[j] start = (successor ω)^[j] start := by
  obtain ⟨hne, hsep⟩ := contact_port_hypotheses_of_disjoint ω (a.trace ω) (b.trace ω)
    u v hu hu' hv hsite hdis
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    rw [iterate_succ_apply', iterate_succ_apply', ih (by omega)]
    apply successor_switch_eq_of_ne
    intro h
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hbefore j (by omega)
    rcases contact_consumes_bonds ω u v _ hsite h hne hsep with he | he | he | he
    · exact h₁ he
    · exact h₂ he
    · exact h₃ he
    · exact h₄ he

/-- At a specified contact of distinct physical passages, the same
pairing change produces both the joined passage and the oriented leftover
from the other end of the incoming passage. -/
theorem entrance_oneSwitch_traces {inside : Finset Vertex} (a b : CutStub inside) (ω : Config)
    (u v : Dart) (aPre aPost bPre bPost : List Dart)
    (ha : a.trace ω = aPre ++ u :: successor ω u :: aPost)
    (hb : b.trace ω = bPre ++ v :: successor ω v :: bPost)
    (hsite : u.head = v.head)
    (hdis : Disjoint (TraceSegment.support (a.trace ω)) (TraceSegment.support (b.trace ω))) :
    let p := crossPairing (ω u.head) u.direction.opposite v.direction.opposite
    let output := Surgery.switch ω u.head p
    p ≠ ω u.head ∧
      a.trace output = aPre ++ u :: successor ω v :: bPost ∧
      (reverseStub a ω).trace output = aPost.reverse.map Dart.reverse ++
        (successor ω u).reverse :: v.reverse :: bPre.reverse.map Dart.reverse := by
  obtain ⟨hne, hsep⟩ := contact_port_hypotheses_of_disjoint ω (a.trace ω) (b.trace ω) u v
    (by simp [ha]) (by simp [ha]) (by simp [hb]) hsite hdis
  let u' := (successor ω u).reverse
  let v' := (successor ω v).reverse
  have hu : successor ω u' = u.reverse := successor_reverse_successor ω u
  have hv : successor ω v' = v.reverse := successor_reverse_successor ω v
  have hx : u'.head = u.head := by simp [u']
  have hy : v'.head = v.head := by simp [v']
  have hu' : u'.direction.opposite = (ω u.head).mate u.direction.opposite := by
    change ((successor ω u).direction.opposite).opposite = _
    rw [Direction.opposite_opposite]
    rfl
  have hv' : v'.direction.opposite = (ω u.head).mate v.direction.opposite := by
    change ((successor ω v).direction.opposite).opposite = _
    rw [Direction.opposite_opposite, hsite]
    rfl
  have ha' : (reverseStub a ω).trace ω =
      aPost.reverse.map Dart.reverse ++ u' :: successor ω u' :: aPre.reverse.map Dart.reverse := by
    rw [reverseStub_trace, ha, hu]
    simp [u', List.append_assoc]
  have hb' : (reverseStub b ω).trace ω =
      bPost.reverse.map Dart.reverse ++ v' :: successor ω v' :: bPre.reverse.map Dart.reverse := by
    rw [reverseStub_trace, hb, hv]
    simp [v', List.append_assoc]
  have hdis' : Disjoint (TraceSegment.support ((reverseStub a ω).trace ω))
      (TraceSegment.support ((reverseStub b ω).trace ω)) := by
    rwa [reverse_support, reverse_support]
  refine ⟨(crossPairing_mates _ _ _ hne hsep).2.2,
    terminal_trace_after_cross_switch a b ω u v aPre bPost aPost bPre ha hb hsite hdis, ?_⟩
  have he := terminal_trace_after_cross_switch (reverseStub a ω) (reverseStub b ω) ω u' v'
    (aPost.reverse.map Dart.reverse) (bPre.reverse.map Dart.reverse)
    (aPre.reverse.map Dart.reverse) (bPost.reverse.map Dart.reverse) ha' hb'
    (hx.trans (hsite.trans hy.symm)) hdis'
  simpa only [hx, hu', hv', crossPairing_mates_reverse _ _ _ hne hsep, hv, u'] using he

/-- Two bond-disjoint terminal passages at a common arrival exhaust the
four bonds at their contact. A third passage with disjoint support is
untouched by any change there. -/
theorem entrance_trace_eq_switch_of_third_passage {inside : Finset Vertex}
    (a b c : CutStub inside) (ω : Config) (u v : Dart)
    (hu : u ∈ a.trace ω) (hu' : successor ω u ∈ a.trace ω)
    (hv : v ∈ b.trace ω) (hv' : successor ω v ∈ b.trace ω) (hsite : u.head = v.head)
    (hab : Disjoint (TraceSegment.support (a.trace ω)) (TraceSegment.support (b.trace ω)))
    (hca : Disjoint (TraceSegment.support (c.trace ω)) (TraceSegment.support (a.trace ω)))
    (hcb : Disjoint (TraceSegment.support (c.trace ω)) (TraceSegment.support (b.trace ω)))
    (p : Pairing) : c.trace (Surgery.switch ω u.head p) = c.trace ω := by
  obtain ⟨hne, hsep⟩ := contact_port_hypotheses_of_disjoint ω (a.trace ω) (b.trace ω)
    u v hu hu' hv hsite hab
  apply Eq.symm
  apply c.trace_eq_of_agree_on_reads
  intro x hx
  have hout : x ≠ u.head := by
    intro h
    subst x
    obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hx
    have hi' : i < (c.trace ω).length := by
      rw [c.trace_length]
      exact (Finset.mem_range.mp hi).trans (Nat.lt_succ_self _)
    let d := (successor ω)^[i] c.dart
    have hd : d ∈ c.trace ω := by
      change (successor ω)^[i] c.dart ∈ c.trace ω
      rw [← c.trace_getElem ω i hi']
      exact List.getElem_mem _
    have hmem {l : List Dart} {e : Dart} (he : e ∈ l) : e.bond ∈ TraceSegment.support l :=
      List.mem_toFinset.mpr (List.mem_map_of_mem he)
    rcases contact_consumes_bonds ω u v d hsite he hne hsep with h | h | h | h
    · exact Finset.disjoint_left.mp hca (h ▸ hmem hd) (hmem hu)
    · exact Finset.disjoint_left.mp hcb (h ▸ hmem hd) (hmem hv)
    · exact Finset.disjoint_left.mp hca (h ▸ hmem hd) (hmem hu')
    · exact Finset.disjoint_left.mp hcb (h ▸ hmem hd) (hmem hv')
  simp [Surgery.switch, hout]

/-- The two contacts in traversal order give the exact joined passage.
The route may be oriented from either window to put the incoming path's
contact first. The second switch uses the original local state at its
own vertex, and the second leftover is returned in its outgoing-window
orientation. -/
theorem entrance_twoSwitch_joined_trace {inside : Finset Vertex}
    (a q b : CutStub inside) (ω : Config) (u w₁ w₂ v : Dart)
    (aPre aPost qPre qAfter middle qPost bPre bPost : List Dart)
    (ha : a.trace ω = aPre ++ u :: successor ω u :: aPost)
    (hq : q.trace ω = qPre ++ w₁ :: successor ω w₁ :: qAfter)
    (hb : b.trace ω = bPre ++ v :: successor ω v :: bPost)
    (horder : successor ω w₁ :: qAfter = middle ++ w₂ :: successor ω w₂ :: qPost)
    (h₁ : u.head = w₁.head) (h₂ : w₂.head = v.head)
    (haq : Disjoint (TraceSegment.support (a.trace ω)) (TraceSegment.support (q.trace ω)))
    (hab : Disjoint (TraceSegment.support (a.trace ω)) (TraceSegment.support (b.trace ω)))
    (hqb : Disjoint (TraceSegment.support (q.trace ω)) (TraceSegment.support (b.trace ω))) :
    let p₁ := crossPairing (ω u.head) u.direction.opposite w₁.direction.opposite
    let p₂ := crossPairing (ω w₂.head) w₂.direction.opposite v.direction.opposite
    let intermediate := Surgery.switch ω u.head p₁
    let output := Surgery.switch intermediate w₂.head p₂
    u.head ≠ w₂.head ∧ p₁ ≠ ω u.head ∧ p₂ ≠ ω w₂.head ∧
      a.trace output = aPre ++ u :: (middle ++ w₂ :: successor ω v :: bPost) ∧
      q.trace output = qPre ++ w₁ :: successor ω u :: aPost ∧
      (reverseStub q ω).trace output =
        qPost.reverse.map Dart.reverse ++
          (successor ω w₂).reverse :: v.reverse :: bPre.reverse.map Dart.reverse := by
  dsimp only
  let p₁ := crossPairing (ω u.head) u.direction.opposite w₁.direction.opposite
  let L := Surgery.switch ω u.head p₁
  have hmem {l : List Dart} {e : Dart} (he : e ∈ l) : e.bond ∈ TraceSegment.support l :=
    List.mem_toFinset.mpr (List.mem_map_of_mem he)
  have hu : u ∈ a.trace ω := by simp [ha]
  have hu' : successor ω u ∈ a.trace ω := by simp [ha]
  have hw : w₁ ∈ q.trace ω := by simp [hq]
  have hw' : successor ω w₁ ∈ q.trace ω := by simp [hq]
  have hv : v ∈ b.trace ω := by simp [hb]
  have hv' : successor ω v ∈ b.trace ω := by simp [hb]
  have hsites : u.head ≠ w₂.head := by
    intro h
    obtain ⟨hne, hsep⟩ := contact_port_hypotheses_of_disjoint ω (a.trace ω) (q.trace ω)
      u w₁ hu hu' hw h₁ haq
    rcases contact_consumes_bonds ω u w₁ v h₁ (h₂.symm.trans h.symm) hne hsep with h | h | h | h
    · exact Finset.disjoint_left.mp hab (hmem hu) (h ▸ hmem hv)
    · exact Finset.disjoint_left.mp hqb (hmem hw) (h ▸ hmem hv)
    · exact Finset.disjoint_left.mp hab (hmem hu') (h ▸ hmem hv)
    · exact Finset.disjoint_left.mp hqb (hmem hw') (h ▸ hmem hv)
  have hB : b.trace L = b.trace ω :=
    entrance_trace_eq_switch_of_third_passage a q b ω u w₁ hu hu' hw hw' h₁
      haq hab.symm hqb.symm p₁
  have hvNext : successor L v = successor ω v :=
    successor_switch_eq_of_ne ω u.head p₁ v (by rwa [← h₂, ne_comm])
  have hwNext : successor L w₂ = successor ω w₂ :=
    successor_switch_eq_of_ne ω u.head p₁ w₂ hsites.symm
  have hstate : L w₂.head = ω w₂.head := switch_eq_of_ne ω u.head w₂.head p₁ hsites.symm
  obtain ⟨hp₁, hA, _⟩ := entrance_oneSwitch_traces a q ω u w₁ aPre aPost qPre qAfter ha hq h₁ haq
  change a.trace L = _ at hA
  obtain ⟨hne, hsep⟩ := contact_port_hypotheses_of_disjoint ω (a.trace ω) (q.trace ω)
    u w₁ hu hu' hw h₁ haq
  have hQ : q.trace L = qPre ++ w₁ :: successor ω u :: aPost := by
    have he := terminal_trace_after_cross_switch q a ω w₁ u qPre aPost qAfter aPre hq ha h₁.symm haq.symm
    simpa only [← h₁, crossPairing_comm _ _ _ hne hsep, L, p₁] using he
  have hdj : Disjoint (TraceSegment.support (a.trace L)) (TraceSegment.support (b.trace L)) := by
    rw [hB]
    apply trace_support_disjoint_of_two hab hqb
    intro d hd
    rw [hA, show aPre ++ u :: successor ω w₁ :: qAfter =
      (aPre ++ [u]) ++ (successor ω w₁ :: qAfter) by simp] at hd
    rcases List.mem_append.mp hd with hd | hd
    · left
      rw [ha]
      rcases List.mem_append.mp hd with hd | hd
      · exact List.mem_append_left _ hd
      · obtain rfl := List.mem_singleton.mp hd
        exact List.mem_append_right _ (by simp)
    · right
      rw [hq]
      exact List.mem_append_right _ (List.mem_cons_of_mem _ hd)
  have hA' : a.trace L = (aPre ++ u :: middle) ++ w₂ :: successor L w₂ :: qPost := by
    rw [hA, hwNext, horder, List.append_assoc, List.cons_append]
  have hB' : b.trace L = bPre ++ v :: successor L v :: bPost := by rw [hB, hb, hvNext]
  have hQdisB : Disjoint (TraceSegment.support (q.trace L)) (TraceSegment.support (b.trace L)) := by
    rw [hB]
    apply trace_support_disjoint_of_two hqb hab
    intro d hd
    rw [hQ] at hd
    rcases List.mem_append.mp hd with hd | hd
    · exact Or.inl (hq ▸ List.mem_append_left _ hd)
    · rcases List.mem_cons.mp hd with rfl | hd
      · exact Or.inl hw
      · exact Or.inr (ha ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hd))
  have hrev : reverseStub a L = reverseStub q ω := by
    have he : (a.trace L).getLast? = (q.trace ω).getLast? := by
      rw [hA, hq, List.getLast?_append_of_ne_nil _ (by simp),
        List.getLast?_append_of_ne_nil _ (by simp)]
      simp
    rw [terminal_getLast_eq, terminal_getLast_eq, Option.some.injEq] at he
    exact LocalCounts.stub_eq_of_dart_eq (congrArg Dart.reverse he)
  have hQdisA : Disjoint (TraceSegment.support (q.trace L)) (TraceSegment.support (a.trace L)) := by
    apply terminalSupports_disjoint
    · intro h
      subst q
      exact Finset.disjoint_left.mp haq (hmem hu) (hmem hu)
    · rw [hrev]
      exact (LocalCounts.otherEnd_ne q ω).symm
  have hleft : q.trace (Surgery.switch L w₂.head
      (crossPairing (ω w₂.head) w₂.direction.opposite v.direction.opposite)) = q.trace L :=
    entrance_trace_eq_switch_of_third_passage a b q L w₂ v (by simp [hA']) (by simp [hA'])
      (by simp [hB']) (by simp [hB']) h₂ hdj hQdisA hQdisB _
  have hsecond := entrance_oneSwitch_traces a b L w₂ v (aPre ++ u :: middle) qPost bPre bPost
    hA' hB' h₂ hdj
  dsimp only at hsecond
  rw [hstate, hvNext, hwNext, hrev] at hsecond
  exact ⟨hsites, hp₁, hsecond.1, by simpa only [List.append_assoc, List.cons_append] using hsecond.2.1,
    hleft.trans hQ, hsecond.2.2⟩

end Lorentz.Exposure
