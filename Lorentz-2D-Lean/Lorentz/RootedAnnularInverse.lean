module

public import Lorentz.RootedAnnularReplay

@[expose] public section

namespace Lorentz.Surgery

open Geometry Function
open scoped Classical

private theorem dropLast_append_right {L R : List Dart} (h : R ≠ []) :
    (L ++ R).dropLast = L ++ R.dropLast := by
  obtain ⟨d,t,rfl⟩ := List.exists_cons_of_ne_nil h
  exact List.dropLast_append_cons

private theorem terminalSites_of_dropLast_head {inside : Finset Vertex} {ω : Config}
    (stub : CutStub inside) {d : Dart} (hd : d ∈ (stub.trace ω).dropLast) :
    d.head ∈ terminalSites stub ω :=
  List.mem_toFinset.mpr (List.mem_map_of_mem hd)

private theorem tail_mem_terminalSites {inside : Finset Vertex} {ω : Config}
    (stub : CutStub inside) {d : Dart} (hd : d ∈ stub.trace ω) (hs : d.tail ∈ inside) :
    d.tail ∈ terminalSites stub ω := by
  unfold terminalSites
  rw [follows_heads_dropLast_eq_tails_tail (stub.trace_follows ω)]
  apply List.mem_toFinset.mpr
  apply List.mem_map_of_mem
  obtain ⟨t,ht⟩ := List.head?_eq_some_iff.mp (terminal_head?_eq stub ω)
  rw [ht,List.tail_cons]
  rw [ht,List.mem_cons] at hd
  exact hd.resolve_left (fun h => stub.tail_outside (h ▸ hs))

private theorem tail_mem_armSites {ω : Config} {hit : Dart} {post : List Dart}
    (hf : TraceSegment.follows ω (hit :: post)) {e : Dart} (he : e ∈ post) :
    e.tail ∈ ((hit :: post).dropLast.map Dart.head).toFinset := by
  rw [follows_heads_dropLast_eq_tails_tail hf]
  exact List.mem_toFinset.mpr (List.mem_map_of_mem he)

private theorem no_heads_in_prefix_suffix {inside : Finset Vertex} {ω : Config}
    (stub : CutStub inside) (pre after : List Dart) (a : Dart)
    (hs : stub.trace ω = pre ++ a :: after)
    (hunique : ∀ d ∈ stub.trace ω, d.head = a.head → d = a) :
    (∀ d ∈ pre, d.head ≠ a.head) ∧ (∀ d ∈ after, d.head ≠ a.head) := by
  have hn := stub.trace_bond_nodup ω
  rw [hs,List.map_append,List.nodup_append,List.map_cons,List.nodup_cons] at hn
  constructor
  · intro d hd he
    have hd' : d ∈ stub.trace ω := hs.symm ▸ List.mem_append_left _ hd
    exact hn.2.2 _ (List.mem_map_of_mem hd) _ (by simp)
      (congrArg Dart.bond (hunique d hd' he))
  · intro d hd he
    have hd' : d ∈ stub.trace ω := hs.symm ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hd)
    exact hn.2.1.1 ((congrArg Dart.bond (hunique d hd' he)) ▸ List.mem_map_of_mem hd)

private theorem tail_avoids_contact_before {inside : Finset Vertex} {ω : Config}
    (stub : CutStub inside) (a : Dart) (K : TerminalContactCut ω stub a)
    (hu : ∀ d ∈ stub.trace ω, d.head = a.head → d = a)
    {d : Dart} (hd : d ∈ K.before ++ [a]) : d.tail ≠ a.head := by
  intro he
  have hFull : d ∈ stub.trace ω := K.trace_eq.symm ▸ List.mem_append_left _ hd
  have ha := K.arrivals.1
  have hEq := outgoing_eq_of_unique_arrival stub hFull
    (terminal_dropLast_head_inside stub ω ha) he hu
  have hin : successor ω a ∈ K.after := by
    exact List.mem_of_getElem? (i := 0) (by rw [← List.head?_eq_getElem?,K.ends])
  have hn := stub.trace_bond_nodup ω
  rw [K.trace_eq,List.map_append,List.nodup_append] at hn
  exact hn.2.2 _ (List.mem_map_of_mem hd) _ (List.mem_map_of_mem hin) (congrArg Dart.bond hEq)

private theorem traceBeforeTag_from_trace_split {inside : Finset Vertex} (ω : Config)
    (stub : CutStub inside) (tag hit : Dart) (pre post : List Dart)
    (h : stub.trace ω = pre ++ hit :: post) (hb : hit.bond = tag.bond) :
    traceBeforeTag stub ω tag = pre := by
  apply traceBeforeTag_of_split _ _ _ _ _ _ h hb
  have hn := stub.trace_bond_nodup ω
  rw [h,List.map_append,List.nodup_append] at hn
  intro d hd he
  exact hn.2.2 _ (List.mem_map_of_mem hd) _ (by simp) (he.trans hb.symm)

namespace RootedClosingPieces

variable {inside : Finset Vertex} {ω : Config} {route tagged : CutStub inside} {hit : Dart}
  (D : RootedClosingPieces ω route tagged hit)

def firstRecord : Arrival := ⟨D.routeFirst,D.routeBefore.length+1⟩
def secondRecord : Arrival :=
  ⟨D.routeSecond,(D.routeBefore ++ [D.routeFirst] ++ D.routeBetween).length+1⟩

private theorem original_unique_contacts :
    (∀ d ∈ route.trace ω, d.head = D.routeFirst.head → d = D.routeFirst) ∧
    (∀ d ∈ route.trace ω, d.head = D.routeSecond.head → d = D.routeSecond) ∧
    (∀ d ∈ tagged.trace ω, d.head = D.taggedFirst.head → d = D.taggedFirst) ∧
    (∀ d ∈ tagged.trace ω, d.head = D.taggedSecond.head → d = D.taggedSecond) := by
  let K₁ : TerminalContactCut ω route D.routeFirst :=
    ⟨D.routeBefore,(D.routeBetween ++ [D.routeSecond]) ++ D.routeAfter,
      by simpa only [List.append_assoc] using D.routeTrace,by simp⟩
  let K₂ : TerminalContactCut ω route D.routeSecond :=
    ⟨(D.routeBefore ++ [D.routeFirst]) ++ D.routeBetween,D.routeAfter,
      by simpa only [List.append_assoc] using D.routeTrace,D.routeAfter_ne⟩
  let L₁ : TerminalContactCut ω tagged D.taggedFirst :=
    ⟨D.taggedBefore,(D.taggedBetween ++ [D.taggedSecond]) ++ D.taggedAfter,
      by simpa only [List.append_assoc] using D.taggedTrace,by simp⟩
  let L₂ : TerminalContactCut ω tagged D.taggedSecond :=
    ⟨(D.taggedBefore ++ [D.taggedFirst]) ++ D.taggedBetween,D.taggedAfter,
      by simpa only [List.append_assoc] using D.taggedTrace,D.taggedAfter_ne⟩
  have ha := K₁.arrivals
  have hb := K₂.arrivals
  have hu := L₁.arrivals
  have hv := L₂.arrivals
  exact ⟨fun d hd hh => contact_unique_left_arrival ω _ _ _ _ d (List.mem_of_mem_dropLast ha.1)
      ha.2 (List.mem_of_mem_dropLast hu.1) hu.2 hd D.firstHeads hh (route.trace_bond_nodup ω) D.disjoint,
    fun d hd hh => contact_unique_left_arrival ω _ _ _ _ d (List.mem_of_mem_dropLast hb.1)
      hb.2 (List.mem_of_mem_dropLast hv.1) hv.2 hd D.secondHeads hh (route.trace_bond_nodup ω) D.disjoint,
    fun d hd hh => contact_unique_left_arrival ω _ _ _ _ d (List.mem_of_mem_dropLast hu.1)
      hu.2 (List.mem_of_mem_dropLast ha.1) ha.2 hd D.firstHeads.symm hh
      (tagged.trace_bond_nodup ω) D.disjoint.symm,
    fun d hd hh => contact_unique_left_arrival ω _ _ _ _ d (List.mem_of_mem_dropLast hv.1)
      hv.2 (List.mem_of_mem_dropLast hb.1) hb.2 hd D.secondHeads.symm hh
      (tagged.trace_bond_nodup ω) D.disjoint.symm⟩

private theorem route_read_splits :
    (route.trace ω).dropLast = D.routeBefore ++ D.routeFirst ::
      (D.routeBetween ++ [D.routeSecond] ++ D.routeAfter.dropLast) ∧
    (route.trace ω).dropLast = (D.routeBefore ++ [D.routeFirst] ++ D.routeBetween) ++
      D.routeSecond :: D.routeAfter.dropLast := by
  rw [D.routeTrace,dropLast_append_right D.routeAfter_ne]
  simp [List.append_assoc]

theorem firstInversePrefix {output : Config} (tag : Dart) (first : Dart) (rest : List Dart)
    (hclosed : TraceSegment.follows output ((first :: rest) ++ [first]))
    (hbox : ∀ d ∈ first :: rest, d.head ∈ inside)
    (htag : ∃ d ∈ first :: rest, d.bond = tag.bond)
    (hCycle : first :: rest = (D.routeBetween ++ [D.routeSecond]) ++
      (D.taggedBetween ++ [D.taggedSecond]).reverse.map Dart.reverse)
    (hOut : route.trace output = (D.routeBefore ++ [D.routeFirst]) ++
      (D.taggedBefore ++ [D.taggedFirst]).reverse.map Dart.reverse)
    (hFirst : contactWith (terminalSites tagged ω) (indexedArrivals (route.trace ω).dropLast) =
      some D.firstRecord) :
    Nonempty (ContactPrefix (cycleSites output tag) (indexedArrivals (route.trace output).dropLast)
      D.firstRecord) := by
  let a := D.routeFirst
  let u := D.taggedFirst
  let L := (D.taggedBefore ++ [u]).reverse.map Dart.reverse
  let P := D.routeBefore
  let M := D.routeBetween ++ [D.routeSecond] ++ D.routeAfter.dropLast
  let S := terminalSites tagged ω
  let T := cycleSites output tag
  have hCuts := D.route_read_splits
  have hF : contactWith S (indexedArrivals (P ++ a :: M)) = some ⟨a,P.length+1⟩ := by
    rw [← hCuts.1]
    exact hFirst
  have hL : L ≠ [] := by simp [L]
  have hNew : (route.trace output).dropLast = P ++ a :: L.dropLast := by
    rw [hOut,dropLast_append_right hL]
    simp [P,a,L,List.append_assoc]
  have hUniq := D.original_unique_contacts
  have hole : route.trace ω = P ++ a :: ((D.routeBetween ++ [D.routeSecond]) ++ D.routeAfter) := by
    simpa [P,a,List.append_assoc] using D.routeTrace
  have hAv := no_heads_in_prefix_suffix route P _ a hole hUniq.1
  have hM : ∀ d ∈ M, d.head ≠ a.head := fun d h =>
    hAv.2 _ (by
      rcases List.mem_append.mp h with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (List.mem_of_mem_dropLast h))
  have hSites := cycleSites_eq_of_tagged_closed_trace output tag first rest hclosed htag
  let K : TerminalContactCut ω tagged u :=
    ⟨D.taggedBefore,(D.taggedBetween ++ [D.taggedSecond]) ++ D.taggedAfter,
      by simpa only [u,List.append_assoc] using D.taggedTrace,by simp⟩
  have hStart : (D.taggedBetween ++ [D.taggedSecond]).head? = some (successor ω u) := by
    have h := K.ends
    change ((D.taggedBetween ++ [D.taggedSecond]) ++ D.taggedAfter).head? = _ at h
    cases hB : D.taggedBetween <;> simpa [hB] using h
  have hStartMem : successor ω u ∈ D.taggedBetween ++ [D.taggedSecond] :=
    List.mem_of_getElem? (i := 0) (by rwa [← List.head?_eq_getElem?])
  have haT : a.head ∈ T := by
    change a.head ∈ cycleSites output tag
    rw [hSites,hCycle]
    have h' : (successor ω u).reverse ∈ (D.taggedBetween ++ [D.taggedSecond]).reverse.map Dart.reverse :=
      List.mem_map_of_mem (List.mem_reverse.mpr hStartMem)
    have hh : (successor ω u).reverse.head = a.head := by
      rw [Dart.head_reverse,successor_tail,D.firstHeads]
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,List.mem_append_right _ h',hh⟩)
  have hContain (x : Vertex) (hx : x ∈ T) : x ∈ S ∨ x ∈ M.map Dart.head := by
    have hx' : x ∈ ((first :: rest).map Dart.head).toFinset := hSites ▸ hx
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx')
    have hh := hbox d hd
    rw [hCycle,List.mem_append] at hd
    rcases hd with h | h
    · exact Or.inr (List.mem_map_of_mem (List.mem_append_left _ h))
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
      have he' : e ∈ tagged.trace ω := by
        rw [D.taggedTrace]
        exact List.mem_append_left _ (List.mem_append_right _ (List.mem_reverse.mp he))
      exact Or.inl (by
        rw [Dart.head_reverse]
        exact tail_mem_terminalSites tagged he' (by simpa only [Dart.head_reverse] using hh))
  have hAfter (d : Dart) (hd : d ∈ L.dropLast) :
      d.head ≠ a.head ∧ (d.head ∈ S ∨ d.head ∈ M.map Dart.head) := by
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_of_mem_dropLast hd)
    have he' := List.mem_reverse.mp he
    have heT : e ∈ tagged.trace ω := by rw [K.trace_eq]; exact List.mem_append_left _ he'
    have heInside : e.tail ∈ inside := by
      have hh := terminal_dropLast_head_inside route output (hNew.symm ▸
        List.mem_append_right _ (List.mem_cons_of_mem _ hd))
      simpa only [Dart.head_reverse] using hh
    rw [Dart.head_reverse,D.firstHeads]
    exact ⟨tail_avoids_contact_before tagged u K hUniq.2.2.1 he',
      Or.inl (tail_mem_terminalSites tagged heT heInside)⟩
  rw [hNew]
  exact ⟨ContactPrefix.of_dart_splices P M L.dropLast a hAv.1 hM hF haT hContain hAfter⟩

theorem secondInversePrefix (tag : Dart) (hitBond : hit.bond = tag.bond) (p : Pairing)
    (hxy : D.routeFirst.head ≠ D.routeSecond.head)
    (hFirst : contactWith ((traceBeforeTag (reverseStub tagged ω) ω tag).map Dart.head).toFinset
      (indexedArrivals (route.trace ω).dropLast) = some D.secondRecord) :
    let q := pairingFor D.routeSecond.direction.opposite D.taggedSecond.direction.opposite
    let out := switch (switch ω D.routeFirst.head p) D.routeSecond.head q
    let right := reverseStub route ω
    Nonempty (ContactPrefix (terminalSites right out)
      (indexedArrivals (traceBeforeTag route (switch out D.routeFirst.head (ω D.routeFirst.head)) tag))
      D.secondRecord) := by
  let a := D.routeFirst
  let b := D.routeSecond
  let v := D.taggedSecond
  let q := pairingFor b.direction.opposite v.direction.opposite
  let mid := switch ω b.head q
  let out := switch (switch ω a.head p) b.head q
  let right := reverseStub route ω
  let P := D.routeBefore ++ [a] ++ D.routeBetween
  let R := D.routeAfter
  let U := D.taggedAfter
  let S := ((traceBeforeTag (reverseStub tagged ω) ω tag).map Dart.head).toFinset
  let Z := terminalSites right out
  obtain ⟨A,B,hHit,_⟩ := List.eq_append_cons_of_mem D.hit_mem
  let Q := (D.taggedBefore ++ [D.taggedFirst]) ++ A
  let Rest := (B ++ [v]) ++ U
  let V := (B ++ [v]).reverse.map Dart.reverse
  have hOldTagged : tagged.trace ω = Q ++ hit :: Rest := by
    rw [D.taggedTrace,hHit]
    simp [Q,Rest,U,v,List.append_assoc]
  have hArm : S = ((hit :: Rest).dropLast.map Dart.head).toFinset :=
    secondArmSites_eq_postTag_heads ω tagged tag hit Q Rest hOldTagged hitBond
  have hArmFollow : TraceSegment.follows ω (hit :: Rest) := by
    have h := tagged.trace_follows ω
    rw [hOldTagged] at h
    exact (List.isChain_append.mp h).2.1
  have hROld : route.trace ω = (P ++ [b]) ++ R := by
    simpa [P,a,b,R,List.append_assoc] using D.routeTrace
  have hOldDrop : (route.trace ω).dropLast = P ++ b :: R.dropLast := D.route_read_splits.2
  have hRaw := D.second_trace
  change route.trace mid = _ ∧ _ at hRaw
  have hReplay : route.trace mid =
      (P ++ b :: V) ++ hit.reverse :: (Q.reverse.map Dart.reverse) := by
    rw [hRaw.1,hHit]
    simp [P,V,Q,v,b,a,List.reverse_append,List.reverse_cons,List.map_append,List.append_assoc]
  have hrestore : switch out a.head (ω a.head) = mid := by
    change switch (switch (switch ω a.head p) b.head q) a.head (ω a.head) = mid
    rw [switch_comm ω hxy p q]
    change switch (switch mid a.head p) a.head (ω a.head) = mid
    have he : mid a.head = ω a.head := switch_eq_of_ne _ _ _ _ hxy
    rw [← he,switch_restore]
  have hStop : traceBeforeTag route (switch out a.head (ω a.head)) tag = P ++ b :: V := by
    rw [hrestore]
    exact traceBeforeTag_from_trace_split mid route tag hit.reverse _ _ hReplay
      (hit.bond_reverse.trans hitBond)
  have hright : right.trace out = R.reverse.map Dart.reverse ++ U := by
    have h := D.rightTrace_after_both p
    change (reverseStub route ω).trace (switch mid a.head p) = _ at h
    change (reverseStub route ω).trace (switch (switch ω a.head p) b.head q) = _
    rwa [switch_comm ω hxy p q]
  have hrightDrop : (right.trace out).dropLast = R.reverse.map Dart.reverse ++ U.dropLast := by
    rw [hright,dropLast_append_right D.taggedAfter_ne]
  let K : TerminalContactCut ω route b := ⟨P,R,hROld,D.routeAfter_ne⟩
  let L : TerminalContactCut ω tagged v :=
    ⟨(D.taggedBefore ++ [D.taggedFirst]) ++ D.taggedBetween,U,
      by simpa only [U,v,List.append_assoc] using D.taggedTrace,D.taggedAfter_ne⟩
  have hRF : TraceSegment.follows ω (b :: R) := by
    have h := route.trace_follows ω
    rw [hROld,List.append_assoc,List.singleton_append] at h
    exact (List.isChain_append.mp h).2.1
  have hB : b.head ∈ S := by
    have hx : v.head ∈ ((hit :: Rest).dropLast.map Dart.head).toFinset := by
      change v.head ∈ ((hit :: ((B ++ [v]) ++ U)).dropLast.map Dart.head).toFinset
      rw [show hit :: ((B ++ [v]) ++ U) = (hit :: B ++ [v]) ++ U by simp [List.append_assoc],
        dropLast_append_right D.taggedAfter_ne]
      exact List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_append_left _ (by simp)))
    rw [D.secondHeads,hArm]
    exact hx
  have hNew : b.head ∈ Z := by
    change b.head ∈ terminalSites right out
    have hb' : successor ω b ∈ R :=
      List.mem_of_getElem? (i := 0) (by rw [← List.head?_eq_getElem?,K.ends])
    have hd : (successor ω b).reverse ∈ (right.trace out).dropLast := by
      rw [hrightDrop]
      exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_reverse.mpr hb'))
    have h := terminalSites_of_dropLast_head right hd
    simpa only [Dart.head_reverse,successor_tail] using h
  have hZ (x : Vertex) (hx : x ∈ Z) : x ∈ S ∨ x ∈ R.dropLast.map Dart.head := by
    change x ∈ terminalSites right out at hx
    rw [terminalSites,hrightDrop] at hx
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    rcases List.mem_append.mp hd with h | h
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
      have hm : e.tail ∈ (b :: R).dropLast.map Dart.head := by
        rw [follows_heads_dropLast_eq_tails_tail hRF]
        exact List.mem_map_of_mem (List.mem_reverse.mp he)
      obtain ⟨f,hf,hfe⟩ := List.mem_map.mp hm
      have heq : (e.reverse).head = f.head := by rw [Dart.head_reverse, hfe]
      rw [heq]
      have hn : R ≠ [] := D.routeAfter_ne
      rw [show b :: R = [b] ++ R by simp, dropLast_append_right hn,List.mem_append,List.mem_singleton] at hf
      exact hf.elim (fun h => Or.inl (h.symm ▸ hB)) (fun h => Or.inr (List.mem_map_of_mem h))
    · left
      rw [hArm,show hit :: Rest = (hit :: B ++ [v]) ++ U by simp [Rest,List.append_assoc],
        dropLast_append_right D.taggedAfter_ne]
      exact List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_append_right _ h))
  have hUniq := D.original_unique_contacts
  have hAvoid := no_heads_in_prefix_suffix route P R b (by simpa [List.append_assoc] using hROld) hUniq.2.1
  have hV (d : Dart) (hd : d ∈ V) :
      d.head ≠ b.head ∧ (d.head ∈ S ∨ d.head ∈ R.dropLast.map Dart.head) := by
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hd
    have he' := List.mem_reverse.mp he
    have heL : e ∈ L.before ++ [v] := by
      change e ∈ ((D.taggedBefore ++ [D.taggedFirst]) ++ D.taggedBetween) ++ [v]
      rw [hHit]
      simp only [List.append_assoc]
      exact List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_right _ (List.mem_cons_of_mem _ he')))
    rw [Dart.head_reverse,D.secondHeads]
    exact ⟨tail_avoids_contact_before tagged v L hUniq.2.2.2 heL,
      Or.inl (hArm.symm ▸ tail_mem_armSites hArmFollow (List.mem_append_left _ he'))⟩
  have hStart : contactWith S (indexedArrivals (P ++ b :: R.dropLast)) =
      some ⟨b,P.length+1⟩ := by rw [← hOldDrop]; exact hFirst
  change Nonempty (ContactPrefix Z
    (indexedArrivals (traceBeforeTag route (switch out a.head (ω a.head)) tag)) D.secondRecord)
  rw [hStop]
  exact ⟨ContactPrefix.of_dart_splices P R.dropLast V b hAvoid.1
    (fun d hd => hAvoid.2 d (List.mem_of_mem_dropLast hd)) hStart hNew hZ hV⟩

/-- The physical forward closure supplies both exact decoder prefixes.
The second prefix is read from the actual once-restored field and ends
before the tag, so it never scans the first arm after the tag. -/
theorem annular_certificate {i : ℕ} (hi : 1 ≤ i) {ω : Config}
    {route tagged : CutStub (square 0 (2^(i+1)-1))} {hit : Dart}
    (D : RootedClosingPieces ω route tagged hit) (gap : ℕ) (role : Bool)
    (htag : hit.bond = (⟨0,.east⟩ : Dart).bond)
    (hx : D.routeFirst.head ∉ square 0 (2^i-1))
    (hy : D.routeSecond.head ∉ square 0 (2^i-1))
    (hxy : D.routeFirst.head ≠ D.routeSecond.head) (hmid : ω ∈ rootedExitEvent i)
    (hFirst : contactWith (terminalSites tagged ω) (indexedArrivals (route.trace ω).dropLast) =
      some D.firstRecord)
    (hSecond : contactWith
      ((traceBeforeTag (reverseStub tagged ω) ω (⟨0,.east⟩ : Dart)).map Dart.head).toFinset
      (indexedArrivals (route.trace ω).dropLast) = some D.secondRecord) :
    let tag : Dart := ⟨0,.east⟩
    let record : TwoSwitchRecord (square 0 (2^(i+1)-1)) := ⟨route,reverseStub route ω,gap,role⟩
    ∃ output : Config, ∃ cert : TwoSwitchCertificate record ω output (cycleSites output tag) (some tag),
      cert.firstArrival = D.firstRecord ∧ cert.secondArrival = D.secondRecord ∧
      output ∈ rootedExitEvent i \ rootedExitEvent (i+1) ∧
      record.left.trace output = (D.routeBefore ++ [D.routeFirst]) ++
        (D.taggedBefore ++ [D.taggedFirst]).reverse.map Dart.reverse ∧
      record.right.trace output = D.routeAfter.reverse.map Dart.reverse ++ D.taggedAfter ∧
      ∃ first : Dart, ∃ rest : List Dart, TraceSegment.follows output ((first :: rest) ++ [first]) ∧
        (∀ d ∈ first :: rest, d.head ∈ square 0 (2^(i+1)-1) ∧
          d.tail ∈ square 0 (2^(i+1)-1)) ∧
        ∃ d ∈ first :: rest, d.bond = tag.bond := by
  let tag : Dart := ⟨0,.east⟩
  let record : TwoSwitchRecord (square 0 (2^(i+1)-1)) := ⟨route,reverseStub route ω,gap,role⟩
  obtain ⟨p,q,hp,hq,rfl,hout,hleft,first,rest,hC,hf,hbox,hm⟩ :=
    D.annular_output_with_traces hi htag hx hy hxy hmid
  let q := pairingFor D.routeSecond.direction.opposite D.taggedSecond.direction.opposite
  let output := switch (switch ω D.routeFirst.head p) D.routeSecond.head q
  obtain ⟨hF⟩ := D.firstInversePrefix tag first rest hf
    (fun d hd => (hbox d hd).1) hm hC hleft hFirst
  obtain ⟨hS⟩ := D.secondInversePrefix tag htag p hxy hSecond
  let cert : TwoSwitchCertificate record ω output (cycleSites output tag) (some tag) :=
    ⟨D.firstRecord,D.secondRecord,p,q,hxy,hp,hq,rfl,hF,hS⟩
  have hr : record.right.trace output = D.routeAfter.reverse.map Dart.reverse ++ D.taggedAfter := by
    change (reverseStub route ω).trace (switch (switch ω D.routeFirst.head p) D.routeSecond.head q) = _
    rw [switch_comm ω hxy p q]
    exact D.rightTrace_after_both p
  exact ⟨output,cert,rfl,rfl,hout,hleft,hr,first,rest,hf,hbox,hm⟩

end RootedClosingPieces

end Lorentz.Surgery
