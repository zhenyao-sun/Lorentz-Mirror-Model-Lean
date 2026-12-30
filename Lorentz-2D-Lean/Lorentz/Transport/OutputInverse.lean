module

public import Lorentz.Transport.DepthCharge
public import Lorentz.Transport.InsertionLaw

public section

namespace Lorentz.Transport

open Exposure Function Geometry MeasureTheory Surgery
open scoped ENNReal

theorem followed_heads_dropLast_eq_tails_tail (ω : Config) (l : List Dart)
    (h : TraceSegment.follows ω l) : (l.map Dart.head).dropLast = (l.map Dart.tail).tail := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b rest =>
      obtain ⟨hab, hb⟩ := List.isChain_cons_cons.mp h
      have he : a.head = b.tail := (successor_tail ω a).symm.trans (congrArg Dart.tail hab)
      simp only [List.map_cons, List.dropLast_cons_cons, List.tail_cons]
      have hr := ih hb
      change (b.head :: rest.map Dart.head).dropLast = rest.map Dart.tail at hr
      rw [he, hr]

private theorem reversedCycle_head_finset (ω : Config) (b : Dart) (middle : List Dart)
    (hcycle : TraceSegment.follows ω ((successor ω b :: middle) ++ [b])) :
    ((((successor ω b :: middle) ++ [b]).reverse.map Dart.reverse).map Dart.head).toFinset =
      (((successor ω b :: middle) ++ [b]).map Dart.head).toFinset := by
  let body := successor ω b :: middle
  let C := body ++ [b]
  have ht := followed_heads_dropLast_eq_tails_tail ω C hcycle
  have ht' : C.map Dart.tail = b.head :: body.map Dart.head := by
    change ((successor ω b).tail :: (middle ++ [b]).map Dart.tail) = _
    have htail : (middle ++ [b]).map Dart.tail = (C.map Dart.head).dropLast := ht.symm
    rw [successor_tail, htail]
    simp [C, List.map_append]
  change ((C.reverse.map Dart.reverse).map Dart.head).toFinset = (C.map Dart.head).toFinset
  have hrev : (C.reverse.map Dart.reverse).map Dart.head = (C.map Dart.tail).reverse := by
    simp [List.map_map, Function.comp_def, List.map_reverse]
  rw [hrev, List.toFinset_reverse, ht']
  simp [C, List.map_append, Finset.union_comm]

private theorem reversedCycle_bond_list (l : List Dart) :
    (l.reverse.map Dart.reverse).map Dart.bond = (l.map Dart.bond).reverse := by
  simp [List.map_map, Function.comp_def, List.map_reverse]

private theorem straddles_reverse (depth : CutLine) (e : Dart) :
    depth.Straddles e.reverse ↔ depth.Straddles e := by
  unfold CutLine.Straddles
  rw [Dart.head_reverse, show e.reverse.tail = e.head from rfl, or_comm]

private theorem terminal_cycle_insert_passage_inverse {cut : Finset Vertex}
    (stub : CutStub cut) (ω : Config) (a b : Dart) (pre post middle : List Dart)
    (htrace : stub.trace ω = pre ++ a :: successor ω a :: post)
    (hcycle : TraceSegment.follows ω ((successor ω b :: middle) ++ [b]))
    (hnodup : (((successor ω b :: middle) ++ [b]).map Dart.bond).Nodup)
    (hin : ∀ d ∈ ((successor ω b :: middle) ++ [b]), d.head ∈ cut)
    (hh : a.head = b.head)
    (hdis : Disjoint (TraceSegment.support (stub.trace ω))
      (TraceSegment.support ((successor ω b :: middle) ++ [b])))
    (hfirst : contactWith ((((successor ω b :: middle) ++ [b]).map Dart.head).toFinset)
      (indexedArrivals (stub.trace ω).dropLast) = some ⟨a, pre.length + 1⟩)
    (d : Dart) (hd : d ∈ ((successor ω b :: middle) ++ [b])) (hhead : d.head ≠ a.head) :
    let p := crossPairing (ω a.head) a.direction.opposite b.direction.opposite
    ω ∈ passageHeadCircuitCandidates cut (switch ω a.head p) d.head := by
  intro p
  have hbody : d ∈ successor ω b :: middle := by
    rcases List.mem_append.mp hd with h | h
    · exact h
    · exact (hhead ((congrArg Dart.head (List.mem_singleton.mp h)).trans hh.symm)).elim
  obtain ⟨earlier,later,hsplit⟩ := List.append_of_mem hbody
  obtain ⟨_,hout,hold⟩ := terminal_cycle_insert_and_recover stub ω a b d d pre post middle
    htrace hcycle hnodup hin hh hdis hfirst earlier later hsplit rfl
  apply mem_passageHeadCircuitCandidates stub _ ω d _ hold
  rw [hout]
  exact List.mem_append_left _ (List.mem_append_right _ hd)

/-- The two genuine switches at one retained contact insert opposite
traversals of the same circuit. Both completed fields have their
first-depth inverse, and the two fields are distinct. -/
theorem terminal_cycle_insert_two_depth_inverses {cut : Finset Vertex}
    (stub : CutStub cut) (ω : Config) (a b : Dart) (pre post middle : List Dart) (depth : CutLine)
    (htrace : stub.trace ω = pre ++ a :: successor ω a :: post)
    (hcycle : TraceSegment.follows ω ((successor ω b :: middle) ++ [b]))
    (hcycleNodup : (((successor ω b :: middle) ++ [b]).map Dart.bond).Nodup)
    (hinside : ∀ d ∈ ((successor ω b :: middle) ++ [b]), d.head ∈ cut)
    (hh : a.head = b.head)
    (hdis : Disjoint (TraceSegment.support (stub.trace ω))
      (TraceSegment.support ((successor ω b :: middle) ++ [b])))
    (hfirst : contactWith ((((successor ω b :: middle) ++ [b]).map Dart.head).toFinset)
      (indexedArrivals (stub.trace ω).dropLast) = some ⟨a, pre.length + 1⟩)
    (hshallow : ∀ d ∈ pre ++ [a], ¬depth.Straddles d)
    (hdeep : ∃ d ∈ middle, depth.Straddles d) :
    let C := (successor ω b :: middle) ++ [b]
    let p := crossPairing (ω a.head) a.direction.opposite b.direction.opposite
    let p' := crossPairing (ω a.head) a.direction.opposite (successor ω b).reverse.direction.opposite
    let out := switch ω a.head p
    let out' := switch ω a.head p'
    p ≠ ω a.head ∧ p' ≠ ω a.head ∧ out ≠ out' ∧
      stub.trace out = (pre ++ [a]) ++ C ++ (successor ω a :: post) ∧
      stub.trace out' = (pre ++ [a]) ++ C.reverse.map Dart.reverse ++ (successor ω a :: post) ∧
      ω ∈ depthMarkedCircuitCandidates stub out depth ∧
      ω ∈ depthMarkedCircuitCandidates stub out' depth ∧
      (∀ d ∈ C, d.head ≠ a.head → ω ∈ passageHeadCircuitCandidates cut out d.head) ∧
      (∀ d ∈ C.reverse.map Dart.reverse, d.head ≠ a.head →
        ω ∈ passageHeadCircuitCandidates cut out' d.head) := by
  classical
  intro C p p' out out'
  let b' := (successor ω b).reverse
  let middle' := middle.reverse.map Dart.reverse
  have hb' : successor ω b' = b.reverse := by
    dsimp [b']
    rw [reverse_successor, Equiv.apply_symm_apply]
  let C' := (successor ω b' :: middle') ++ [b']
  have hrev : C' = C.reverse.map Dart.reverse := by
    simp [C, C', b', middle', hb', List.reverse_append]
  have hc' : TraceSegment.follows ω C' := hrev ▸ follows_reverse ω C hcycle
  have hnodup' : (C'.map Dart.bond).Nodup := by
    rw [hrev, reversedCycle_bond_list, List.nodup_reverse]
    exact hcycleNodup
  have hsites : (C'.map Dart.head).toFinset = (C.map Dart.head).toFinset := by
    rw [hrev]
    exact reversedCycle_head_finset ω b middle hcycle
  have hin' (d : Dart) (hd : d ∈ C') : d.head ∈ cut := by
    have hd' := List.mem_toFinset.mpr (List.mem_map_of_mem (f := Dart.head) hd)
    rw [hsites, List.mem_toFinset] at hd'
    obtain ⟨e, he, h⟩ := List.mem_map.mp hd'
    rw [← h]
    exact hinside e he
  have hdis' : Disjoint (TraceSegment.support (stub.trace ω)) (TraceSegment.support C') := by
    rw [hrev]
    unfold TraceSegment.support
    rw [reversedCycle_bond_list, List.toFinset_reverse]
    exact hdis
  have hfirst' : contactWith (C'.map Dart.head).toFinset (indexedArrivals (stub.trace ω).dropLast) =
      some ⟨a, pre.length + 1⟩ := by rw [hsites]; exact hfirst
  have hh' : a.head = b'.head := by simpa [b'] using hh
  obtain ⟨d, hd, hcross⟩ := hdeep
  have hdeep' : ∃ d ∈ successor ω b' :: middle', depth.Straddles d :=
    ⟨d.reverse, List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_reverse.mpr hd)),
      (straddles_reverse depth d).mpr hcross⟩
  obtain ⟨hp, hout, hold⟩ := terminal_cycle_insert_firstDepth_inverse stub ω a b pre post middle depth
    htrace hcycle hcycleNodup hinside hh hdis hfirst hshallow ⟨d, List.mem_cons_of_mem _ hd, hcross⟩
  obtain ⟨hp', hout', hold'⟩ := terminal_cycle_insert_firstDepth_inverse stub ω a b' pre post middle' depth
    htrace hc' hnodup' hin' hh' hdis' hfirst' hshallow hdeep'
  change stub.trace out = (pre ++ [a]) ++ C ++ (successor ω a :: post) at hout
  change stub.trace out' = (pre ++ [a]) ++ C' ++ (successor ω a :: post) at hout'
  have hpass := terminal_cycle_insert_passage_inverse stub ω a b pre post middle htrace
    hcycle hcycleNodup hinside hh hdis hfirst
  have hpass' := terminal_cycle_insert_passage_inverse stub ω a b' pre post middle' htrace
    hc' hnodup' hin' hh' hdis' hfirst'
  refine ⟨hp, hp', ?_, hout, hout'.trans (by rw [hrev]), hold, hold', hpass, ?_⟩
  swap
  · intro d hd hnot
    have hd' : d ∈ C' := by rwa [hrev]
    exact hpass' d hd' hnot
  intro he
  have ht : (pre ++ [a]) ++ C ++ (successor ω a :: post) =
      (pre ++ [a]) ++ C' ++ (successor ω a :: post) := hout.symm.trans ((congrArg stub.trace he).trans hout')
  simp only [List.append_assoc] at ht
  have hwhole := (List.append_right_inj pre).mp ht
  have hhead := congrArg List.head? (List.cons.inj hwhole).2
  have hlast : successor ω b = b.reverse := by
    simpa [C, C', hb'] using hhead
  exact successor_ne_reverse ω b hlast

/-- A genuine change of a pairing identifies its physical switch site
from the restored and completed fields. -/
theorem switch_site_eq_of_same_completed (ω : Config) (w w' : Vertex) (p p' : Pairing)
    (hp : p ≠ ω w) (h : switch ω w p = switch ω w' p') : w = w' ∧ p = p' := by
  have hw : w = w' := by
    by_contra! hne
    apply hp
    have he := congrFun h w
    rwa [switch_at, switch_eq_of_ne _ _ _ _ hne] at he
  subst w'
  exact ⟨rfl, by simpa only [switch_at] using congrFun h w⟩

/-- At a completed contact, any two eligible potential centers within
the inspection ball coincide once its doubled radius is within the tested
separation scale. The test uses exactly the completed record's clocks. -/
theorem insertion_nearEligible_eq {ι : Type*} (center : ι → Point) (lifetime mark : ι → ℝ)
    (g : ℝ → ℝ) {S s : ℝ} (hs : S ≤ s) (w : Point) (r : ℝ) (i j : ι)
    (hi : Eligible lifetime (fun i j => dist (center i) (center j)) g mark S s i)
    (hj : Potential lifetime s j) (hwi : dist (center i) w ≤ r) (hwj : dist (center j) w ≤ r)
    (hr : 2 * r ≤ g s * Real.exp (-mark i)) : j = i := by
  by_contra! hne
  have hsep := hi.2 s ⟨hs, le_rfl⟩ j hne hj
  have hdist := dist_triangle_right (center i) (center j) w
  linarith only [hsep, hdist, hwi, hwj, hr]

@[expose] noncomputable def insertionNearbyPotential {ι : Type*} [Fintype ι] (s : ℝ) (lifetime : ι → ℝ)
    (center : ι → Point) (w : Point) (r : ℝ) : Finset ι := by
  classical
  exact Finset.univ.filter fun i => Potential lifetime s i ∧ dist (center i) w ≤ r

/-- Read the possible cleared coordinate from the completed lifetimes and
the recovered switch site. An eligible center excludes all other nearby
potential centers, including those whose nomination is empty. -/
@[expose] noncomputable def insertionClearCenter {ι : Type*} [Fintype ι] (s : ℝ) (lifetime : ι → ℝ)
    (center : ι → Point) (w : Point) (r : ℝ) : Option ι := by
  classical
  exact if h : (insertionNearbyPotential s lifetime center w r).Nonempty then some h.choose else none

theorem insertionClearCenter_eq_some {ι : Type*} [Fintype ι] (D : ClockTest ι) (O : ClockObservation D)
    (center : ι → Point) (hdist : D.distance = fun i j => dist (center i) (center j))
    (hs : D.start ≤ D.time) (w : Point) (r : ℝ) (i : ι)
    (hi : Eligible O.lifetime D.distance D.threshold O.mark D.start D.time i)
    (hwi : dist (center i) w ≤ r) (hr : 2 * r ≤ D.threshold D.time * Real.exp (-O.mark i)) :
    insertionClearCenter D.time O.lifetime center w r = some i := by
  classical
  have hex : (insertionNearbyPotential D.time O.lifetime center w r).Nonempty :=
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.1, hwi⟩⟩
  unfold insertionClearCenter
  rw [dite_eq_left hex]
  apply congrArg some
  rw [hdist] at hi
  have hj := (Finset.mem_filter.mp hex.choose_spec).2
  exact insertion_nearEligible_eq center O.lifetime O.mark D.threshold hs w r i hex.choose
    hi hj.1 hwi hj.2 hr

theorem measurable_insertionClearCenter {ι : Type*} [Fintype ι] [MeasurableSpace (Option ι)]
    (s : ℝ) (center : ι → Point) (w : Point) (r : ℝ) :
    Measurable (fun v : ι ⊕ ι → ℝ => insertionClearCenter s (fun i => v (.inl i)) center w r) := by
  classical
  let maskMeasurableSpace : MeasurableSpace (Finset ι) := ⊤
  have : MeasurableSingletonClass (Finset ι) := ⟨fun _ => trivial⟩
  let mask (v : ι ⊕ ι → ℝ) := insertionNearbyPotential s (fun i => v (.inl i)) center w r
  have hm : Measurable mask := by
    intro U _
    have hu : mask ⁻¹' U = ⋃ J : U, {v | mask v = J.val} := by ext v; simp
    rw [hu]
    apply MeasurableSet.iUnion
    intro J
    have hJ : {v | mask v = J.val} = ⋂ i : ι,
        {v | (Potential (fun j => v (.inl j)) s i ∧ dist (center i) w ≤ r) ↔ i ∈ J.val} := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, mask, Finset.ext_iff, insertionNearbyPotential,
        Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hJ]
    apply MeasurableSet.iInter
    intro i
    have hp : MeasurableSet {v : ι ⊕ ι → ℝ | Potential (fun j => v (.inl j)) s i} :=
      measurableSet_lt measurable_const (measurable_pi_apply _)
    by_cases hr : dist (center i) w ≤ r <;> by_cases hi : i ∈ J.val
    · simpa [hr, hi] using hp
    · have hp' : MeasurableSet {v : ι ⊕ ι → ℝ | ¬Potential (fun j => v (.inl j)) s i} := hp.compl
      simpa [hr, hi] using hp'
    · simp [hr, hi]
    · simp [hr, hi]
  exact (measurable_of_finite (fun J : Finset ι => if h : J.Nonempty then some h.choose else none)).comp hm

/-- Undo the auxiliary clock change at the recovered coordinate. -/
noncomputable def insertionClockUnshift {ι : Type*} (i : ι) (v : ι ⊕ ι → ℝ) : ι ⊕ ι → ℝ := by
  classical
  exact fun j => if j = Sum.inr i then v j - Real.log 32 else v j

theorem insertionClockUnshift_shift {ι : Type*} (i : ι) (v : ι ⊕ ι → ℝ) :
    insertionClockUnshift i (insertionClockShift i v) = v := by
  classical
  funext j
  by_cases h : j = Sum.inr i <;> simp [insertionClockUnshift, insertionClockShift, h]

/-- On the good mark event a peer of the shifted center keeps the
prescribed `g * M^(-1/40)` separation threshold in the completed clocks. -/
theorem insertionClockShift_peer_threshold {ι : Type*} (i j : ι) (hji : j ≠ i) (v : ι ⊕ ι → ℝ)
    {g M : ℝ} (hg : 0 ≤ g) (hM : 0 < M) (hmark : v (.inr j) ≤ Real.log M / 40) :
    g * M ^ (-(1 / 40 : ℝ)) ≤ g * Real.exp (-(insertionClockShift i v (.inr j))) := by
  classical
  have he : insertionClockShift i v (.inr j) = v (.inr j) := by
    simp [insertionClockShift, hji]
  rw [he, Real.rpow_def_of_pos hM]
  apply mul_le_mul_of_nonneg_left _ hg
  exact Real.exp_le_exp.mpr (by linarith only [hmark])

/-- The center translated by the small-circuit rule is the unique active
nomination on the restored circuit. The geometric input is its actual
diameter and the tile radius, compared with the eligible center's
separation threshold in the completed clocks. -/
theorem insertion_shiftCenter_eq_of_diameter {ι : Type*} (D : ClockTest ι)
    (O : ClockObservation D) (center : ι → Point)
    (hdist : D.distance = fun i j => dist (center i) (center j)) (hs : D.start ≤ D.time)
    (circuit : Finset Vertex) (radius diam : ℝ) (fallback i : ι) (x : Vertex)
    (hi : i ∈ O.active) (hix : D.nomination i = some x) (hx : x ∈ circuit)
    (hnear : ∀ j y, D.nomination j = some y → dist (center j) y.toPoint ≤ radius)
    (hdiam : ∀ y ∈ circuit, ∀ z ∈ circuit, dist y.toPoint z.toPoint ≤ diam)
    (hsep : 2 * radius + diam ≤ D.threshold D.time * Real.exp (-O.mark i)) :
    shiftCenterFromCircuit D.nomination circuit fallback (O.active) = i := by
  classical
  apply shiftCenterFromCircuit_of_unique D.nomination circuit fallback (O.active) i hi ⟨x, hx, hix⟩
  intro j hj hjsite
  obtain ⟨y, hy, hjy⟩ := hjsite
  by_contra! hne
  have hei := ((O.active_iff i).mp hi).1
  have hpj := ((O.active_iff j).mp hj).1.1
  rw [hdist] at hei
  have hlt := hei.2 D.time ⟨hs, le_rfl⟩ j hne hpj
  have htri := dist_triangle4 (center i) x.toPoint y.toPoint (center j)
  have hleft := hnear i x hix
  have hright := hnear j y hjy
  have hxy := hdiam x hx y hy
  rw [dist_comm y.toPoint (center j)] at htri
  linarith only [hlt, htri, hleft, hright, hxy, hsep]

/-- A competing active nominee on the recovered circuit can certify
separation using its own mark, which the translation leaves unchanged. -/
theorem insertion_shiftCenter_eq_of_peer_separation {ι : Type*} (D : ClockTest ι)
    (O : ClockObservation D) (center : ι → Point)
    (hdist : D.distance = fun i j => dist (center i) (center j)) (hs : D.start ≤ D.time)
    (circuit : Finset Vertex) (radius diam : ℝ) (fallback i : ι) (x : Vertex)
    (hi : i ∈ O.active) (hix : D.nomination i = some x) (hx : x ∈ circuit)
    (hnear : ∀ j y, D.nomination j = some y → dist (center j) y.toPoint ≤ radius)
    (hdiam : ∀ y ∈ circuit, ∀ z ∈ circuit, dist y.toPoint z.toPoint ≤ diam)
    (hsep : ∀ j ∈ O.active, j ≠ i → (∃ y ∈ circuit, D.nomination j = some y) →
      2 * radius + diam ≤ D.threshold D.time * Real.exp (-O.mark i) ∨
      2 * radius + diam ≤ D.threshold D.time * Real.exp (-O.mark j)) :
    shiftCenterFromCircuit D.nomination circuit fallback O.active = i := by
  classical
  apply shiftCenterFromCircuit_of_unique D.nomination circuit fallback O.active i hi ⟨x, hx, hix⟩
  intro j hj hjsite
  obtain ⟨y, hy, hjy⟩ := hjsite
  by_contra! hne
  have hei := ((O.active_iff i).mp hi).1
  have hej := ((O.active_iff j).mp hj).1
  rw [hdist] at hei hej
  have htri := dist_triangle4 (center i) x.toPoint y.toPoint (center j)
  have hleft := hnear i x hix
  have hright := hnear j y hjy
  have hxy := hdiam x hx y hy
  rw [dist_comm y.toPoint (center j)] at htri
  rcases hsep j hj hne ⟨y,hy,hjy⟩ with hsep | hsep
  · have hlt := hei.2 D.time ⟨hs, le_rfl⟩ j hne hej.1
    linarith only [hlt, htri, hleft, hright, hxy, hsep]
  · have hlt := hej.2 D.time ⟨hs, le_rfl⟩ i hne.symm hei.1
    dsimp only at hlt
    rw [dist_comm (center j) (center i)] at hlt
    linarith only [hlt, htri, hleft, hright, hxy, hsep]

/-- The physical part of a restored contact. The change-site proof keeps
the original physical field and a genuinely different pairing at the site. -/
structure RestoredContact (output : Config) where
  old : Config
  site : Vertex
  pairing : Pairing
  changed : pairing ≠ old site
  completes : switch old site pairing = output

theorem RestoredContact.old_injective {output : Config} :
    Function.Injective (RestoredContact.old (output := output)) := by
  rintro ⟨old, w, p, hp, h⟩ ⟨old', w', p', hp', h'⟩ he
  change old = old' at he
  subst old'
  obtain ⟨rfl, rfl⟩ := switch_site_eq_of_same_completed old w w' p p' hp (h.trans h'.symm)
  rfl

/-- The oriented stub inverse counts full physical contacts with the
switch site and pairing recovered. -/
theorem restoredContacts_card_le_stub {cut : Finset Vertex} (stub : CutStub cut)
    (output : Config) (depth : CutLine) (records : Finset (RestoredContact output))
    (hrecords : ∀ r ∈ records, r.old ∈ depthStubCircuitCandidates stub output depth) : records.card ≤ 4 := by
  exact (Finset.card_le_card_of_injOn RestoredContact.old hrecords
    RestoredContact.old_injective.injOn).trans (depthStubCircuitCandidates_card_le stub output depth)

/-- A fixed template cut and marked active passage also determine the
switch site and restored pairing instead of adding new record choices. -/
theorem restoredContacts_card_le_passage (cut : Finset Vertex) (output : Config) (y : Vertex)
    (records : Finset (RestoredContact output))
    (hrecords : ∀ r ∈ records, r.old ∈ passageHeadCircuitCandidates cut output y) : records.card ≤ 8 := by
  exact (Finset.card_le_card_of_injOn RestoredContact.old hrecords
    RestoredContact.old_injective.injOn).trans (passageHeadCircuitCandidates_card_le cut output y)

/-- Grid lines that can carry a marked point at the specified distance
from the supporting line. The offset incorporates the common grid shift. -/
noncomputable def insertionLineIndices (coordinate offset spacing radius : ℝ) : Finset ℤ :=
  Finset.Icc ⌈(coordinate - radius - offset) / spacing⌉ ⌊(coordinate + radius - offset) / spacing⌋

theorem mem_insertionLineIndices_iff {coordinate offset spacing radius : ℝ} (hs : 0 < spacing)
    (k : ℤ) : k ∈ insertionLineIndices coordinate offset spacing radius ↔
    |offset + (k : ℝ) * spacing - coordinate| ≤ radius := by
  simp only [insertionLineIndices, Finset.mem_Icc, Int.ceil_le, Int.le_floor,
    div_le_iff₀ hs, le_div_iff₀ hs, abs_le]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

theorem insertionLineIndices_card_le {coordinate offset spacing radius : ℝ}
    (hs : 0 < spacing) (hr : 0 ≤ radius) :
    ((insertionLineIndices coordinate offset spacing radius).card : ℝ) ≤ 1 + 2 * radius / spacing := by
  let lo := ⌈(coordinate - radius - offset) / spacing⌉
  let hi := ⌊(coordinate + radius - offset) / spacing⌋
  change ((Finset.Icc lo hi).card : ℝ) ≤ _
  rw [Int.card_Icc]
  by_cases hnonneg : 0 ≤ hi + 1 - lo
  · have hcast : (((hi + 1 - lo).toNat : ℕ) : ℝ) = (hi : ℝ) + 1 - (lo : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hnonneg
    rw [hcast]
    have hlo : (coordinate - radius - offset) / spacing ≤ lo := Int.le_ceil _
    have hhi : (hi : ℝ) ≤ (coordinate + radius - offset) / spacing := Int.floor_le _
    calc
      _ ≤ (coordinate + radius - offset) / spacing + 1 - (coordinate - radius - offset) / spacing := by
        linarith only [hlo, hhi]
      _ = _ := by ring
  · have hz : (hi + 1 - lo).toNat = 0 := Int.toNat_eq_zero.mpr (le_of_not_ge hnonneg)
    rw [hz, Nat.cast_zero]
    positivity

theorem insertionActiveMask_measurable {ι : Type*} [Fintype ι]
    [MeasurableSpace (Finset ι)] (D : ClockTest ι) (hstart : D.start ≤ D.time)
    (hmono : Monotone D.threshold) (hnonneg : 0 ≤ D.threshold D.time) (hα : 0 ≤ D.alpha) :
    Measurable (fun v : ι ⊕ ι → ℝ => (D.observe v).active) := by
  classical
  intro A _
  let mask := fun v : ι ⊕ ι → ℝ => (D.observe v).active
  have he : mask ⁻¹' A = ⋃ (J : A), ⋃ alive : Finset ι, D.maskEvent alive J.val := by
    ext v
    simp only [Set.mem_preimage, Set.mem_iUnion, D.mem_maskEvent_iff_observe]
    constructor
    · intro hv
      exact ⟨⟨mask v, hv⟩, (D.observe v).alive, rfl, rfl⟩
    · rintro ⟨J, _, _, hJ⟩
      change (D.observe v).active ∈ A
      rw [hJ]
      exact J.property
  rw [he]
  exact MeasurableSet.iUnion fun J => MeasurableSet.iUnion fun alive =>
    D.measurableSet_maskEvent alive J.val hstart hmono hnonneg hα

/-- A small-circuit inverse partitions the actual shifted retained atom by
the recovered active nomination on its circuit. It pays the clock density
factor once for the physical predecessor, independently of the number of
centers. The source sets supply the active-preservation certificate. -/
theorem insertionSampledAtom_shift_recoveredCircuit_le {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace (Finset ι)]
    [MeasurableSingletonClass (Finset ι)] {sites : Finset Vertex}
    (exterior : Config) (tile : ι → NominationTile) (q : ℝ) (hq : 0 < q ∧ q < 1) (mass : ℝ≥0∞)
    (retained : Finset ι) (old new : sites → Pairing) (w : sites)
    (h : ∀ v, v ≠ w → old v = new v)
    (htile : ∀ j ∈ retained, w.val ∉ (tile j).sites)
    (D : ClockTest ι)
    (center : ι → Point) (hdist : D.distance = fun i j => dist (center i) (center j))
    (hs : D.start ≤ D.time) (hmono : Monotone D.threshold) (hg : 0 ≤ D.threshold D.time) (hα : 0 ≤ D.alpha)
    (circuit : Finset Vertex) (radius diam : ℝ) (fallback : ι)
    (hnear : ∀ j y, D.nomination j = some y → dist (center j) y.toPoint ≤ radius)
    (hdiam : ∀ y ∈ circuit, ∀ z ∈ circuit, dist y.toPoint z.toPoint ≤ diam)
    (source : ι → Set (ι ⊕ ι → ℝ))
    (hsource : ∀ i v, v ∈ source i →
      let outputTest := {D with field := fill sites exterior new}
      let O := outputTest.observe (insertionClockShift i v)
      i ∈ O.active ∧ (∃ x ∈ circuit, D.nomination i = some x) ∧
      ∀ j ∈ O.active, j ≠ i → (∃ y ∈ circuit, D.nomination j = some y) →
        2 * radius + diam ≤ D.threshold D.time * Real.exp (-O.mark i) ∨
        2 * radius + diam ≤ D.threshold D.time * Real.exp (-O.mark j)) :
    Measure.sum (fun i =>
      ((insertionAtomWeight exterior tile q mass retained old D.nomination • clockLaw ι).restrict (source i)).map
        (insertionClockShift i)) ≤
      (finiteEnergy q * (32 : ℝ≥0∞) ^ (4000 : ℕ)) •
        (insertionAtomWeight exterior tile q mass retained new D.nomination • clockLaw ι) := by
  let outputTest := {D with field := fill sites exterior new}
  let recover (v : ι ⊕ ι → ℝ) := shiftCenterFromCircuit D.nomination circuit fallback (outputTest.observe v).active
  have hm : Measurable recover :=
    (measurable_of_finite (shiftCenterFromCircuit D.nomination circuit fallback)).comp
      (insertionActiveMask_measurable outputTest hs hmono hg hα)
  apply insertionSampledAtom_shift_partition_le exterior tile q hq mass retained (fun _ => old) new
    (fun _ => w) (fun _ v hv => h v hv) (fun _ j hj => htile j hj) D.nomination source recover hm
  intro i v hv
  obtain ⟨hi, ⟨x, hx, hix⟩, hsep⟩ := hsource i v hv
  change recover (insertionClockShift i v) = i
  exact insertion_shiftCenter_eq_of_peer_separation outputTest (outputTest.observe (insertionClockShift i v)) center hdist hs
    circuit radius diam fallback i x hi hix hx hnear hdiam hsep

/-- The summed pushed-forward clock law for all translated-coordinate
branches of a single restored physical contact. -/
@[expose] noncomputable def shiftedContactClockLaw {ι : Type*} [Fintype ι] {sites : Finset Vertex}
    (exterior : Config) (tile : ι → NominationTile) (q : ℝ) (mass : ℝ≥0∞)
    (retained : Finset ι) (new : sites → Pairing) (nom : ι → Option Vertex)
    (r : RestoredContact (fill sites exterior new)) (source : ι → Set (ι ⊕ ι → ℝ)) :
    Measure (ι ⊕ ι → ℝ) :=
  Measure.sum fun i =>
    ((insertionAtomWeight exterior tile q mass retained (fun v : sites => r.old v.val) nom • clockLaw ι).restrict
      (source i)).map (insertionClockShift i)

/-- Sum the actual shifted clock laws over the restored physical contacts.
The count is the count of physical contacts only. The translated-coordinate
partition is performed separately on each contact's recovered circuit. -/
theorem shiftedContactClockLaw_sum_le {ι J : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [MeasurableSpace (Finset ι)] [MeasurableSingletonClass (Finset ι)]
    {sites : Finset Vertex} (exterior : Config) (tile : ι → NominationTile) (q : ℝ) (hq : 0 < q ∧ q < 1)
    (mass : ℝ≥0∞) (retained : Finset ι) (new : sites → Pairing) (D : ClockTest ι)
    (center : ι → Point) (hdist : D.distance = fun i j => dist (center i) (center j))
    (hs : D.start ≤ D.time) (hmono : Monotone D.threshold) (hg : 0 ≤ D.threshold D.time) (hα : 0 ≤ D.alpha)
    (radius diam : ℝ) (fallback : ι)
    (hnear : ∀ j y, D.nomination j = some y → dist (center j) y.toPoint ≤ radius)
    (records : Finset J) (contact : J → RestoredContact (fill sites exterior new))
    (K : ℕ) (hcard : records.card ≤ K)
    (circuit : ↥records → Finset Vertex) (source : ↥records → ι → Set (ι ⊕ ι → ℝ))
    (hsite : ∀ a : ↥records, (contact a.val).site ∈ sites)
    (htile : ∀ (a : ↥records) j, j ∈ retained → (contact a.val).site ∉ (tile j).sites)
    (hdiam : ∀ a : ↥records, ∀ y ∈ circuit a, ∀ z ∈ circuit a, dist y.toPoint z.toPoint ≤ diam)
    (hsource : ∀ (a : ↥records) i v, v ∈ source a i →
      let O := ({D with field := fill sites exterior new} : ClockTest ι).observe (insertionClockShift i v)
      i ∈ O.active ∧ (∃ x ∈ circuit a, D.nomination i = some x) ∧
      ∀ j ∈ O.active, j ≠ i → (∃ y ∈ circuit a, D.nomination j = some y) →
        2 * radius + diam ≤ D.threshold D.time * Real.exp (-O.mark i) ∨
        2 * radius + diam ≤ D.threshold D.time * Real.exp (-O.mark j)) :
    (∑ a : ↥records, shiftedContactClockLaw exterior tile q mass retained new D.nomination (contact a.val) (source a)) ≤
      ((K : ℝ≥0∞) * (finiteEnergy q * (32 : ℝ≥0∞) ^ (4000 : ℕ))) •
        (insertionAtomWeight exterior tile q mass retained new D.nomination • clockLaw ι) := by
  classical
  let μ := insertionAtomWeight exterior tile q mass retained new D.nomination • clockLaw ι
  let f := finiteEnergy q * (32 : ℝ≥0∞) ^ (4000 : ℕ)
  have hbranch (a : ↥records) :
      shiftedContactClockLaw exterior tile q mass retained new D.nomination (contact a.val) (source a) ≤ f • μ := by
    let w : sites := ⟨(contact a.val).site, hsite a⟩
    have hag (v : sites) (hv : v ≠ w) : (contact a.val).old v.val = new v := by
      have he := congrFun (contact a.val).completes v.val
      rw [switch_eq_of_ne _ _ _ _ (fun he => hv (Subtype.ext he))] at he
      simpa [fill, v.property] using he
    exact insertionSampledAtom_shift_recoveredCircuit_le exterior tile q hq mass retained
      (fun v : sites => (contact a.val).old v.val) new w hag (htile a) D center hdist hs hmono hg hα
      (circuit a) radius diam fallback hnear (hdiam a) (source a) (hsource a)
  refine Measure.le_iff.mpr fun E hE => ?_
  rw [Measure.finsetSum_apply _ _ E, Measure.smul_apply]
  calc
    _ ≤ ∑ _a : ↥records, (f • μ) E := Finset.sum_le_sum fun a _ => hbranch a E
    _ = (records.card : ℝ≥0∞) * (f * μ E) := by
      simp [Measure.smul_apply, smul_eq_mul, nsmul_eq_mul]
    _ ≤ (K : ℝ≥0∞) * (f * μ E) := mul_le_mul' (Nat.cast_le.mpr hcard) le_rfl
    _ = ((K : ℝ≥0∞) * f) * μ E := (mul_assoc _ _ _).symm

/-- Cleared nominations sum on disjoint recovered clock fibers of the
same physical predecessor. No factor for the number of eligible centers
or for the number of possible restored nominees enters the comparison. -/
theorem insertionSampledAtom_clear_recoveredCenter_le {ι : Type*} [Fintype ι]
    [MeasurableSpace (Option ι)] [MeasurableSingletonClass (Option ι)] {sites : Finset Vertex}
    (exterior : Config) (tile : ι → NominationTile) (q : ℝ) (hq : 0 < q ∧ q < 1) (mass : ℝ≥0∞)
    (retained : Finset ι) (old new : sites → Pairing) (w : sites) (h : ∀ v, v ≠ w → old v = new v)
    (htile : ∀ j ∈ retained, w.val ∉ (tile j).sites) (D : ClockTest ι)
    (center : ι → Point) (hdist : D.distance = fun i j => dist (center i) (center j))
    (hs : D.start ≤ D.time) (radius : ℝ)
    (cleared : Finset retained) (hnom : ∀ i : ↥cleared, D.nomination i.val.val = none)
    (restored : ↥cleared → Finset (Option Vertex))
    (hsub : ∀ i : ↥cleared, restored i ⊆ insert none ((tile i.val.val).sites.image some))
    (hold : ∀ i : ↥cleared, (∑ y ∈ (tile i.val.val).sites,
      (tile i.val.val).siteMass q mass (fill sites exterior old) y) ≤ 1)
    (hnew : ∀ i : ↥cleared, (∑ y ∈ (tile i.val.val).sites,
      (tile i.val.val).siteMass q mass (fill sites exterior new) y) ≤ 1/2)
    (source : ↥cleared → Option Vertex → Set (ι ⊕ ι → ℝ))
    (hsource : ∀ i k v, v ∈ source i k →
      Eligible (fun j => v (.inl j)) D.distance D.threshold (fun j => v (.inr j)) D.start D.time i.val.val ∧
      dist (center i.val.val) w.val.toPoint ≤ radius ∧
      2 * radius ≤ D.threshold D.time * Real.exp (-v (.inr i.val.val))) :
    open Classical in
    Measure.sum (fun i : ↥cleared => ∑ k ∈ restored i,
      (insertionAtomWeight exterior tile q mass retained old (Function.update D.nomination i.val.val k) •
        clockLaw ι).restrict (source i k)) ≤
      (2 * finiteEnergy q) • (insertionAtomWeight exterior tile q mass retained new D.nomination • clockLaw ι) := by
  classical
  let μ := (2 * finiteEnergy q) • (insertionAtomWeight exterior tile q mass retained new D.nomination • clockLaw ι)
  let recover (v : ι ⊕ ι → ℝ) := insertionClearCenter D.time (fun j => v (.inl j)) center w.val.toPoint radius
  let U (i : ↥cleared) := recover ⁻¹' {some i.val.val}
  have hU (i : ↥cleared) : MeasurableSet (U i) :=
    measurable_insertionClearCenter D.time center w.val.toPoint radius (measurableSet_singleton _)
  have hdis : Pairwise (fun i j => Disjoint (U i) (U j)) := by
    intro i j hne
    apply Set.disjoint_left.mpr
    intro v hi hj
    apply hne
    exact Subtype.ext (Subtype.ext (Option.some.inj ((Set.mem_singleton_iff.mp hi).symm.trans
      (Set.mem_singleton_iff.mp hj))))
  have hsourceU (i : ↥cleared) (k : Option Vertex) : source i k ⊆ U i := by
    intro v hv
    obtain ⟨hE, hN, hR⟩ := hsource i k v hv
    let O := D.observe v
    change recover v = some i.val.val
    exact insertionClearCenter_eq_some D O center hdist hs w.val.toPoint radius i.val.val hE hN hR
  have hbranch (i : ↥cleared) :
      (∑ k ∈ restored i, (insertionAtomWeight exterior tile q mass retained old
        (Function.update D.nomination i.val.val k) • clockLaw ι).restrict (source i k)) ≤
        μ.restrict (U i) := by
    refine Measure.le_iff.mpr fun E hE => ?_
    rw [Measure.finsetSum_apply _ _ E, Measure.restrict_apply hE]
    have hbase := insertionSampledAtom_clear_measure_le exterior tile q hq mass retained old new w h htile
      D.nomination i.val (restored i) (hsub i) (hold i) (hnew i) (fun _ => Set.univ)
      (E ∩ U i)
    rw [Measure.finsetSum_apply _ _ _] at hbase
    have he : Function.update D.nomination i.val.val none = D.nomination := by
      rw [← hnom i, Function.update_eq_self]
    rw [he] at hbase
    refine le_trans (Finset.sum_le_sum fun k _ => ?_) hbase
    rw [Measure.restrict_apply hE, Measure.restrict_univ]
    exact measure_mono (Set.inter_subset_inter_right E (hsourceU i k))
  calc
    _ ≤ Measure.sum (fun i => μ.restrict (U i)) := by
      exact Measure.le_iff.mpr fun E hE => by
        simp only [Measure.sum_apply _ hE]
        exact ENNReal.tsum_le_tsum fun i => hbranch i E
    _ = μ.restrict (⋃ i, U i) := (Measure.restrict_iUnion hdis hU).symm
    _ ≤ _ := Measure.restrict_le_self

/-- The cleared branches of one restored physical contact, retaining each
old conditional nominee's weight until the output measure comparison. -/
@[expose] noncomputable def clearedContactClockLaw {ι : Type*} [Fintype ι] {sites : Finset Vertex}
    (exterior : Config) (tile : ι → NominationTile) (q : ℝ) (mass : ℝ≥0∞)
    (retained : Finset ι) (new : sites → Pairing) (nom : ι → Option Vertex)
    (r : RestoredContact (fill sites exterior new)) (cleared : Finset retained)
    (restored : ↥cleared → Finset (Option Vertex)) (source : ↥cleared → Option Vertex → Set (ι ⊕ ι → ℝ)) :
    Measure (ι ⊕ ι → ℝ) := by
  classical
  exact Measure.sum (fun i : ↥cleared => ∑ k ∈ restored i,
    (insertionAtomWeight exterior tile q mass retained (fun v : sites => r.old v.val)
      (Function.update nom i.val.val k) • clockLaw ι).restrict (source i k))

/-- Clearing in all registered predecessors pays only their physical
record count. A predecessor's recovered empty center and all restored
nominees are already accounted for inside its measured clock branches. -/
theorem clearedContactClockLaw_sum_le {ι J : Type*} [Fintype ι]
    [MeasurableSpace (Option ι)] [MeasurableSingletonClass (Option ι)] {sites : Finset Vertex}
    (exterior : Config) (tile : ι → NominationTile) (q : ℝ) (hq : 0 < q ∧ q < 1) (mass : ℝ≥0∞)
    (retained : Finset ι) (new : sites → Pairing) (D : ClockTest ι)
    (center : ι → Point) (hdist : D.distance = fun i j => dist (center i) (center j))
    (hs : D.start ≤ D.time) (radius : ℝ)
    (records : Finset J) (contact : J → RestoredContact (fill sites exterior new))
    (K : ℕ) (hcard : records.card ≤ K)
    (cleared : ↥records → Finset retained)
    (restored : (a : ↥records) → ↥(cleared a) → Finset (Option Vertex))
    (source : (a : ↥records) → ↥(cleared a) → Option Vertex → Set (ι ⊕ ι → ℝ))
    (hsite : ∀ a : ↥records, (contact a.val).site ∈ sites)
    (htile : ∀ (a : ↥records) j, j ∈ retained → (contact a.val).site ∉ (tile j).sites)
    (hnom : ∀ (a : ↥records) (i : ↥(cleared a)), D.nomination i.val.val = none)
    (hsub : ∀ (a : ↥records) (i : ↥(cleared a)), restored a i ⊆ insert none ((tile i.val.val).sites.image some))
    (hold : ∀ (a : ↥records) (i : ↥(cleared a)), (∑ y ∈ (tile i.val.val).sites,
      (tile i.val.val).siteMass q mass (contact a.val).old y) ≤ 1)
    (hnew : ∀ (a : ↥records) (i : ↥(cleared a)), (∑ y ∈ (tile i.val.val).sites,
      (tile i.val.val).siteMass q mass (fill sites exterior new) y) ≤ 1/2)
    (hsource : ∀ a i k v, v ∈ source a i k →
      Eligible (fun j => v (.inl j)) D.distance D.threshold (fun j => v (.inr j)) D.start D.time i.val.val ∧
      dist (center i.val.val) (contact a.val).site.toPoint ≤ radius ∧
      2 * radius ≤ D.threshold D.time * Real.exp (-v (.inr i.val.val))) :
    (∑ a : ↥records, clearedContactClockLaw exterior tile q mass retained new D.nomination (contact a.val)
      (cleared a) (restored a) (source a)) ≤
      ((K : ℝ≥0∞) * (2 * finiteEnergy q)) •
        (insertionAtomWeight exterior tile q mass retained new D.nomination • clockLaw ι) := by
  classical
  let μ := insertionAtomWeight exterior tile q mass retained new D.nomination • clockLaw ι
  let f := 2 * finiteEnergy q
  have hbranch (a : ↥records) :
      clearedContactClockLaw exterior tile q mass retained new D.nomination (contact a.val)
        (cleared a) (restored a) (source a) ≤ f • μ := by
    let w : sites := ⟨(contact a.val).site, hsite a⟩
    let old (v : sites) := (contact a.val).old v.val
    have hag (v : sites) (hv : v ≠ w) : old v = new v := by
      have he := congrFun (contact a.val).completes v.val
      rw [switch_eq_of_ne _ _ _ _ (fun he => hv (Subtype.ext he))] at he
      simpa [old, fill, v.property] using he
    have holdField : fill sites exterior old = (contact a.val).old := by
      funext v
      by_cases hv : v ∈ sites
      · simp [fill, hv, old]
      · have hw : v ≠ (contact a.val).site := fun he => hv (he.symm ▸ hsite a)
        have he := congrFun (contact a.val).completes v
        rw [switch_eq_of_ne _ _ _ _ hw, fill_visible _ _ _ hv] at he
        simpa [fill, hv] using he.symm
    exact insertionSampledAtom_clear_recoveredCenter_le exterior tile q hq mass retained old new w hag
      (htile a) D center hdist hs radius (cleared a) (hnom a) (restored a) (hsub a)
      (fun i => by rw [holdField]; exact hold a i) (hnew a) (source a) (hsource a)
  refine Measure.le_iff.mpr fun E hE => ?_
  rw [Measure.finsetSum_apply _ _ E, Measure.smul_apply]
  calc
    _ ≤ ∑ _a : ↥records, (f • μ) E := Finset.sum_le_sum fun a _ => hbranch a E
    _ = (records.card : ℝ≥0∞) * (f * μ E) := by
      simp [Measure.smul_apply, smul_eq_mul, nsmul_eq_mul]
    _ ≤ (K : ℝ≥0∞) * (f * μ E) := mul_le_mul' (Nat.cast_le.mpr hcard) le_rfl
    _ = ((K : ℝ≥0∞) * f) * μ E := (mul_assoc _ _ _).symm

/-- The no-clearing branch keeps the actual clock coordinates and all
nomination weights. Only the local physical one-site factor is paid. -/
@[expose] noncomputable def unchangedContactClockLaw {ι : Type*} [Fintype ι] {sites : Finset Vertex}
    (exterior : Config) (tile : ι → NominationTile) (q : ℝ) (mass : ℝ≥0∞)
    (retained : Finset ι) (new : sites → Pairing) (nom : ι → Option Vertex)
    (r : RestoredContact (fill sites exterior new)) (source : Set (ι ⊕ ι → ℝ)) :
    Measure (ι ⊕ ι → ℝ) :=
  (insertionAtomWeight exterior tile q mass retained (fun x : sites ↦ r.old x.val) nom •
    clockLaw ι).restrict source

theorem unchangedContactClockLaw_sum_le {ι J : Type*} [Fintype ι] {sites : Finset Vertex}
    (exterior : Config) (tile : ι → NominationTile) (q : ℝ) (hq : 0 < q ∧ q < 1)
    (mass : ℝ≥0∞) (retained : Finset ι) (new : sites → Pairing) (nom : ι → Option Vertex)
    (records : Finset J) (contact : J → RestoredContact (fill sites exterior new))
    (K : ℕ) (hcard : records.card ≤ K) (source : ↥records → Set (ι ⊕ ι → ℝ))
    (hsite : ∀ z : records, (contact z.val).site ∈ sites)
    (htile : ∀ (z : records) i, i ∈ retained → (contact z.val).site ∉ (tile i).sites) :
    (∑ z : records, unchangedContactClockLaw exterior tile q mass retained new nom (contact z.val) (source z)) ≤
      ((K : ℝ≥0∞) * finiteEnergy q) •
        (insertionAtomWeight exterior tile q mass retained new nom • clockLaw ι) := by
  classical
  let μ := insertionAtomWeight exterior tile q mass retained new nom • clockLaw ι
  have hbranch (z : records) :
      unchangedContactClockLaw exterior tile q mass retained new nom (contact z.val) (source z) ≤
        finiteEnergy q • μ := by
    let r := contact z.val
    let w : sites := ⟨r.site,hsite z⟩
    let old (v : sites) := r.old v.val
    have he (v : sites) (hv : v ≠ w) : old v = new v := by
      have hh := congrFun r.completes v.val
      rw [switch_eq_of_ne _ _ _ _ (fun h ↦ hv (Subtype.ext h))] at hh
      simpa [old,fill,v.property] using hh
    refine Measure.restrict_le_self.trans ?_
    rw [smul_smul]
    refine Measure.le_iff.mpr fun E _ ↦ ?_
    rw [Measure.smul_apply,Measure.smul_apply]
    exact mul_le_mul' (insertionAtomWeight_switch_le exterior tile q hq mass retained
      old new w he (htile z) nom) le_rfl
  refine Measure.le_iff.mpr fun E hE ↦ ?_
  rw [Measure.finsetSum_apply _ _ E,Measure.smul_apply]
  calc
    _ ≤ ∑ _z : records, (finiteEnergy q • μ) E := Finset.sum_le_sum fun z _ ↦ hbranch z E
    _ = (records.card : ℝ≥0∞) * (finiteEnergy q * μ E) := by
      simp [Measure.smul_apply,smul_eq_mul,nsmul_eq_mul]
    _ ≤ (K : ℝ≥0∞) * (finiteEnergy q * μ E) := mul_le_mul' (Nat.cast_le.mpr hcard) le_rfl
    _ = _ := (mul_assoc _ _ _).symm

end Lorentz.Transport
