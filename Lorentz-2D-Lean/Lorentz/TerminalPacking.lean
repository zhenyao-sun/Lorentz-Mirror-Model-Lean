module

public import Lorentz.RouteSplice

@[expose] public section

namespace Lorentz.Surgery

open Function

theorem CutStub.iterate_tail_inside {inside : Finset Vertex} (a : CutStub inside)
    (ω : Config) (n : ℕ) (hn : 0 < n) (hn' : n ≤ a.exitIndex ω) :
    ((successor ω)^[n] a.dart).tail ∈ inside := by
  cases n with
  | zero => omega
  | succ n =>
    rw [iterate_succ_apply', successor_tail]
    exact a.head_before_exitIndex ω (by omega)

theorem eq_cutTrace_of_follows_exit {inside : Finset Vertex} (a : CutStub inside) (ω : Config)
    (l : List Dart) (hfirst : l.head? = some a.dart) (hf : TraceSegment.follows ω l)
    (hinside : ∀ i (hi : i + 1 < l.length), (l[i]'(by omega)).head ∈ inside)
    (hexit : ∃ e ∈ l.getLast?, e.head ∉ inside) :
    l = a.trace ω := by
  have hp := isPrefix_cutTrace a ω l hfirst hf hinside
  apply hp.eq_of_length_le
  by_contra! hlen
  obtain ⟨e, he, hout⟩ := hexit
  have hn : l.length ≠ 0 := by
    intro hz
    have hl := List.length_eq_zero_iff.mp hz
    simp [hl] at he
  have hi : l.length - 1 < l.length := by omega
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hi, Option.mem_def,
    Option.some.injEq] at he
  have hx := follows_getElem_iterate ω a.dart l hfirst hf (l.length - 1) hi
  rw [← he, hx] at hout
  rw [CutStub.trace_length] at hlen
  exact hout (a.head_before_exitIndex ω (by omega))

/-- The outward dart, reversed, is a second inward stub for the same
terminal path. -/
noncomputable def reverseStub {inside : Finset Vertex} (a : CutStub inside) (ω : Config) :
    CutStub inside where
  dart := ((successor ω)^[a.exitIndex ω] a.dart).reverse
  head_inside := by
    rw [Dart.head_reverse]
    exact CutStub.iterate_tail_inside a ω _ (a.exitIndex_pos ω) le_rfl
  tail_outside := a.head_exitIndex ω

theorem follows_reverse (ω : Config) (l : List Dart) (h : TraceSegment.follows ω l) :
    TraceSegment.follows ω (l.reverse.map Dart.reverse) := by
  change (l.reverse.map Dart.reverse).IsChain _
  rw [List.isChain_map, List.isChain_reverse]
  apply h.imp
  intro a b hab
  subst b
  rw [reverse_successor, Equiv.apply_symm_apply]

theorem reverseStub_trace {inside : Finset Vertex} (a : CutStub inside) (ω : Config) :
    (reverseStub a ω).trace ω = (a.trace ω).reverse.map Dart.reverse := by
  symm
  apply eq_cutTrace_of_follows_exit
  · rw [List.head?_map, List.head?_reverse, List.getLast?_eq_getElem?, CutStub.trace_length,
      Nat.add_sub_cancel, List.getElem?_eq_getElem (by simp), a.trace_getElem]
    rfl
  · exact follows_reverse ω _ (a.trace_follows ω)
  · intro i hi
    have hli : i < (a.trace ω).reverse.length := by simpa using Nat.lt_of_succ_lt hi
    have hlt : i < a.exitIndex ω := by simpa using hi
    rw [List.getElem_map, List.getElem_reverse hli, Dart.head_reverse, a.trace_getElem,
      CutStub.trace_length, Nat.add_sub_cancel]
    exact CutStub.iterate_tail_inside a ω _ (Nat.sub_pos_of_lt hlt) (Nat.sub_le _ _)
  · refine ⟨a.dart.reverse, ?_, by rw [Dart.head_reverse]; exact a.tail_outside⟩
    have h0 : 0 < (a.trace ω).length := by simp
    rw [List.getLast?_map, List.getLast?_reverse, List.head?_eq_getElem?, List.getElem?_eq_getElem h0,
      a.trace_getElem, Function.iterate_zero_apply]
    simp

/-- An oriented dart in two terminal traces determines the same inward
stub. The proof cancels the shorter elapsed time and checks that the
longer trace could not have entered from outside at a positive index. -/
theorem eq_stub_of_shared_dart {inside : Finset Vertex} (ω : Config) (a b : CutStub inside)
    (d : Dart) (ha : d ∈ a.trace ω) (hb : d ∈ b.trace ω) : a = b := by
  obtain ⟨i, hi, hei⟩ := List.getElem_of_mem ha
  obtain ⟨j, hj, hej⟩ := List.getElem_of_mem hb
  rw [a.trace_getElem] at hei
  rw [b.trace_getElem] at hej
  have hind :
      ∀ (u v : CutStub inside) (m n : ℕ), m ≤ n → n ≤ v.exitIndex ω →
        (successor ω)^[m] u.dart = (successor ω)^[n] v.dart → u = v := by
    intro u v m n hmn hn he
    have hm : u.dart = (successor ω)^[n - m] v.dart := by
      apply ((successor ω).injective.iterate m)
      rwa [← iterate_add_apply, Nat.add_sub_of_le hmn]
    by_cases h : 0 < n - m
    · exact (u.tail_outside (hm ▸ CutStub.iterate_tail_inside v ω _ h (by omega))).elim
    · have heq : n - m = 0 := by omega
      rw [heq, iterate_zero_apply] at hm
      cases u
      cases v
      cases hm
      rfl
  by_cases hij : i ≤ j
  · exact hind a b i j hij (by simpa using hj) (hei.trans hej.symm)
  · exact (hind b a j i (by omega) (by simpa using hi) (hej.trans hei.symm)).symm

/-- Overlap of undirected bond supports identifies the same path up to
orientation. In particular, two selected forward traces with no reversal
pair have disjoint supports. -/
theorem eq_or_reverse_of_shared_bond {inside : Finset Vertex} (ω : Config)
    (a b : CutStub inside) (d e : Dart) (hd : d ∈ a.trace ω) (he : e ∈ b.trace ω)
    (hb : d.bond = e.bond) : a = b ∨ a = reverseStub b ω := by
  rcases (Dart.bond_eq_iff _ _).mp hb with hs | hr
  · exact Or.inl (eq_stub_of_shared_dart ω a b e (hs ▸ hd) he)
  · apply Or.inr
    apply eq_stub_of_shared_dart ω a (reverseStub b ω) d hd
    rw [reverseStub_trace]
    exact List.mem_map.mpr ⟨e, List.mem_reverse.mpr he, hr.symm⟩

theorem terminalSupports_disjoint {inside : Finset Vertex} (ω : Config)
    (a b : CutStub inside) (hne : a ≠ b) (hnrev : a ≠ reverseStub b ω) :
    Disjoint (TraceSegment.support (a.trace ω)) (TraceSegment.support (b.trace ω)) := by
  rw [Finset.disjoint_left]
  intro bond ha hb
  simp only [TraceSegment.support, List.mem_toFinset, List.mem_map] at ha hb
  obtain ⟨d, hd, he⟩ := ha
  obtain ⟨f, hf, he'⟩ := hb
  exact (eq_or_reverse_of_shared_bond ω a b d f hd hf (he.trans he'.symm)).elim hne hnrev

/-- Count terminal paths via disjoint subintervals inside a specified packing
window. Choose one orientation per physical path. Each assigned interval
need only use darts of the corresponding terminal trace. -/
theorem terminal_count_le_packing {inside : Finset Vertex} (ω : Config)
    (starts : Finset (CutStub inside)) (piece : CutStub inside → List Dart)
    (vertices : Finset Vertex) (region : Set Point) (span : ℝ)
    (hunique : ∀ a ∈ starts, ∀ b ∈ starts, a ≠ b → a ≠ reverseStub b ω)
    (hsub : ∀ a ∈ starts, ∀ d ∈ piece a, d ∈ a.trace ω)
    (hwindow : ∀ a ∈ starts, ∀ d ∈ piece a, d ∈ windowDarts vertices)
    (hadm : ∀ a ∈ starts, TraceSegment.admissible ω region span (piece a)) :
    starts.card ≤ packingNumber ω vertices region span := by
  classical
  let support (a : CutStub inside) := TraceSegment.support (piece a)
  have hsmall : ∀ a ∈ starts, support a ⊆ TraceSegment.support (a.trace ω) := by
    intro a ha bond hb
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hb)
    exact List.mem_toFinset.mpr (List.mem_map_of_mem (hsub a ha d hd))
  have hdjoint : ∀ a ∈ starts, ∀ b ∈ starts, a ≠ b → Disjoint (support a) (support b) :=
    fun a ha b hb hab ↦ (terminalSupports_disjoint ω a b hab (hunique a ha b hb hab)).mono
      (hsmall a ha) (hsmall b hb)
  have hne : ∀ a ∈ starts, (support a).Nonempty := by
    intro a ha
    obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil (piece a) (hadm a ha).1
    exact ⟨d.bond, List.mem_toFinset.mpr (List.mem_map_of_mem hd)⟩
  have hinj : (↑starts : Set (CutStub inside)).InjOn support := by
    intro a ha b hb he
    by_contra hab
    obtain ⟨bond, hm⟩ := hne a ha
    exact Finset.disjoint_left.mp (hdjoint a ha b hb hab) hm (he ▸ hm)
  have hf : PackingFamily ω vertices region span (starts.image support) := by
    refine ⟨?_, ?_⟩
    · intro sa hsa sb hsb hne
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hsa
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hsb
      exact hdjoint a ha b hb (fun he ↦ hne (congrArg support he))
    · intro s hs
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hs
      exact ⟨piece a, hwindow a ha, hadm a ha, rfl⟩
  rw [← Finset.card_image_of_injOn hinj]
  exact hf.card_le_packingNumber

theorem reverseStub_support {inside : Finset Vertex} (a : CutStub inside) (ω : Config) :
    TraceSegment.support ((reverseStub a ω).trace ω) = TraceSegment.support (a.trace ω) := by
  rw [reverseStub_trace]
  simp [TraceSegment.support, List.map_map, Function.comp_def]

/-- Oriented terminal counts charge each physical path at most twice. One
admissible assigned interval per path gives the unoriented packing bound. -/
theorem oriented_terminal_count_le_two_mul_packing {inside : Finset Vertex} (ω : Config)
    (starts : Finset (CutStub inside)) (piece : CutStub inside → List Dart)
    (vertices : Finset Vertex) (region : Set Point) (span : ℝ)
    (hsub : ∀ a ∈ starts, ∀ d ∈ piece a, d ∈ a.trace ω)
    (hwindow : ∀ a ∈ starts, ∀ d ∈ piece a, d ∈ windowDarts vertices)
    (hadm : ∀ a ∈ starts, TraceSegment.admissible ω region span (piece a)) :
    starts.card ≤ 2 * packingNumber ω vertices region span := by
  classical
  let support (a : CutStub inside) := TraceSegment.support (a.trace ω)
  let groups := starts.image support
  have hrep : ∀ s : groups, ∃ a ∈ starts, support a = s.val :=
    fun s ↦ Finset.mem_image.mp s.property
  choose rep hrep_mem hrep_eq using hrep
  have hrep_inj : Function.Injective rep := by
    intro s t he
    exact Subtype.ext ((hrep_eq s).symm.trans ((congrArg support he).trans (hrep_eq t)))
  let chosen := groups.attach.image rep
  have hmem : ∀ a ∈ chosen, a ∈ starts := by
    intro a ha
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp ha
    exact hrep_mem s
  have hchosen : chosen.card = groups.card := by
    rw [show chosen = groups.attach.image rep from rfl, Finset.card_image_of_injective _ hrep_inj,
      Finset.card_attach]
  have hchoose : groups.card ≤ packingNumber ω vertices region span := by
    rw [← hchosen]
    refine terminal_count_le_packing ω chosen piece vertices region span ?_ ?_ ?_ ?_
    · intro a ha b hb hab hrev
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hb
      have he : support (rep s) = support (rep t) := by
        rw [hrev]
        exact reverseStub_support (rep t) ω
      have hst : s = t := Subtype.ext ((hrep_eq s).symm.trans (he.trans (hrep_eq t)))
      exact hab (congrArg rep hst)
    · exact fun a ha ↦ hsub a (hmem a ha)
    · exact fun a ha ↦ hwindow a (hmem a ha)
    · exact fun a ha ↦ hadm a (hmem a ha)
  have hfiber : ∀ s ∈ groups, (starts.filter fun a ↦ support a = s).card ≤ 2 := by
    intro s hs
    let r := rep ⟨s, hs⟩
    refine (Finset.card_le_card (t := {r, reverseStub r ω}) ?_).trans
      (Finset.card_insert_le _ _ |>.trans (by simp))
    intro a ha
    obtain ⟨_, hs'⟩ := Finset.mem_filter.mp ha
    have he : support a = support r := hs'.trans (hrep_eq ⟨s, hs⟩).symm
    have htracePos : (r.trace ω).length ≠ 0 := by simp
    obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil (r.trace ω) (fun he ↦ htracePos (by simp [he]))
    have hbond : d.bond ∈ support r :=
      List.mem_toFinset.mpr (List.mem_map_of_mem hd)
    rw [← he] at hbond
    obtain ⟨e, he, heb⟩ := List.mem_map.mp (List.mem_toFinset.mp hbond)
    exact Finset.mem_insert.mpr ((eq_or_reverse_of_shared_bond ω a r e d he hd heb).imp_right
      fun h ↦ Finset.mem_singleton.mpr h)
  calc
    starts.card = ∑ s ∈ groups, (starts.filter fun a ↦ support a = s).card := by
      exact Finset.card_eq_sum_card_fiberwise (fun _ ↦ Finset.mem_image_of_mem support)
    _ ≤ ∑ _ ∈ groups, 2 := Finset.sum_le_sum hfiber
    _ = groups.card * 2 := by simp
    _ ≤ _ := by omega

theorem terminal_head?_eq {inside : Finset Vertex} (a : CutStub inside) (ω : Config) :
    (a.trace ω).head? = some a.dart := by
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by simp), a.trace_getElem,
    iterate_zero_apply]

theorem terminal_last_head_outside {inside : Finset Vertex} (a : CutStub inside) (ω : Config) :
    ∃ d ∈ (a.trace ω).getLast?, d.head ∉ inside := by
  refine ⟨(successor ω)^[a.exitIndex ω] a.dart, ?_, a.head_exitIndex ω⟩
  rw [List.getLast?_eq_getElem?, CutStub.trace_length, Nat.add_sub_cancel,
    List.getElem?_eq_getElem (by simp), a.trace_getElem]
  simp

theorem terminal_dropLast_head_inside {inside : Finset Vertex} (a : CutStub inside) (ω : Config)
    {d : Dart} (hd : d ∈ (a.trace ω).dropLast) : d.head ∈ inside := by
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hd
  rw [List.getElem_dropLast, a.trace_getElem] at he
  rw [← he]
  exact a.head_before_exitIndex ω (by simpa using hi)

/-- A selected first meeting with a bond-disjoint terminal path yields
the stated terminal crossing after a concrete switch. Both pieces are
taken from the original terminal traces. The absence of extra visits to
the switch is deduced from physical bond simplicity and disjointness. -/
theorem terminal_trace_after_cross_switch {inside : Finset Vertex}
    (left right : CutStub inside) (ω : Config)
    (a b : Dart) (pre post leftRest rightBefore : List Dart)
    (hl : left.trace ω = pre ++ a :: (successor ω a) :: leftRest)
    (hr : right.trace ω = rightBefore ++ b :: (successor ω b) :: post)
    (hh : a.head = b.head)
    (hdis : Disjoint (TraceSegment.support (left.trace ω)) (TraceSegment.support (right.trace ω))) :
    let p := crossPairing (ω a.head) a.direction.opposite b.direction.opposite
    left.trace (switch ω a.head p) = pre ++ a :: (successor ω b) :: post := by
  let L := left.trace ω
  let R := right.trace ω
  have ha : a ∈ L := by simp [L, hl]
  have ha' : successor ω a ∈ L := by simp [L, hl]
  have hb : b ∈ R := by simp [R, hr]
  have hb' : successor ω b ∈ R := by simp [R, hr]
  have hdL := left.trace_bond_nodup ω
  have hdR := right.trace_bond_nodup ω
  obtain ⟨hne, hsep⟩ := contact_port_hypotheses_of_disjoint ω L R a b ha ha' hb hh hdis
  let p := crossPairing (ω a.head) a.direction.opposite b.direction.opposite
  have hm : p.mate a.direction.opposite = (successor ω b).direction := by
    change p.mate a.direction.opposite = (ω b.head).mate b.direction.opposite
    rw [← hh]
    exact (crossPairing_mates (ω a.head) _ _ hne hsep).1
  have hlpre : TraceSegment.follows ω (pre ++ [a]) :=
    (List.isChain_append_cons_cons.mp (hl ▸ left.trace_follows ω)).1
  have hrpost : TraceSegment.follows ω ((successor ω b) :: post) :=
    (List.isChain_append_cons_cons.mp (hr ▸ right.trace_follows ω)).2.2
  have havpre : ∀ d ∈ (pre ++ [a]).dropLast, d.head ≠ a.head := by
    rw [List.dropLast_concat]
    intro d hd hdh
    have he := contact_unique_left_arrival ω L R a b d ha ha' hb hb'
      (by simp [L, hl, hd]) hh hdh hdL hdis
    rw [hl, List.map_append, List.nodup_append] at hdL
    exact hdL.2.2 (Dart.bond d) (List.mem_map_of_mem hd) (Dart.bond a)
      (by simp) (congrArg Dart.bond he)
  have havpost : ∀ d ∈ ((successor ω b) :: post).dropLast, d.head ≠ a.head := by
    intro d hd hdh
    have hd' : d ∈ (successor ω b) :: post := List.mem_of_mem_dropLast hd
    have he := contact_unique_left_arrival ω R L b a d hb hb' ha ha'
      (by simp [R, hr, hd']) hh.symm (hdh.trans hh) hdR hdis.symm
    rw [hr, List.map_append, List.nodup_append, List.map_cons, List.nodup_cons] at hdR
    exact hdR.2.1.1 (congrArg Dart.bond he ▸ List.mem_map_of_mem hd')
  have hf := follows_splice ω p pre post a (successor ω b) hlpre hrpost havpre havpost
    ((successor_tail ω b).trans hh.symm) hm
  have hstart : (pre ++ a :: (successor ω b) :: post).head? = some left.dart := by
    have h := terminal_head?_eq left ω
    rw [hl] at h
    simpa [List.head?_append] using h
  have hdrop : ∀ d ∈ (pre ++ a :: (successor ω b) :: post).dropLast, d.head ∈ inside := by
    intro d hd
    have hdpart : d ∈ pre ++ [a] ∨ d ∈ ((successor ω b) :: post).dropLast := by
      simpa [List.dropLast_append_cons, List.mem_cons, or_assoc] using hd
    rcases hdpart with hd' | hd'
    · apply terminal_dropLast_head_inside left ω
      rw [hl, show pre ++ a :: successor ω a :: leftRest =
        (pre ++ [a]) ++ successor ω a :: leftRest by simp, List.dropLast_append_cons]
      exact List.mem_append_left _ hd'
    · apply terminal_dropLast_head_inside right ω
      rw [hr, show rightBefore ++ b :: successor ω b :: post =
        (rightBefore ++ [b]) ++ successor ω b :: post by simp, List.dropLast_append_cons]
      exact List.mem_append_right _ hd'
  have hend : ∃ d ∈ (pre ++ a :: (successor ω b) :: post).getLast?, d.head ∉ inside := by
    obtain ⟨d, hd, hout⟩ := terminal_last_head_outside right ω
    refine ⟨d, ?_, hout⟩
    rw [hr] at hd
    simpa only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_cons_cons] using hd
  change left.trace (switch ω a.head p) = _
  symm
  refine eq_cutTrace_of_follows_exit left _ _ hstart hf ?_ hend
  intro i hi
  apply hdrop
  have hdi : i < (pre ++ a :: (successor ω b) :: post).dropLast.length := by
    simp only [List.length_dropLast]
    omega
  simpa only [List.getElem_dropLast] using
    (List.getElem_mem (l := (pre ++ a :: (successor ω b) :: post).dropLast) hdi)

/-- A closed followed list that is geometrically confined to the cut
gives confinement of every later occurrence of every dart in the list. -/
theorem closed_followed_head_inside {inside : Finset Vertex} (ω : Config)
    (first : Dart) (rest : List Dart)
    (hf : TraceSegment.follows ω ((first :: rest) ++ [first]))
    (hbox : ∀ d ∈ first :: rest, d.head ∈ inside)
    {d : Dart} (hd : d ∈ first :: rest) (n : ℕ) :
    ((successor ω)^[n] d).head ∈ inside := by
  have hget := follows_getElem_iterate ω first _ (by simp : ((first :: rest) ++ [first]).head? = some first) hf
  let m := (first :: rest).length
  have hpos : 0 < m := by simp [m]
  have hperiod : IsPeriodicPt (successor ω) m first := by
    have h := hget m (by simp [m])
    rw [List.getElem_append_right (by rfl)] at h
    change (successor ω)^[m] first = first
    simpa [m] using h.symm
  obtain ⟨j, hj, he⟩ := List.getElem_of_mem hd
  have he' := hget j (lt_of_lt_of_le hj (by simp))
  rw [List.getElem_append_left hj, he] at he'
  have hmod : (n + j) % m < (first :: rest).length := Nat.mod_lt _ hpos
  have hpiece := hget ((n + j) % m) (lt_of_lt_of_le hmod (by simp))
  rw [List.getElem_append_left hmod, hperiod.iterate_mod_apply] at hpiece
  rw [he', ← iterate_add_apply, ← hpiece]
  exact hbox _ (List.getElem_mem hmod)

/-- A tag on a closed walk inside the cut cannot also be on a terminal path.
Both orientations are handled by reversing the closed list. -/
theorem closed_inside_excludes_terminal_tag {inside : Finset Vertex}
    (ω : Config) (first tag : Dart) (rest : List Dart)
    (hf : TraceSegment.follows ω ((first :: rest) ++ [first]))
    (hbox : ∀ d ∈ first :: rest, d.head ∈ inside ∧ d.tail ∈ inside)
    (htag : ∃ d ∈ first :: rest, d.bond = tag.bond) :
    ¬ ∃ a : CutStub inside, ∃ b ∈ a.trace ω, b.bond = tag.bond := by
  rintro ⟨a, b, hb, heb⟩
  obtain ⟨d, hd, hed⟩ := htag
  have hinsideAll : ∀ n, ((successor ω)^[n] b).head ∈ inside := by
    rcases (Dart.bond_eq_iff b d).mp (heb.trans hed.symm) with heq | hrev
    · subst b
      exact closed_followed_head_inside ω first rest hf (fun a ha ↦ (hbox a ha).1) hd
    · subst b
      have hfRev : TraceSegment.follows ω
          ((first.reverse :: rest.reverse.map Dart.reverse) ++ [first.reverse]) := by
        simpa [List.reverse_append, List.reverse_cons, List.map_append, List.append_assoc] using
          follows_reverse ω _ hf
      have hRev : ∀ z ∈ first.reverse :: rest.reverse.map Dart.reverse, z.head ∈ inside := by
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · rw [Dart.head_reverse]; exact (hbox first (by simp)).2
        · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hz
          rw [Dart.head_reverse]
          exact (hbox c (by simp [List.mem_reverse.mp hc])).2
      have hdRev : d.reverse ∈ first.reverse :: rest.reverse.map Dart.reverse := by
        rcases List.mem_cons.mp hd with rfl | hd
        · simp
        · exact List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_reverse.mpr hd))
      exact closed_followed_head_inside ω first.reverse _ hfRev hRev hdRev
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hb
  have hile : i ≤ a.exitIndex ω := by simpa using hi
  rw [a.trace_getElem] at he
  have hlast := hinsideAll (a.exitIndex ω - i)
  rw [← he, ← iterate_add_apply, Nat.sub_add_cancel hile] at hlast
  exact a.head_exitIndex ω hlast

/-- If both switch sites lie outside the middle box, every rooted
terminal witness in that box survives the two changes. -/
theorem middle_terminal_tag_preserved {inside : Finset Vertex}
    (ω : Config) (x y : Vertex) (p q : Pairing) (tag : Dart)
    (hx : x ∉ inside) (hy : y ∉ inside)
    (h : ∃ a : CutStub inside, ∃ b ∈ a.trace ω, b.bond = tag.bond) :
    ∃ a : CutStub inside, ∃ b ∈ a.trace (switch (switch ω x p) y q), b.bond = tag.bond := by
  obtain ⟨a, b, hb, he⟩ := h
  refine ⟨a, b, ?_, he⟩
  rw [a.trace_eq_of_agree (ω' := ω)]
  · exact hb
  · intro v hv
    have hvy : v ≠ y := fun he ↦ hy (he ▸ hv)
    have hvx : v ≠ x := fun he ↦ hx (he ▸ hv)
    rw [switch_eq_of_ne _ _ _ _ hvy, switch_eq_of_ne _ _ _ _ hvx]

/-- The rooted surgery certificate gives all three ingredients needed in
the loss inequality: the old field is recoverable from its leftover record,
the middle-box terminal event survives, and the outer-box terminal event
fails because the witnessed closed walk stays inside the outer box. -/
theorem rooted_record_valid {middle outer : Finset Vertex}
    (record : TwoSwitchRecord outer) (old output : Config) (first tag : Dart) (rest : List Dart)
    (cert : TwoSwitchCertificate record old output (cycleSites output tag) (some tag))
    (hx : cert.firstArrival.site ∉ middle) (hy : cert.secondArrival.site ∉ middle)
    (hmiddle : ∃ s : CutStub middle, ∃ d ∈ s.trace old, d.bond = tag.bond)
    (hclosed : TraceSegment.follows output ((first :: rest) ++ [first]))
    (hbox : ∀ d ∈ first :: rest, d.head ∈ outer ∧ d.tail ∈ outer)
    (htag : ∃ d ∈ first :: rest, d.bond = tag.bond) :
    old ∈ record.rootedCandidates output tag ∧
      (∃ s : CutStub middle, ∃ d ∈ s.trace output, d.bond = tag.bond) ∧
      ¬ ∃ s : CutStub outer, ∃ d ∈ s.trace output, d.bond = tag.bond := by
  refine ⟨cert.mem_candidates, ?_, closed_inside_excludes_terminal_tag output first tag rest
    hclosed hbox htag⟩
  obtain ⟨s, d, hd, htag⟩ := hmiddle
  refine ⟨s, d, ?_, htag⟩
  have he : s.trace old = s.trace output := s.trace_eq_of_agree fun v hv ↦
    cert.agree_off_sites (fun he ↦ hx (he ▸ hv)) (fun he ↦ hy (he ▸ hv))
  exact he ▸ hd

end Lorentz.Surgery
