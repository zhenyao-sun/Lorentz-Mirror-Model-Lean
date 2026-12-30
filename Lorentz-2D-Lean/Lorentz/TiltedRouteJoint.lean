module

public import Lorentz.TiltedCrossings
public import Lorentz.RouteJoint
public import Lorentz.SeedTemplates

@[expose] public section

namespace Lorentz.Geometry

open Lorentz.Surgery
open unitInterval
open scoped ENNReal BigOperators

/-- The real coordinate frame of a tilted seed. -/
noncomputable def seedCoordinateFrame (a : SeedData) : C(Point, ℂ) where
  toFun p := ⟨seedLong a p, seedShort a p⟩
  continuous_toFun := by
    have h : Continuous (fun p : Point ↦ (seedLong a p, seedShort a p)) := by
      unfold seedLong seedShort
      fun_prop
    exact Complex.equivRealProdCLM.symm.continuous.comp h

theorem seedCoordinateFrame_injective (a : SeedData) (hunit : a.1.1^2 + a.1.2^2 = 1) :
    Function.Injective (seedCoordinateFrame a) := by
  intro p q h
  have hx : seedLong a p = seedLong a q := congrArg Complex.re h
  have hy : seedShort a p = seedShort a q := congrArg Complex.im h
  unfold seedLong at hx
  unfold seedShort at hy
  apply Prod.ext
  · linear_combination a.1.1 * hx - a.1.2 * hy - (p.1 - q.1) * hunit
  · linear_combination a.1.2 * hx + a.1.1 * hy - (p.2 - q.2) * hunit

/-- Tilted bracketing of two actual cut terminal paths implies that the
chronological erasure of the first has an interior contact with the second. -/
theorem tilted_strip_firstContact {inside : Finset Vertex} (left right : CutStub inside)
    (ω : Config) (leftLast rightLast : Dart)
    (hlast : (left.trace ω).getLast? = some leftLast)
    (hrlast : (right.trace ω).getLast? = some rightLast)
    (frame : C(Point, ℂ)) (hinj : Function.Injective frame)
    (hX : ∀ d ∈ right.trace ω, ∀ t : I,
      (frame left.dart.tail.toPoint).re < (frame (d.point t)).re ∧
      (frame (d.point t)).re < (frame leftLast.head.toPoint).re)
    (hY : ∀ d ∈ left.trace ω, ∀ t : I,
      (frame right.dart.tail.toPoint).im ≤ (frame (d.point t)).im ∧
      (frame (d.point t)).im ≤ (frame rightLast.head.toPoint).im) :
    ∃ base : Arrival,
      contactWith (terminalSites right ω) (indexedArrivals (left.trace ω).dropLast) = some base := by
  let L := (eraseCutTrace left ω).map Arrival.dart ++ [leftLast]
  have hl : EdgeWalk left.dart.tail L leftLast.head :=
    CutStub.erasedCutTrace_edgeWalk left ω leftLast hlast
  have hR := edgeWalk_of_followed (right.trace_follows ω) (terminal_head?_eq right ω) hrlast
  have hsub : L.Sublist (left.trace ω) := CutStub.erasedCutTrace_append_sublist left ω leftLast hlast
  obtain ⟨a, ha, b, hb, w, hla, hra⟩ := tilted_strip_walks_meet hl hR
    (by simp [L]) (by intro h; simp [h] at hrlast) frame hinj
    (fun d hd t ↦ ⟨(hX d hd t).1.le, (hX d hd t).2.le⟩)
    (fun d hd t ↦ hY d (hsub.subset hd) t)
  have hspan : (frame left.dart.tail.toPoint).re < (frame w.toPoint).re ∧
      (frame w.toPoint).re < (frame leftLast.head.toPoint).re := by
    rcases hra with h | h
    · simpa [Dart.point, h] using hX b hb 0
    · simpa [Dart.point, h] using hX b hb 1
  have hnotStart : w ≠ left.dart.tail := fun he ↦ (by simp [he] at hspan)
  have hnotLast : w ≠ leftLast.head := fun he ↦ (by simp [he] at hspan)
  obtain ⟨d, hd, hdh⟩ := hl.incident_head hnotStart ⟨a, ha, hla⟩
  change d ∈ (eraseCutTrace left ω).map Arrival.dart ++ [leftLast] at hd
  have hd' : d ∈ (eraseCutTrace left ω).map Arrival.dart := by
    rcases List.mem_append.mp hd with hm | hm
    · exact hm
    · exact (hnotLast ((List.mem_singleton.mp hm ▸ hdh).symm)).elim
  obtain ⟨base, hbase, he⟩ := List.mem_map.mp hd'
  have hsite : base.site = w := (congrArg Dart.head he).trans hdh
  have hinside : w ∈ inside := hsite ▸
    terminal_dropLast_head_inside left ω (arrivals_mem_dart ((eraseCutTrace_sublist left ω).subset hbase))
  have hhit : base.site ∈ terminalSites right ω :=
    hsite ▸ terminalSites_of_incident right ω hinside ⟨b, hb, hra⟩
  unfold contactWith
  cases hh : firstContact (fun x ↦ decide (x ∈ terminalSites right ω))
      (erase Arrival.site (indexedArrivals (left.trace ω).dropLast)) with
  | none =>
    have hn := List.find?_eq_none.mp hh base hbase
    simp [hhit] at hn
  | some hit => exact ⟨hit, rfl⟩

/-- A tilted transverse joint produces the two genuine terminal paths in the
common cut. The leftover start and continuing start give a two-field inverse. -/
theorem tilted_strip_terminal_switch_preserves_disjoint {inside : Finset Vertex}
    (left right : CutStub inside) (ω : Config) (leftLast rightLast : Dart)
    (hlast : (left.trace ω).getLast? = some leftLast)
    (hrlast : (right.trace ω).getLast? = some rightLast)
    (frame : C(Point, ℂ)) (hinj : Function.Injective frame)
    (hX : ∀ d ∈ right.trace ω, ∀ t : I,
      (frame left.dart.tail.toPoint).re < (frame (d.point t)).re ∧
      (frame (d.point t)).re < (frame leftLast.head.toPoint).re)
    (hY : ∀ d ∈ left.trace ω, ∀ t : I,
      (frame right.dart.tail.toPoint).im ≤ (frame (d.point t)).im ∧
      (frame (d.point t)).im ≤ (frame rightLast.head.toPoint).im)
    (hdis : Disjoint (TraceSegment.support (left.trace ω)) (TraceSegment.support (right.trace ω))) :
    ∃ x ∈ inside, ∃ pairing : Pairing, pairing ≠ ω x ∧
      let out := switch ω x pairing
      (left.trace out).getLast? = some rightLast ∧ (right.trace out).getLast? = some leftLast ∧
      (∀ d ∈ left.trace out, d ∈ left.trace ω ∨ d ∈ right.trace ω) ∧
      (∀ d ∈ right.trace out, d ∈ left.trace ω ∨ d ∈ right.trace ω) ∧
      ω ∈ oneSwitchCandidates left out (terminalSites right out) ∧
      (∀ extra : CutStub inside,
        Disjoint (TraceSegment.support (extra.trace ω)) (TraceSegment.support (left.trace ω)) →
        Disjoint (TraceSegment.support (extra.trace ω)) (TraceSegment.support (right.trace ω)) →
        extra.trace out = extra.trace ω) := by
  obtain ⟨base, hfirst⟩ := tilted_strip_firstContact left right ω leftLast rightLast
    hlast hrlast frame hinj hX hY
  obtain ⟨b, pre, post, before, rest, hmeeting, hLeft, hRight, hp, hLeftOut, hRightOut, hinv⟩ :=
    firstContact_terminal_switch_with_inverse left right ω base hfirst hdis
  have hkeep : base ∈ eraseCutTrace left ω := List.mem_of_find?_eq_some hfirst
  have hmem := arrivals_mem_dart ((eraseCutTrace_sublist left ω).subset hkeep)
  refine ⟨base.site, terminal_dropLast_head_inside left ω hmem, _, hp, ?_, ?_, ?_, ?_, hinv, ?_⟩
  · rw [hLeftOut]
    rw [hRight] at hrlast
    simpa only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_cons_cons] using hrlast
  · rw [hRightOut]
    rw [hLeft] at hlast
    simpa only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_cons_cons] using hlast
  · intro d hd
    rw [hLeftOut] at hd
    rw [hLeft, hRight]
    simp only [List.mem_append, List.mem_cons] at hd ⊢
    tauto
  · intro d hd
    rw [hRightOut] at hd
    rw [hLeft, hRight]
    simp only [List.mem_append, List.mem_cons] at hd ⊢
    tauto

  · intro extra hdL hdR
    symm
    apply extra.trace_eq_of_agree_on_reads
    intro x hx
    apply (switch_eq_of_ne _ _ _ _ ?_).symm
    intro he
    obtain ⟨n,hn,hx⟩ := Finset.mem_image.mp hx
    let d := (successor ω)^[n] extra.dart
    have hi : n < (extra.trace ω).length := by
      have hn' := Finset.mem_range.mp hn
      rw [CutStub.trace_length]
      omega
    have hmemExtra : d ∈ extra.trace ω := by
      have h := List.getElem_mem (l := extra.trace ω) hi
      rw [extra.trace_getElem] at h
      exact h
    have hD : d.head = base.dart.head := hx.trans he
    have ha : base.dart ∈ left.trace ω := by simp [hLeft]
    have ha' : successor ω base.dart ∈ left.trace ω := by simp [hLeft]
    have hb : b ∈ right.trace ω := by simp [hRight]
    have hb' : successor ω b ∈ right.trace ω := by simp [hRight]
    obtain ⟨hp₁,hp₂⟩ := contact_port_hypotheses_of_disjoint ω _ _ base.dart b ha ha' hb hmeeting hdis
    have hold : d.bond ∈ TraceSegment.support (extra.trace ω) :=
      List.mem_toFinset.mpr (List.mem_map_of_mem hmemExtra)
    rcases contact_consumes_bonds ω base.dart b d hmeeting hD hp₁ hp₂ with h | h | h | h
    · exact Finset.disjoint_left.mp hdL hold (h ▸ List.mem_toFinset.mpr (List.mem_map_of_mem ha))
    · exact Finset.disjoint_left.mp hdR hold (h ▸ List.mem_toFinset.mpr (List.mem_map_of_mem hb))
    · exact Finset.disjoint_left.mp hdL hold (h ▸ List.mem_toFinset.mpr (List.mem_map_of_mem ha'))
    · exact Finset.disjoint_left.mp hdR hold (h ▸ List.mem_toFinset.mpr (List.mem_map_of_mem hb'))

theorem tilted_strip_terminal_switch {inside : Finset Vertex}
    (left right : CutStub inside) (ω : Config) (leftLast rightLast : Dart)
    (hlast : (left.trace ω).getLast? = some leftLast)
    (hrlast : (right.trace ω).getLast? = some rightLast)
    (frame : C(Point, ℂ)) (hinj : Function.Injective frame)
    (hX : ∀ d ∈ right.trace ω, ∀ t : I,
      (frame left.dart.tail.toPoint).re < (frame (d.point t)).re ∧
      (frame (d.point t)).re < (frame leftLast.head.toPoint).re)
    (hY : ∀ d ∈ left.trace ω, ∀ t : I,
      (frame right.dart.tail.toPoint).im ≤ (frame (d.point t)).im ∧
      (frame (d.point t)).im ≤ (frame rightLast.head.toPoint).im)
    (hdis : Disjoint (TraceSegment.support (left.trace ω)) (TraceSegment.support (right.trace ω))) :
    ∃ x ∈ inside, ∃ pairing : Pairing, pairing ≠ ω x ∧
      let out := switch ω x pairing
      (left.trace out).getLast? = some rightLast ∧ (right.trace out).getLast? = some leftLast ∧
      (∀ d ∈ left.trace out, d ∈ left.trace ω ∨ d ∈ right.trace ω) ∧
      (∀ d ∈ right.trace out, d ∈ left.trace ω ∨ d ∈ right.trace ω) ∧
      ω ∈ oneSwitchCandidates left out (terminalSites right out) := by
  obtain ⟨x,hx,p,hp,h₁,h₂,h₃,h₄,hrec,_⟩ := tilted_strip_terminal_switch_preserves_disjoint
    left right ω leftLast rightLast hlast hrlast frame hinj hX hY hdis
  exact ⟨x,hx,p,hp,h₁,h₂,h₃,h₄,hrec⟩

/-- Endpoint and bracketing data for an overlapping pair of tilted terminal strips. -/
structure TiltedStripContact {inside : Finset Vertex} (frame : C(Point, ℂ))
    (ω : Config) (left right : CutStub inside) where
  leftLast : Dart
  rightLast : Dart
  leftEnds : (left.trace ω).getLast? = some leftLast
  rightEnds : (right.trace ω).getLast? = some rightLast
  horizontal : ∀ d ∈ right.trace ω, ∀ t : I,
    (frame left.dart.tail.toPoint).re < (frame (d.point t)).re ∧
    (frame (d.point t)).re < (frame leftLast.head.toPoint).re
  vertical : ∀ d ∈ left.trace ω, ∀ t : I,
    (frame right.dart.tail.toPoint).im ≤ (frame (d.point t)).im ∧
    (frame (d.point t)).im ≤ (frame rightLast.head.toPoint).im
  disjoint : Disjoint (TraceSegment.support (left.trace ω)) (TraceSegment.support (right.trace ω))

/-- Actual finite-energy counting of tilted switches with the continuing
crossing and the labelled leftover as output. -/
theorem tilted_strip_switch_weighted_count {inside sites : Finset Vertex} (hsites : inside ⊆ sites)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (inputs : Finset (StripRecord inside))
    (frame : C(Point, ℂ)) (hinj : Function.Injective frame)
    (contact : ∀ r : inputs, TiltedStripContact frame r.val.1 r.val.2.1 r.val.2.2) :
    ∃ outputs : Finset (StripRecord inside),
      (∀ o ∈ outputs, ∃ r : inputs, o.2 = r.val.2 ∧
        (o.2.1.trace o.1).getLast? = some (contact r).rightLast ∧
        (o.2.2.trace o.1).getLast? = some (contact r).leftLast) ∧
      (∑ r ∈ inputs, iidLaw q hq (patternCylinder sites r.1)) ≤
        2 * finiteEnergy q * ∑ o ∈ outputs, iidLaw q hq (patternCylinder sites o.1) := by
  apply strip_switch_weighted_count_of_inverse hsites q hq inputs
    (fun r ↦ (contact r).leftLast) (fun r ↦ (contact r).rightLast)
  intro r
  obtain ⟨x, hx, p, hp, h₁, h₂, _, _, hrec⟩ := tilted_strip_terminal_switch _ _ r.val.1
    (contact r).leftLast (contact r).rightLast (contact r).leftEnds (contact r).rightEnds
    frame hinj (contact r).horizontal (contact r).vertical (contact r).disjoint
  exact ⟨x,hx,p,hp,h₁,h₂,hrec⟩

end Lorentz.Geometry
