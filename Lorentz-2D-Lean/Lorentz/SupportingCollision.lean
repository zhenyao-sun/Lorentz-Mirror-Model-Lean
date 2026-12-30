module

public import Lorentz.TaggedArcSwitch

@[expose] public section

namespace Lorentz.Geometry

open Lorentz.Surgery Lorentz.Adaptive
open scoped ENNReal BigOperators

/-- Supporting return supply for an open terminal arc containing the
two physical marked bonds. Its route geometry is measured in one normal
orientation at the selected support line. -/
structure TaggedArcLineSupply (inside small : Finset Vertex) (ω : Config)
    (tagFirst tagSecond : Dart) where
  arc : CutStub inside
  lead : List Dart
  middle : List Dart
  tail : List Dart
  arcSplit : arc.trace ω = lead ++ (tagFirst :: middle) ++ tagSecond :: tail
  tagFirstSmall : tagFirst.tail ∈ small ∧ tagFirst.head ∈ small
  tagSecondSmall : tagSecond.tail ∈ small
  near : Vertex
  far : Vertex
  walk : List Dart
  walkFollows : EdgeWalk near walk far
  walkOnSegment : ∀ d ∈ walk, d ∈ tagFirst :: middle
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

/-- Each available return gives one distinct supporting switch between
the two marks, with a certified inverse from the output field and line. -/
theorem TaggedArcLineSupply.switches {inside small sites : Finset Vertex}
    (hscope : inside ⊆ sites) {ω : Config} {tagFirst tagSecond : Dart}
    (supply : TaggedArcLineSupply inside small ω tagFirst tagSecond) :
    ∃ C : Finset sites, C.card = supply.returns.card ∧ ∀ x ∈ C,
      x.val ∉ small ∧ ∃ pairing : Pairing, pairing ≠ ω x.val ∧
        ω ∈ taggedArcCandidatesAtLine inside (switch ω x.val pairing) tagFirst tagSecond := by
  classical
  have ht : tagFirst ∈ supply.arc.trace ω := by simp [supply.arcSplit]
  have hdis (a : supply.returns) :
      Disjoint (TraceSegment.support (a.val.trace ω)) (TraceSegment.support (supply.arc.trace ω)) := by
    apply terminalSupports_disjoint ω a.val supply.arc
    · intro he
      exact supply.avoidSmall a _ (he.symm ▸ ht) supply.tagFirstSmall.2
    · intro he
      have hr : tagFirst.reverse ∈ a.val.trace ω := by
        rw [he, reverseStub_trace]
        exact List.mem_map_of_mem (List.mem_reverse.mpr ht)
      exact supply.avoidSmall a _ hr (by simpa only [Dart.head_reverse] using supply.tagFirstSmall.1)
  have hpair (a b : supply.returns) (hne : a ≠ b) :
      Disjoint (TraceSegment.support (a.val.trace ω)) (TraceSegment.support (b.val.trace ω)) := by
    apply terminalSupports_disjoint ω a.val b.val (fun he ↦ hne (Subtype.ext he))
    intro he
    have hdir : a.val.dart.tail.1 = (supply.last b).head.1 := by
      rw [he, reverseStub_dart_of_last _ _ _ (supply.last_eq b)]
      rfl
    exact (not_lt_of_ge (supply.bracket a).1) (hdir.symm ▸ (supply.bracket b).2.2)
  have hs (a : supply.returns) := supporting_return_switch_tagged_arc a.val supply.arc ω
    (supply.last a) tagFirst tagSecond (supply.last_eq a)
    supply.lead supply.middle supply.tail supply.arcSplit supply.tagFirstSmall supply.tagSecondSmall
    (hdis a) supply.near supply.far supply.walk supply.walkFollows supply.walkOnSegment
    (supply.avoidSmall a) supply.scale supply.tangentOrigin supply.depthOrigin supply.scale_pos
    (supply.line_eq a) (supply.bracket a) supply.offset supply.nearRow (supply.inTube a)
    (supply.beyondTube a) (supply.inner a)
  choose c hinside hsmall pairing hp hback using hs
  let f (a : supply.returns) : sites := ⟨(c a).site, hscope (hinside a)⟩
  have hinj : Function.Injective f := by
    intro a b he
    by_contra! hh
    exact ((c a).site_ne (c b) (hdis a).symm (hdis b).symm (hpair a b hh))
      (congrArg Subtype.val he)
  refine ⟨Finset.univ.image f, by simp [Finset.card_image_of_injOn hinj.injOn], ?_⟩
  intro x hx
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
  exact ⟨hsmall a, pairing a, hp a, hback a⟩

/-- The weighted per-pair collision estimate using actual supporting return
families. The two fixed rank readers may choose either order or orientation
of the physical marks relative to the arc. -/
theorem arc_collision_of_supporting_returns_of_tagReaders {Line : Type*} [Fintype Line] [Nonempty Line]
    (sites small : Finset Vertex) (cut : Line → Finset Vertex) (hcut : ∀ L, cut L ⊆ sites)
    (readFirst readSecond : Config → Option Dart)
    (hstableFirst : ∀ ω x p, x ∉ small → readFirst (switch ω x p) = readFirst ω)
    (hstableSecond : ∀ ω x p, x ∉ small → readSecond (switch ω x p) = readSecond ω)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (event : Finset (sites → Pairing)) (minimumContacts : ℕ)
    (hgeometry : ∀ f : event, ∃ L : Line, ∃ tagFirst tagSecond a b : Dart,
      readFirst (extendFilling sites f.val) = some tagFirst ∧
      readSecond (extendFilling sites f.val) = some tagSecond ∧
      ((a.bond = tagFirst.bond ∧ b.bond = tagSecond.bond) ∨
        (a.bond = tagSecond.bond ∧ b.bond = tagFirst.bond)) ∧
      ∃ supply : TaggedArcLineSupply (cut L) small (extendFilling sites f.val) a b,
        minimumContacts ≤ supply.returns.card) :
    (minimumContacts : ℝ≥0∞) *
      (iidLaw q hq) ((fun (ω : Config) (x : sites) ↦ ω x) ⁻¹' (event : Set (sites → Pairing))) ≤
      16 * finiteEnergy q * (Fintype.card Line : ℝ≥0∞) := by
  classical
  choose L tagFirst tagSecond a b htag₁ htag₂ htags supply hcount using hgeometry
  have he (f : event) := (supply f).switches (hcut (L f))
  choose candidates hcard hcert using he
  have hpick (f : event) (x : sites) : ∃ pairing : Pairing,
      x ∈ candidates f → pairing ≠ f.val x ∧
        extendFilling sites f.val ∈ unorderedArcCandidatesAtLine (cut (L f))
          (switch (extendFilling sites f.val) x.val pairing) (tagFirst f) (tagSecond f) := by
    by_cases hx : x ∈ candidates f
    · obtain ⟨_, p, hp, hb⟩ := hcert f x hx
      refine ⟨p, fun _ ↦ ⟨by simpa using hp, ?_⟩⟩
      rcases htags f with h | h
      · rw [taggedArcCandidatesAtLine_congr_bonds _ _ h.1 h.2] at hb
        exact Finset.mem_union.mpr (Or.inl hb)
      · rw [taggedArcCandidatesAtLine_congr_bonds _ _ h.1 h.2] at hb
        exact Finset.mem_union.mpr (Or.inr hb)
    · exact ⟨Pairing.straight, fun h ↦ (hx h).elim⟩
  choose p hp using hpick
  let getC (f : sites → Pairing) : Finset sites := if h : f ∈ event then candidates ⟨f,h⟩ else ∅
  let getL (f : sites → Pairing) (_ : sites) : Line :=
    if h : f ∈ event then L ⟨f,h⟩ else Classical.choice inferInstance
  let getP (f : sites → Pairing) (x : sites) : Pairing := if h : f ∈ event then p ⟨f,h⟩ x else .straight
  refine arc_collision_weight_of_tagReaders sites small cut readFirst readSecond hstableFirst
    hstableSecond q hq event minimumContacts getC getL getP ?_ ?_ ?_ ?_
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
    refine ⟨tagFirst ⟨f,hf⟩, tagSecond ⟨f,hf⟩, htag₁ ⟨f,hf⟩, htag₂ ⟨f,hf⟩, ?_⟩
    simpa only [getL, getP, dite_eq_left hf] using (hp ⟨f,hf⟩ x hx).2

end Lorentz.Geometry
