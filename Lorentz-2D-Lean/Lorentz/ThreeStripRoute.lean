module

public import Lorentz.TiltedRouteJoint
public import Lorentz.LocalCounts.TerminalPaths

@[expose] public section

namespace Lorentz.Geometry

open Lorentz.Surgery unitInterval
open scoped ENNReal BigOperators

private theorem support_subset_union_of_darts {l m n : List Dart}
    (h : ∀ d ∈ l, d ∈ m ∨ d ∈ n) :
    TraceSegment.support l ⊆ TraceSegment.support m ∪ TraceSegment.support n := by
  intro e he
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
  exact Finset.mem_union.mpr ((h d hd).imp
    (fun h ↦ List.mem_toFinset.mpr (List.mem_map_of_mem h))
    (fun h ↦ List.mem_toFinset.mpr (List.mem_map_of_mem h)))

/-- Undo two first-erasure joins in the opposite order, with the three actual
output terminal starts kept as labels. -/
noncomputable def threeStripCandidates {inside : Finset Vertex}
    (first second third : CutStub inside) (out : Config) : Finset Config := by
  classical
  exact (oneSwitchCandidates first out (terminalSites third out)).biUnion fun mid ↦
    oneSwitchCandidates first mid (terminalSites second mid)

theorem threeStripCandidates_card_le {inside : Finset Vertex}
    (first second third : CutStub inside) (out : Config) :
    (threeStripCandidates first second third out).card ≤ 4 := by
  classical
  unfold threeStripCandidates
  calc
    _ ≤ ∑ mid ∈ oneSwitchCandidates first out (terminalSites third out),
        (oneSwitchCandidates first mid (terminalSites second mid)).card := Finset.card_biUnion_le
    _ ≤ ∑ _mid ∈ oneSwitchCandidates first out (terminalSites third out), 2 :=
      Finset.sum_le_sum fun mid _ ↦ oneSwitchCandidates_card_le _ _ _
    _ ≤ 4 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact Nat.mul_le_mul_right 2 (oneSwitchCandidates_card_le _ _ _)

/-- Join three actual cut strips in route order. The second joint's bracketing
is expressed on the original traces using the fact that the first joined path
only uses those darts. A switch leaves all other bond-disjoint paths alone.
The final two leftovers and continuing route have their prescribed far ends. -/
theorem three_strip_route_switch {inside : Finset Vertex}
    (first second third : CutStub inside) (ω : Config)
    (frame₁ frame₂ : C(Point, ℂ)) (hframe₁ : Function.Injective frame₁)
    (hframe₂ : Function.Injective frame₂)
    (c₁ : TiltedStripContact frame₁ ω first second)
    (thirdLast : Dart) (hThirdLast : (third.trace ω).getLast? = some thirdLast)
    (hfirstThird : Disjoint (TraceSegment.support (first.trace ω)) (TraceSegment.support (third.trace ω)))
    (hsecondThird : Disjoint (TraceSegment.support (second.trace ω)) (TraceSegment.support (third.trace ω)))
    (hX₂ : ∀ d ∈ third.trace ω, ∀ t : I,
      (frame₂ first.dart.tail.toPoint).re < (frame₂ (d.point t)).re ∧
      (frame₂ (d.point t)).re < (frame₂ c₁.rightLast.head.toPoint).re)
    (hY₂ : ∀ d, (d ∈ first.trace ω ∨ d ∈ second.trace ω) → ∀ t : I,
      (frame₂ third.dart.tail.toPoint).im ≤ (frame₂ (d.point t)).im ∧
      (frame₂ (d.point t)).im ≤ (frame₂ thirdLast.head.toPoint).im) :
    ∃ x ∈ inside, ∃ y ∈ inside, ∃ p₁ p₂ : Pairing,
      let mid := switch ω x p₁
      let out := switch mid y p₂
      (first.trace out).getLast? = some thirdLast ∧
      (second.trace out).getLast? = some c₁.leftLast ∧
      (third.trace out).getLast? = some c₁.rightLast ∧
      (∀ d ∈ first.trace out, d ∈ first.trace ω ∨ d ∈ second.trace ω ∨ d ∈ third.trace ω) ∧
      ω ∈ threeStripCandidates first second third out := by
  classical
  obtain ⟨x,hx,p₁,_,hL₁,hM₁,hrL,hrM,hInv₁,hPres₁⟩ := tilted_strip_terminal_switch_preserves_disjoint
    first second ω c₁.leftLast c₁.rightLast c₁.leftEnds c₁.rightEnds frame₁ hframe₁
    c₁.horizontal c₁.vertical c₁.disjoint
  let mid := switch ω x p₁
  have hThird : third.trace mid = third.trace ω := hPres₁ third hfirstThird.symm hsecondThird.symm
  have hD₂ : Disjoint (TraceSegment.support (first.trace mid)) (TraceSegment.support (third.trace mid)) := by
    rw [hThird]
    exact (Finset.disjoint_union_left.mpr ⟨hfirstThird,hsecondThird⟩).mono_left
      (support_subset_union_of_darts hrL)
  obtain ⟨y,hy,p₂,_,hL₂,hR₂,hrL₂,_,hInv₂,hPres₂⟩ := tilted_strip_terminal_switch_preserves_disjoint
    first third mid c₁.rightLast thirdLast hL₁ (hThird.symm ▸ hThirdLast) frame₂ hframe₂
    (by rwa [hThird]) (fun d hd t ↦ hY₂ d (hrL d hd) t) hD₂
  have hsame : first ≠ second := by
    intro he
    have hm : first.dart.bond ∈ TraceSegment.support (first.trace ω) :=
      List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_of_head? (terminal_head?_eq first ω)))
    exact Finset.disjoint_left.mp c₁.disjoint hm (he ▸ hm)
  have hnrev : second ≠ reverseStub first mid := by
    intro he
    have hChange : second.dart = c₁.rightLast.reverse := by
      exact (congrArg CutStub.dart he).trans (reverseStub_dart_of_last first mid c₁.rightLast hL₁)
    apply LocalCounts.otherEnd_ne second ω
    apply LocalCounts.stub_eq_of_dart_eq
    exact (reverseStub_dart_of_last second ω c₁.rightLast c₁.rightEnds).trans hChange.symm
  have hLM := terminalSupports_disjoint mid second first hsame.symm hnrev
  have hMR : Disjoint (TraceSegment.support (second.trace mid)) (TraceSegment.support (third.trace mid)) := by
    rw [hThird]
    exact (Finset.disjoint_union_left.mpr ⟨hfirstThird,hsecondThird⟩).mono_left
      (support_subset_union_of_darts hrM)
  have hSM := hPres₂ second hLM hMR
  refine ⟨x,hx,y,hy,p₁,p₂,hL₂,?_,hR₂,?_,?_⟩
  · rw [hSM]
    exact hM₁
  · intro d hd
    rcases hrL₂ d hd with h | h
    · exact (hrL d h).imp id Or.inl
    · exact Or.inr (Or.inr (hThird ▸ h))
  · exact Finset.mem_biUnion.mpr ⟨mid,hInv₂,hInv₁⟩

/-- Input and output labels are the same three terminal starts. -/
abbrev ThreeStripRecord (inside : Finset Vertex) := Config × (CutStub inside × CutStub inside × CutStub inside)

/-- The two joints are certified using original terminal traces in the same
physical field, including the second joint's endpoint margins. -/
structure ThreeStripContact {inside : Finset Vertex} (frame₁ frame₂ : C(Point, ℂ))
    (ω : Config) (first second third : CutStub inside) where
  joint : TiltedStripContact frame₁ ω first second
  thirdLast : Dart
  thirdEnds : (third.trace ω).getLast? = some thirdLast
  firstThird : Disjoint (TraceSegment.support (first.trace ω)) (TraceSegment.support (third.trace ω))
  secondThird : Disjoint (TraceSegment.support (second.trace ω)) (TraceSegment.support (third.trace ω))
  horizontal : ∀ d ∈ third.trace ω, ∀ t : I,
    (frame₂ first.dart.tail.toPoint).re < (frame₂ (d.point t)).re ∧
    (frame₂ (d.point t)).re < (frame₂ joint.rightLast.head.toPoint).re
  vertical : ∀ d, (d ∈ first.trace ω ∨ d ∈ second.trace ω) → ∀ t : I,
    (frame₂ third.dart.tail.toPoint).im ≤ (frame₂ (d.point t)).im ∧
    (frame₂ (d.point t)).im ≤ (frame₂ thirdLast.head.toPoint).im

/-- Two actual joins cost at most four inverse fields and two finite-energy
factors when the continuing route and both leftover starts are specified. -/
theorem three_strip_route_weighted_count {inside sites : Finset Vertex} (hsites : inside ⊆ sites)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (inputs : Finset (ThreeStripRecord inside))
    (frame₁ frame₂ : C(Point, ℂ)) (hframe₁ : Function.Injective frame₁) (hframe₂ : Function.Injective frame₂)
    (h : ∀ r : inputs, ThreeStripContact frame₁ frame₂ r.val.1 r.val.2.1 r.val.2.2.1 r.val.2.2.2) :
    ∃ outputs : Finset (ThreeStripRecord inside),
      (∀ o ∈ outputs, ∃ r : inputs, o.2 = r.val.2 ∧
        (o.2.1.trace o.1).getLast? = some (h r).thirdLast ∧
        (o.2.2.1.trace o.1).getLast? = some (h r).joint.leftLast ∧
        (o.2.2.2.trace o.1).getLast? = some (h r).joint.rightLast ∧
        (∀ d ∈ o.2.1.trace o.1, d ∈ r.val.2.1.trace r.val.1 ∨
          d ∈ r.val.2.2.1.trace r.val.1 ∨ d ∈ r.val.2.2.2.trace r.val.1)) ∧
      (∑ r ∈ inputs, iidLaw q hq (patternCylinder sites r.1)) ≤
        4 * finiteEnergy q ^ 2 * ∑ o ∈ outputs, iidLaw q hq (patternCylinder sites o.1) := by
  classical
  have hex (r : inputs) := three_strip_route_switch r.val.2.1 r.val.2.2.1 r.val.2.2.2 r.val.1
    frame₁ frame₂ hframe₁ hframe₂ (h r).joint (h r).thirdLast (h r).thirdEnds
    (h r).firstThird (h r).secondThird (h r).horizontal (h r).vertical
  choose x hx y hy p₁ p₂ hFirst hSecond hThird hTube hInv using hex
  let O (r : inputs) : ThreeStripRecord inside :=
    (switch (switch r.val.1 (x r) (p₁ r)) (y r) (p₂ r), r.val.2)
  let outputs := (Finset.univ : Finset inputs).image O
  refine ⟨outputs, ?_, ?_⟩
  · intro o ho
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp ho
    exact ⟨r,rfl,hFirst r,hSecond r,hThird r,hTube r⟩
  · have hFiber (o : ThreeStripRecord inside) (_ : o ∈ outputs) :
        ((Finset.univ : Finset inputs).filter fun r ↦ O r = o).card ≤ 4 := by
      let preimage := threeStripCandidates o.2.1 o.2.2.1 o.2.2.2 o.1
      have hMap : Set.MapsTo (fun r : inputs ↦ r.val.1)
          (↑((Finset.univ : Finset inputs).filter fun r ↦ O r = o)) ↑preimage := by
        intro r hr
        have he := (Finset.mem_filter.mp hr).2
        change r.val.1 ∈ threeStripCandidates o.2.1 o.2.2.1 o.2.2.2 o.1
        rw [← he]
        exact hInv r
      have hInj : Set.InjOn (fun r : inputs ↦ r.val.1)
          (↑((Finset.univ : Finset inputs).filter fun r ↦ O r = o)) := by
        intro r hr t ht he
        have h₁ := (Finset.mem_filter.mp hr).2
        have h₂ := (Finset.mem_filter.mp ht).2
        have hpair : (O r).2 = (O t).2 := congrArg Prod.snd (h₁.trans h₂.symm)
        exact Subtype.ext (Prod.ext he hpair)
      exact (Finset.card_le_card_of_injOn _ hMap hInj).trans (threeStripCandidates_card_le _ _ _ _)
    have hw := sum_patternCylinder_le_of_bounded_preimages q hq sites
      (fun r : inputs ↦ {x r, y r}) Finset.univ outputs O (fun r ↦ r.val.1) Prod.fst 2 4
      (fun r _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ r))
      (fun r _ z hz ↦ hsites (by
        rcases Finset.mem_insert.mp hz with he | he
        · exact he.symm ▸ hx r
        · exact (Finset.mem_singleton.mp he).symm ▸ hy r))
      (fun r _ ↦ (Finset.card_insert_le _ _).trans (by simp))
      (fun r _ z hz ↦ by
        change r.val.1 z = switch (switch r.val.1 (x r) (p₁ r)) (y r) (p₂ r) z
        rw [switch_eq_of_ne _ _ _ _ (fun he ↦ hz (by simp [he])),
          switch_eq_of_ne _ _ _ _ (fun he ↦ hz (by simp [he]))])
      hFiber
    rw [← Finset.sum_coe_sort inputs
      (fun r : ThreeStripRecord inside ↦ iidLaw q hq (patternCylinder sites r.1))]
    simpa only [Nat.cast_ofNat] using hw

end Lorentz.Geometry
