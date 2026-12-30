module

public import Lorentz.GridSupportGeometry
public import Lorentz.SupportingLoss
public import Lorentz.SupportingCollision

@[expose] public section

namespace Lorentz.Geometry

open Lorentz.Surgery

/-- Actual left-to-right terminal returns through the lower supporting tube.
Its two windows and its midpoint tube are fixed before reading the field. -/
structure LowerGridReturns (inside : Finset Vertex) (ω : Config) (near : Vertex) (s : ℕ) where
  returns : Finset (CutStub inside)
  last : returns → Dart
  last_eq : ∀ a : returns, (a.val.trace ω).getLast? = some (last a)
  start_row : ∀ a : returns, a.val.dart.tail.2 = lowerSupportRow near.2 s
  finish_row : ∀ a : returns, (last a).head.2 = lowerSupportRow near.2 s
  start_window : ∀ a : returns,
    |(a.val.dart.tail.1 : ℝ) - tangentCenter near.1 s + 11 * (s : ℝ)/2| ≤ (s : ℝ)/2
  finish_window : ∀ a : returns,
    |((last a).head.1 : ℝ) - tangentCenter near.1 s - 11 * (s : ℝ)/2| ≤ (s : ℝ)/2
  tube : ∀ a : returns, ∀ d ∈ a.val.trace ω,
    supportTube (s : ℝ) (d.point (1/2) - lowerSupportOrigin near s)

theorem LowerGridReturns.line_eq {inside : Finset Vertex} {ω : Config} {near : Vertex} {s : ℕ}
    (R : LowerGridReturns inside ω near s) (a : R.returns) : a.val.dart.tail.2 = (R.last a).head.2 :=
  (R.start_row a).trans (R.finish_row a).symm

theorem LowerGridReturns.bracket {inside : Finset Vertex} {ω : Config} {near : Vertex} {s : ℕ}
    (R : LowerGridReturns inside ω near s) (hs : 0 < s) (a : R.returns) :
    a.val.dart.tail.1 ≤ near.1 ∧ a.val.dart.tail.2 ≤ near.2 ∧ near.1 < (R.last a).head.1 := by
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  obtain ⟨hx₀,hx₁⟩ := tangentCenter_offset near.1 s hs
  have h₀ := (abs_le.mp (R.start_window a)).2
  have h₁ := (abs_le.mp (R.finish_window a)).1
  refine ⟨?_, ?_, ?_⟩
  · exact_mod_cast (show (a.val.dart.tail.1 : ℝ) ≤ near.1 by linarith)
  · rw [R.start_row]
    have h := (lowerSupportRow_margin near.2 s hs).1
    omega
  · exact_mod_cast (show (near.1 : ℝ) < (R.last a).head.1 by linarith)

theorem LowerGridReturns.inner {inside : Finset Vertex} {ω : Config} {near : Vertex} {s : ℕ}
    (R : LowerGridReturns inside ω near s) (hs : 0 < s) (a : R.returns) (d : Dart)
    (h : near.2 ≤ d.tail.2 ∧ near.2 ≤ d.head.2) :
    a.val.dart.tail.2 < d.tail.2 ∧ a.val.dart.tail.2 < d.head.2 := by
  rw [R.start_row]
  have hr := (lowerSupportRow_margin near.2 s hs).1
  omega

theorem LowerGridReturns.disjoint {inside : Finset Vertex} {ω : Config} {near : Vertex} {s : ℕ}
    (R : LowerGridReturns inside ω near s) (hs : 0 < s) (a b : R.returns) (hne : a ≠ b) :
    Disjoint (TraceSegment.support (a.val.trace ω)) (TraceSegment.support (b.val.trace ω)) := by
  apply terminalSupports_disjoint ω a.val b.val (fun h ↦ hne (Subtype.ext h))
  intro he
  have hxd : a.val.dart.tail.1 = (R.last b).head.1 := by
    rw [he, reverseStub_dart_of_last _ _ _ (R.last_eq b)]
    rfl
  have hA := (R.bracket hs a).1
  have hB := (R.bracket hs b).2.2
  omega

/-- A confined circuit admits the supporting contacts of a return
family whose return bonds avoid the prescribed mask set. -/
noncomputable def LowerGridReturns.circuitSupply_avoiding {inside mask : Finset Vertex} {ω : Config}
    {near far : Vertex} {s : ℕ} {tag : Dart} (R : LowerGridReturns inside ω near s)
    (hs : 0 < s) (hspan : near.2 + 8 * (s : ℤ) ≤ far.2)
    (havoid : ∀ a : R.returns, ∀ d ∈ a.val.trace ω, d.head ∉ mask)
    (hp : Periodic ω tag) (hconfined : ∀ d ∈ circuitTrace ω tag, d.head ∈ inside ∧ d.tail ∈ inside)
    (hsmall : tag.head ∈ mask)
    (walk : List Dart) (hw : EdgeWalk near walk far) (hwc : ∀ d ∈ walk, d ∈ circuitTrace ω tag)
    (hinner : ∀ d ∈ walk, near.2 ≤ d.tail.2 ∧ near.2 ≤ d.head.2) :
    SupportingCircuitSupply inside mask ω tag where
  circuit := hp
  confined := hconfined
  tagSmall := hsmall
  near := near
  far := far
  walk := walk
  walkFollows := hw
  walkOnCircuit := hwc
  scale := s
  scale_pos := by exact_mod_cast hs
  tangentOrigin := (lowerSupportOrigin near s).1
  depthOrigin := (lowerSupportOrigin near s).2
  returns := R.returns
  last := R.last
  last_eq := R.last_eq
  line_eq := R.line_eq
  bracket := R.bracket hs
  offset := (lowerSupport_near_geometry near s hs).1
  nearRow := (lowerSupport_near_geometry near s hs).2.1
  inTube := fun a d hd ↦ R.tube a d hd
  beyondTube := fun a d hd ↦ supportTube_midpoint_far_row near far s hs hspan d (R.tube a d hd)
  inner := fun a d hd ↦ R.inner hs a d (hinner d hd)
  avoidSmall := havoid
  disjointReturns := R.disjoint hs

/-- A tagged arc admits the supporting contacts of a return family whose
return bonds avoid the prescribed mask set. -/
noncomputable def LowerGridReturns.arcSupply_avoiding {inside mask : Finset Vertex} {ω : Config}
    {near far : Vertex} {s : ℕ} {tagFirst tagSecond : Dart} (R : LowerGridReturns inside ω near s)
    (hs : 0 < s) (hspan : near.2 + 8 * (s : ℤ) ≤ far.2)
    (havoid : ∀ a : R.returns, ∀ d ∈ a.val.trace ω, d.head ∉ mask)
    (arc : CutStub inside) (lead middle tail : List Dart)
    (hSplit : arc.trace ω = lead ++ (tagFirst :: middle) ++ tagSecond :: tail)
    (hFirst : tagFirst.tail ∈ mask ∧ tagFirst.head ∈ mask)
    (hSecond : tagSecond.tail ∈ mask)
    (walk : List Dart) (hw : EdgeWalk near walk far) (hwc : ∀ d ∈ walk, d ∈ tagFirst :: middle)
    (hinner : ∀ d ∈ walk, near.2 ≤ d.tail.2 ∧ near.2 ≤ d.head.2) :
    TaggedArcLineSupply inside mask ω tagFirst tagSecond where
  arc := arc
  lead := lead
  middle := middle
  tail := tail
  arcSplit := hSplit
  tagFirstSmall := hFirst
  tagSecondSmall := hSecond
  near := near
  far := far
  walk := walk
  walkFollows := hw
  walkOnSegment := hwc
  scale := s
  scale_pos := by exact_mod_cast hs
  tangentOrigin := (lowerSupportOrigin near s).1
  depthOrigin := (lowerSupportOrigin near s).2
  returns := R.returns
  last := R.last
  last_eq := R.last_eq
  line_eq := R.line_eq
  bracket := R.bracket hs
  offset := (lowerSupport_near_geometry near s hs).1
  nearRow := (lowerSupport_near_geometry near s hs).2.1
  inTube := fun a d hd ↦ R.tube a d hd
  beyondTube := fun a d hd ↦ supportTube_midpoint_far_row near far s hs hspan d (R.tube a d hd)
  inner := fun a d hd ↦ R.inner hs a d (hinner d hd)
  avoidSmall := havoid

/-- The mask-square instance used in canonical rank-loss estimates. -/
noncomputable def LowerGridReturns.circuitSupply {inside : Finset Vertex} {ω : Config}
    {near far : Vertex} {s r : ℕ} {tag : Dart} (R : LowerGridReturns inside ω near s)
    (hs : 0 < s) (hspan : near.2 + 8 * (s : ℤ) ≤ far.2)
    (hne : 2 * (r : ℝ) ≤ pointRadius 0 near.toPoint) (hmesh : 12 * (s : ℝ) + 1/2 < r)
    (hp : Periodic ω tag) (hconfined : ∀ d ∈ circuitTrace ω tag, d.head ∈ inside ∧ d.tail ∈ inside)
    (hsmall : tag.head ∈ square 0 r)
    (walk : List Dart) (hw : EdgeWalk near walk far) (hwc : ∀ d ∈ walk, d ∈ circuitTrace ω tag)
    (hinner : ∀ d ∈ walk, near.2 ≤ d.tail.2 ∧ near.2 ≤ d.head.2) :
    SupportingCircuitSupply inside (square 0 r) ω tag :=
  R.circuitSupply_avoiding hs hspan
    (fun a d hd ↦ (supportTube_midpoint_avoids_square near s r hs hne hmesh d (R.tube a d hd)).2)
    hp hconfined hsmall walk hw hwc hinner

/-- The mask-square instance used in canonical rank-collision estimates. -/
noncomputable def LowerGridReturns.arcSupply {inside : Finset Vertex} {ω : Config}
    {near far : Vertex} {s r : ℕ} {tagFirst tagSecond : Dart} (R : LowerGridReturns inside ω near s)
    (hs : 0 < s) (hspan : near.2 + 8 * (s : ℤ) ≤ far.2)
    (hne : 2 * (r : ℝ) ≤ pointRadius 0 near.toPoint) (hmesh : 12 * (s : ℝ) + 1/2 < r)
    (arc : CutStub inside) (lead middle tail : List Dart)
    (hSplit : arc.trace ω = lead ++ (tagFirst :: middle) ++ tagSecond :: tail)
    (hFirst : tagFirst.tail ∈ square 0 r ∧ tagFirst.head ∈ square 0 r)
    (hSecond : tagSecond.tail ∈ square 0 r)
    (walk : List Dart) (hw : EdgeWalk near walk far) (hwc : ∀ d ∈ walk, d ∈ tagFirst :: middle)
    (hinner : ∀ d ∈ walk, near.2 ≤ d.tail.2 ∧ near.2 ≤ d.head.2) :
    TaggedArcLineSupply inside (square 0 r) ω tagFirst tagSecond :=
  R.arcSupply_avoiding hs hspan
    (fun a d hd ↦ (supportTube_midpoint_avoids_square near s r hs hne hmesh d (R.tube a d hd)).2)
    arc lead middle tail hSplit hFirst hSecond walk hw hwc hinner

end Lorentz.Geometry
