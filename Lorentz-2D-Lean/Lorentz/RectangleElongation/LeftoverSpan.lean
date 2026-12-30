module

public import Lorentz.RectangleElongation.Leftovers
public import Lorentz.SeedDiameter
import Mathlib.Tactic

@[expose] public section

namespace Lorentz.RectangleElongation

open Classical Function Lorentz.Geometry Lorentz.LocalCounts Lorentz.Surgery

theorem projection_abs_le_distance (a : SeedData) (hunit : a.1.1^2 + a.1.2^2 = 1)
    (p q : Point) : |seedLong a p - seedLong a q| ≤ euclideanDistance p q := by
  let X := p.1 - q.1
  let Y := p.2 - q.2
  have hv : seedLong a p - seedLong a q = a.1.1 * X + a.1.2 * Y := by
    simp only [seedLong,X,Y]
    ring
  have hsum :
      (a.1.1*X+a.1.2*Y)^2 + (a.1.2*X-a.1.1*Y)^2 = X^2+Y^2 := by
    linear_combination (X^2+Y^2) * hunit
  apply abs_le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  change (seedLong a p - seedLong a q)^2 ≤ euclideanDistance p q ^ 2
  rw [hv,euclideanDistance_sq]
  change (a.1.1*X+a.1.2*Y)^2 ≤ X^2+Y^2
  linarith only [hsum, sq_nonneg (a.1.2*X-a.1.1*Y)]

theorem span_of_prefix_exit {whole side : Finset Vertex} {ω : Config}
    (full : CutStub whole) (clip : CutStub side)
    (hPrefix : (clip.trace ω).IsPrefix (full.trace ω))
    (a : SeedData) (hUnit : a.1.1^2 + a.1.2^2 = 1) {r : ℝ}
    (hgap : r ≤ |seedLong a full.dart.tail.toPoint -
      seedLong a (AxialSeed.terminalExit ω clip).toPoint|) :
    spanTest Set.univ r (full.trace ω) := by
  let last := (successor ω)^[clip.exitIndex ω] clip.dart
  have hlast : last ∈ full.trace ω := hPrefix.subset
    (List.mem_of_getLast? (AxialSeed.terminal_last clip ω))
  have hfirst := List.mem_of_head? (terminal_head?_eq full ω)
  refine ⟨full.dart.tail.toPoint, ⟨Set.mem_univ _,full.dart,hfirst,0,by simp,by simp [Dart.point]⟩,
    last.head.toPoint, ⟨Set.mem_univ _,last,hlast,1,by simp,by simp [Dart.point]⟩,?_⟩
  exact hgap.trans (projection_abs_le_distance a hUnit _ _)

/-- The two concrete leftovers survive to the original side gates.
The projection margins give long full terminals, even though the
decoder stops at the interior cuts. -/
theorem ClippedOutput.long_leftovers {whole left right : Finset Vertex} {ω : Config}
    {v a b : CutStub whole} {localA : CutStub left} {localB : CutStub right}
    {p : ClippedSplice ω v a b localA localB} (out : ClippedOutput p)
    (axis : SeedData) (hUnit : axis.1.1^2 + axis.1.2^2 = 1) {r : ℝ}
    (hTop : r ≤ |seedLong axis v.dart.tail.toPoint -
      seedLong axis (AxialSeed.terminalExit ω localA).toPoint|)
    (hBottom : r ≤ |seedLong axis (otherEnd v ω).dart.tail.toPoint -
      seedLong axis (AxialSeed.terminalExit ω localB).toPoint|) :
    spanTest Set.univ r (v.trace p.splice.output) ∧
      spanTest Set.univ r ((otherEnd v ω).trace p.splice.output) := by
  have hTopExit : AxialSeed.terminalExit p.splice.output out.top = AxialSeed.terminalExit ω localA := by
    have h := out.top_gate
    rw [AxialSeed.terminal_last,AxialSeed.terminal_last] at h
    exact congrArg Dart.head (Option.some.inj h)
  have hBottomExit :
      AxialSeed.terminalExit p.splice.output out.bottom = AxialSeed.terminalExit ω localB := by
    have h := out.bottom_gate
    rw [AxialSeed.terminal_last,AxialSeed.terminal_last] at h
    exact congrArg Dart.head (Option.some.inj h)
  exact ⟨span_of_prefix_exit _ _ out.top_prefix axis hUnit (by simpa only [hTopExit] using hTop),
    span_of_prefix_exit _ _ out.bottom_prefix axis hUnit (by simpa only [hBottomExit] using hBottom)⟩

end Lorentz.RectangleElongation
