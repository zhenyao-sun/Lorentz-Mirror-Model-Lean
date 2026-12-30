module

public import Lorentz.RectangleElongation.Boxes
public import Lorentz.RectangleElongation.Joint
import Mathlib.Tactic

@[expose] public section

namespace Lorentz.RectangleElongation

open Classical Function Lorentz.Geometry Lorentz.LocalCounts Lorentz.Surgery unitInterval

/-- The actual left and right cut lines and the transverse strip between
them. The side seed strips have one lattice step of clearance at the
top and bottom of the common cut. Stopping cuts use the full height. -/
structure Layout where
  whole : ProjectedBox
  leftEnd : ℝ
  rightStart : ℝ
  transverseLeft : ℝ
  transverseRight : ℝ
  thinBottom : ℝ
  thinTop : ℝ
  span : ℝ
  left_le : whole.left ≤ rightStart
  right_ge : leftEnd ≤ whole.right
  width : transverseLeft < transverseRight
  marginLeft : rightStart + span + 1 ≤ transverseLeft
  marginRight : transverseRight + span + 1 ≤ leftEnd
  span_pos : 0 < span
  bottom_margin : whole.bottom < thinBottom - 1
  top_margin : thinTop + 1 < whole.top

def Layout.leftStop (D : Layout) : ProjectedBox :=
  { D.whole with right := D.leftEnd }

def Layout.rightStop (D : Layout) : ProjectedBox :=
  { D.whole with left := D.rightStart }

def Layout.leftSeed (D : Layout) : ProjectedBox :=
  { D.leftStop with bottom := D.thinBottom, top := D.thinTop }

def Layout.rightSeed (D : Layout) : ProjectedBox :=
  { D.rightStop with bottom := D.thinBottom, top := D.thinTop }

def Layout.transverse (D : Layout) : ProjectedBox :=
  { D.whole with left := D.transverseLeft, right := D.transverseRight }

theorem Layout.leftStop_subset (D : Layout) (W : Finset Vertex) (axis : SeedData) :
    boxCut W axis D.leftStop ⊆ boxCut W axis D.whole :=
  boxCut_mono W axis le_rfl D.right_ge le_rfl le_rfl

theorem Layout.rightStop_subset (D : Layout) (W : Finset Vertex) (axis : SeedData) :
    boxCut W axis D.rightStop ⊆ boxCut W axis D.whole :=
  boxCut_mono W axis D.left_le le_rfl le_rfl le_rfl

theorem Layout.leftSeed_subset (D : Layout) (W : Finset Vertex) (axis : SeedData) :
    boxCut W axis D.leftSeed ⊆ boxCut W axis D.leftStop := by
  refine boxCut_mono W axis (A := D.leftSeed) (B := D.leftStop) le_rfl le_rfl ?_ ?_
  · change D.whole.bottom ≤ D.thinBottom
    linarith [D.bottom_margin]
  · change D.thinTop ≤ D.whole.top
    linarith [D.top_margin]

theorem Layout.rightSeed_subset (D : Layout) (W : Finset Vertex) (axis : SeedData) :
    boxCut W axis D.rightSeed ⊆ boxCut W axis D.rightStop := by
  refine boxCut_mono W axis (A := D.rightSeed) (B := D.rightStop) le_rfl le_rfl ?_ ?_
  · change D.whole.bottom ≤ D.thinBottom
    linarith [D.bottom_margin]
  · change D.thinTop ≤ D.whole.top
    linarith [D.top_margin]

theorem Layout.transverse_subset_left (D : Layout) (W : Finset Vertex) (axis : SeedData) :
    boxCut W axis D.transverse ⊆ boxCut W axis D.leftStop := by
  refine boxCut_mono W axis (A := D.transverse) (B := D.leftStop) ?_ ?_ le_rfl le_rfl
  · change D.whole.left ≤ D.transverseLeft
    linarith [D.left_le,D.marginLeft,D.span_pos]
  · change D.transverseRight ≤ D.leftEnd
    linarith [D.marginRight,D.span_pos]

theorem Layout.transverse_subset_right (D : Layout) (W : Finset Vertex) (axis : SeedData) :
    boxCut W axis D.transverse ⊆ boxCut W axis D.rightStop := by
  refine boxCut_mono W axis (A := D.transverse) (B := D.rightStop) ?_ ?_ le_rfl le_rfl
  · change D.rightStart ≤ D.transverseLeft
    linarith [D.marginLeft,D.span_pos]
  · change D.transverseRight ≤ D.whole.right
    linarith [D.marginRight,D.right_ge,D.span_pos]

theorem Layout.transverse_subset (D : Layout) (W : Finset Vertex) (axis : SeedData) :
    boxCut W axis D.transverse ⊆ boxCut W axis D.whole :=
  (D.transverse_subset_left W axis).trans (D.leftStop_subset W axis)

private noncomputable def crossFrame (axis : SeedData) (sign : ℝ) : C(Point,ℂ) where
  toFun p := ⟨seedShort axis p,sign * seedLong axis p⟩
  continuous_toFun := by
    have h := (seedCoordinateFrame axis).continuous
    have h₁ : Continuous (fun p : Point ↦ seedShort axis p) := Complex.continuous_im.comp h
    have h₂ : Continuous (fun p : Point ↦ seedLong axis p) := Complex.continuous_re.comp h
    exact Complex.equivRealProdCLM.symm.continuous.comp
      (h₁.prodMk (continuous_const.mul h₂))

private theorem crossFrame_inj (axis : SeedData) (hUnit : axis.1.1^2+axis.1.2^2 = 1)
    {sign : ℝ} (hs : sign ≠ 0) : Injective (crossFrame axis sign) := by
  intro p q h
  have hx : seedShort axis p = seedShort axis q := congrArg Complex.re h
  have hy : sign * seedLong axis p = sign * seedLong axis q := congrArg Complex.im h
  apply seedCoordinateFrame_injective axis hUnit
  exact Complex.ext (mul_left_cancel₀ hs hy) hx

private theorem halo_exterior {W : Finset Vertex} {axis : SeedData} {R : ProjectedBox}
    (hUnit : axis.1.1^2+axis.1.2^2 = 1) (v : CutStub (boxCut W axis R)) (ω : Config) :
    (R.left-1 ≤ seedLong axis v.dart.tail.toPoint ∧
      seedLong axis v.dart.tail.toPoint ≤ R.right+1) ∧
    (R.left-1 ≤ seedLong axis (AxialSeed.terminalExit ω v).toPoint ∧
      seedLong axis (AxialSeed.terminalExit ω v).toPoint ≤ R.right+1) := by
  have hFirst := boxTrace_halo hUnit v ω v.dart
    (List.mem_of_head? (terminal_head?_eq v ω)) 0
  have hLast := boxTrace_halo hUnit v ω _ (List.mem_of_getLast? (AxialSeed.terminal_last v ω)) 1
  rw [show v.dart.point (0 : I) = v.dart.tail.toPoint by simp [Dart.point]] at hFirst
  rw [show ((successor ω)^[v.exitIndex ω] v.dart).point (1 : I) =
      (AxialSeed.terminalExit ω v).toPoint by simp [Dart.point,AxialSeed.terminalExit]] at hLast
  exact ⟨⟨hFirst.1,hFirst.2.1⟩,⟨hLast.1,hLast.2.1⟩⟩

/-- Side stubs in their seed windows and a transverse stub give the
physical rectangle extension. Widening the stopping windows by the
guard band preserves the entire stopped side traces. -/
theorem Layout.extend (D : Layout) (W : Finset Vertex) (axis : SeedData)
    (hUnit : axis.1.1^2+axis.1.2^2 = 1) (ω : Config)
    (left : CutStub (boxCut W axis D.leftSeed))
    (right : CutStub (boxCut W axis D.rightSeed))
    (vertical : CutStub (boxCut W axis D.transverse))
    (hA : FullCrossing (LeftGate axis D.leftSeed) (RightGate axis D.leftSeed) left ω)
    (hB : FullCrossing (RightGate axis D.rightSeed) (LeftGate axis D.rightSeed) right ω)
    (hV : FullCrossing (BottomGate axis D.transverse) (TopGate axis D.transverse) vertical ω) :
    ∃ a b v : CutStub (boxCut W axis D.whole),
      a.dart = left.dart ∧ b.dart = right.dart ∧ v.dart = vertical.dart ∧
        (FullCrossing (LeftGate axis D.whole) (RightGate axis D.whole) a ω ∨
          Nonempty (RectangleJoin (D.leftStop_subset W axis) (D.rightStop_subset W axis)
            ω v a b D.span)) := by
  have hLeftOut : left.dart.tail ∉ boxCut W axis D.leftStop := by
    intro h
    exact (mem_boxCut.mp h).2.1.not_ge hA.1
  have hRightOut : right.dart.tail ∉ boxCut W axis D.rightStop := by
    intro h
    exact (mem_boxCut.mp h).2.2.1.not_ge hB.1
  let lc := liftCutStub (D.leftSeed_subset W axis) left hLeftOut
  let rc := liftCutStub (D.rightSeed_subset W axis) right hRightOut
  have hLc : lc.trace ω = left.trace ω := by
    apply liftCutStub_trace_eq _ _ _ _ _ (AxialSeed.terminal_last left ω)
    intro h
    exact (mem_boxCut.mp h).2.2.1.not_ge hA.2
  have hRc : rc.trace ω = right.trace ω := by
    apply liftCutStub_trace_eq _ _ _ _ _ (AxialSeed.terminal_last right ω)
    intro h
    exact (mem_boxCut.mp h).2.1.not_ge hB.2
  have hLt : lc.dart.tail ∉ boxCut W axis D.whole := by
    intro h
    exact (mem_boxCut.mp h).2.1.not_ge hA.1
  have hRt : rc.dart.tail ∉ boxCut W axis D.whole := by
    intro h
    exact (mem_boxCut.mp h).2.2.1.not_ge hB.1
  have hVt : vertical.dart.tail ∉ boxCut W axis D.whole := by
    intro h
    exact (mem_boxCut.mp h).2.2.2.1.not_ge hV.1
  let a := liftInlet (D.leftStop_subset W axis) lc hLt
  let b := liftInlet (D.rightStop_subset W axis) rc hRt
  let v := liftCutStub (D.transverse_subset W axis) vertical hVt
  have hv : v.trace ω = vertical.trace ω := by
    apply liftCutStub_trace_eq _ _ _ _ _ (AxialSeed.terminal_last vertical ω)
    intro h
    exact (mem_boxCut.mp h).2.2.2.2.not_ge hV.2
  have hVexit : AxialSeed.terminalExit ω v = AxialSeed.terminalExit ω vertical := by
    have hh := congrArg List.getLast? hv
    rw [AxialSeed.terminal_last,AxialSeed.terminal_last] at hh
    exact congrArg Dart.head (Option.some.inj hh)
  have hAcl : AxialSeed.terminalExit ω lc = AxialSeed.terminalExit ω left := by
    have hh := congrArg List.getLast? hLc
    rw [AxialSeed.terminal_last,AxialSeed.terminal_last] at hh
    exact congrArg Dart.head (Option.some.inj hh)
  have hBcl : AxialSeed.terminalExit ω rc = AxialSeed.terminalExit ω right := by
    have hh := congrArg List.getLast? hRc
    rw [AxialSeed.terminal_last,AxialSeed.terminal_last] at hh
    exact congrArg Dart.head (Option.some.inj hh)
  have hOverlap : terminalSites v ω ⊆ boxCut W axis D.leftStop ∩ boxCut W axis D.rightStop := by
    intro z hz
    change z ∈ ((v.trace ω).dropLast.map Dart.head).toFinset at hz
    rw [hv] at hz
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
    have hMem := terminal_dropLast_head_inside vertical ω hd
    exact Finset.mem_inter.mpr ⟨D.transverse_subset_left W axis hMem,D.transverse_subset_right W axis hMem⟩
  have hGapL : D.whole.left < D.transverseLeft-1 := by linarith [D.left_le,D.marginLeft,D.span_pos]
  have hGapR : D.transverseRight+1 < D.whole.right := by linarith [D.right_ge,D.marginRight,D.span_pos]
  have hNearL : D.rightStart < D.transverseLeft-1 := by linarith [D.marginLeft,D.span_pos]
  have hNearR : D.transverseRight+1 < D.leftEnd := by linarith [D.marginRight,D.span_pos]
  have hContactL : OverlapContact ω v lc := by
    refine ⟨crossFrame axis 1,crossFrame_inj axis hUnit one_ne_zero,?_,?_⟩
    · intro d hd t
      rw [hLc] at hd
      have hh := boxTrace_halo hUnit left ω d hd t
      change seedShort axis vertical.dart.tail.toPoint <
          seedShort axis (d.point t) ∧
        seedShort axis (d.point t) < seedShort axis (AxialSeed.terminalExit ω v).toPoint
      rw [hVexit]
      exact ⟨hV.1.trans_lt (D.bottom_margin.trans_le hh.2.2.1),
        hh.2.2.2.trans_lt (D.top_margin.trans_le hV.2)⟩
    · intro d hd t
      rw [hv] at hd
      have hh := boxTrace_halo hUnit vertical ω d hd t
      change 1*seedLong axis left.dart.tail.toPoint < 1*seedLong axis (d.point t) ∧
        1*seedLong axis (d.point t) < 1*seedLong axis (AxialSeed.terminalExit ω lc).toPoint
      rw [hAcl]
      simpa only [one_mul] using
        ⟨hA.1.trans_lt (hGapL.trans_le hh.1),hh.2.1.trans_lt (hNearR.trans_le hA.2)⟩
  have hContactR : OverlapContact ω v rc := by
    refine ⟨crossFrame axis (-1),crossFrame_inj axis hUnit (by norm_num),?_,?_⟩
    · intro d hd t
      rw [hRc] at hd
      have hh := boxTrace_halo hUnit right ω d hd t
      change seedShort axis vertical.dart.tail.toPoint <
          seedShort axis (d.point t) ∧
        seedShort axis (d.point t) < seedShort axis (AxialSeed.terminalExit ω v).toPoint
      rw [hVexit]
      exact ⟨hV.1.trans_lt (D.bottom_margin.trans_le hh.2.2.1),
        hh.2.2.2.trans_lt (D.top_margin.trans_le hV.2)⟩
    · intro d hd t
      rw [hv] at hd
      have hh := boxTrace_halo hUnit vertical ω d hd t
      change -1*seedLong axis right.dart.tail.toPoint < -1*seedLong axis (d.point t) ∧
        -1*seedLong axis (d.point t) < -1*seedLong axis (AxialSeed.terminalExit ω rc).toPoint
      rw [hBcl]
      have hh₀ := hB.2
      have hh₁ := hB.1
      change D.whole.right ≤ seedLong axis right.dart.tail.toPoint at hh₁
      change seedLong axis (AxialSeed.terminalExit ω right).toPoint ≤ D.rightStart at hh₀
      have hu : seedLong axis (d.point t) ≤ D.transverseRight+1 := hh.2.1
      have hl : D.transverseLeft-1 ≤ seedLong axis (d.point t) := hh.1
      exact ⟨by linarith only [hh₁,hu,hGapR], by linarith only [hh₀,hl,hNearL]⟩
  let middlePorts : Set Vertex := {z | D.transverseLeft-1 ≤ seedLong axis z.toPoint ∧
    seedLong axis z.toPoint ≤ D.transverseRight+1}
  have hMiddle := halo_exterior hUnit vertical ω
  have hMid₀ : v.dart.tail ∈ middlePorts := hMiddle.1
  have hMid₁ : AxialSeed.terminalExit ω v ∈ middlePorts := by rw [hVexit]; exact hMiddle.2
  have hLR : Disjoint (LeftGate axis D.whole) (RightGate axis D.whole) := by
    refine Set.disjoint_left.mpr fun z hl hr ↦ ?_
    change seedLong axis z.toPoint ≤ D.whole.left at hl
    change D.whole.right ≤ seedLong axis z.toPoint at hr
    linarith [hGapL,hGapR,D.width]
  have hLV : Disjoint (LeftGate axis D.whole) middlePorts := by
    refine Set.disjoint_left.mpr fun z hl hv ↦ ?_
    exact (hGapL.trans_le hv.1).not_ge hl
  have hRV : Disjoint (RightGate axis D.whole) middlePorts := by
    refine Set.disjoint_left.mpr fun z hr hv ↦ ?_
    exact (hv.2.trans_lt hGapR).not_ge hr
  have hTA : D.span ≤ |seedLong axis v.dart.tail.toPoint -
      seedLong axis (AxialSeed.terminalExit ω lc).toPoint| := by
    rw [hAcl]
    have hA' : D.leftEnd ≤ seedLong axis (AxialSeed.terminalExit ω left).toPoint := hA.2
    rw [abs_sub_comm]
    exact (by linarith only [hA',D.marginRight,hMid₀.2] :
      D.span ≤ seedLong axis (AxialSeed.terminalExit ω left).toPoint -
        seedLong axis v.dart.tail.toPoint).trans (le_abs_self _)
  have hTB : D.span ≤ |seedLong axis v.dart.tail.toPoint -
      seedLong axis (AxialSeed.terminalExit ω rc).toPoint| := by
    rw [hBcl]
    have hB' : seedLong axis (AxialSeed.terminalExit ω right).toPoint ≤ D.rightStart := hB.2
    exact (by linarith only [hB',D.marginLeft,hMid₀.1] :
      D.span ≤ seedLong axis v.dart.tail.toPoint -
        seedLong axis (AxialSeed.terminalExit ω right).toPoint).trans (le_abs_self _)
  have hBA : D.span ≤ |seedLong axis (otherEnd v ω).dart.tail.toPoint -
      seedLong axis (AxialSeed.terminalExit ω lc).toPoint| := by
    rw [otherEnd_tail,hAcl]
    have hA' : D.leftEnd ≤ seedLong axis (AxialSeed.terminalExit ω left).toPoint := hA.2
    rw [abs_sub_comm]
    exact (by linarith only [hA',D.marginRight,hMid₁.2] :
      D.span ≤ seedLong axis (AxialSeed.terminalExit ω left).toPoint -
        seedLong axis (AxialSeed.terminalExit ω v).toPoint).trans (le_abs_self _)
  have hBB : D.span ≤ |seedLong axis (otherEnd v ω).dart.tail.toPoint -
      seedLong axis (AxialSeed.terminalExit ω rc).toPoint| := by
    rw [otherEnd_tail,hBcl]
    have hB' : seedLong axis (AxialSeed.terminalExit ω right).toPoint ≤ D.rightStart := hB.2
    exact (by linarith only [hB',D.marginLeft,hMid₁.1] :
      D.span ≤ seedLong axis (AxialSeed.terminalExit ω v).toPoint -
        seedLong axis (AxialSeed.terminalExit ω right).toPoint).trans (le_abs_self _)
  exact ⟨a,b,v,rfl,rfl,rfl,overlapping_rectangle_extension _ _ ω v a b lc rc
    (LeftGate axis D.whole) (RightGate axis D.whole) middlePorts hA.1 hB.1 hMid₀ hMid₁
    hLR hLV hRV (liftInlet_trace_prefix _ lc _ ω) (liftInlet_trace_prefix _ rc _ ω)
    hOverlap hContactL hContactR axis hUnit D.span hTA hTB hBA hBB⟩

end Lorentz.RectangleElongation
