module

public import Lorentz.BlankArms
public import Lorentz.SeedLattice

@[expose] public section

namespace Lorentz.Exposure

open Lorentz.Geometry Lorentz.Surgery Function
open unitInterval

def enteringSide : Axis → RectSide
  | .horizontal => .left
  | .vertical => .bottom

def exitingSide : Axis → RectSide
  | .horizontal => .right
  | .vertical => .top

private theorem coord_step_le (axis : Axis) (d : Dart) :
    axis.coord d.head.toPoint ≤ axis.coord d.tail.toPoint + 1 := by
  rcases d with ⟨⟨x,y⟩,d⟩
  cases axis <;> cases d <;> simp [Axis.coord,Dart.head,Vertex.toPoint,Direction.step]

/-- A path through the narrow center of a tile can be clipped to a genuine
terminal crossing. The two end stubs then fall in the actual windows. -/
theorem NominationSquare.capture_centered_terminal (Q : NominationSquare) (axis : Axis)
    (ω : Config) {outer : Finset Vertex} (src : CutStub outer) (last : Dart)
    (hLast : (src.trace ω).getLast? = some last) (hWidth : 1 < Q.size)
    (hStart : axis.coord src.dart.tail.toPoint ≤
      (Q.rectangle.sideLine (enteringSide axis)).level)
    (hEnd : (Q.rectangle.sideLine (exitingSide axis)).level ≤
      axis.coord last.head.toPoint)
    (hNarrow : ∀ d ∈ src.trace ω, ∀ t : I,
      |axis.other.coord (d.point t) - axis.other.coord Q.center| ≤ Q.size / 80) :
    ∃ dest : CutStub Q.rectangle.vertices,
      (dest.trace ω).Sublist (src.trace ω) ∧
      Q.inWindow (enteringSide axis) dest ∧
      Q.inWindow (exitingSide axis) (LocalCounts.otherEnd dest ω) ∧
      ∀ d ∈ dest.trace ω, ∀ t : I,
        |axis.other.coord (d.point t) - axis.other.coord Q.center| ≤ Q.size / 80 := by
  let R := Q.rectangle
  let lo := (R.sideLine (enteringSide axis)).level
  let hi := (R.sideLine (exitingSide axis)).level
  let lowerSide := R.sideLine (enteringSide axis.other)
  let upperSide := R.sideLine (exitingSide axis.other)
  let l := src.trace ω
  let V (i : ℕ) := ((successor ω)^[i] src.dart).tail
  let f (i : ℕ) := axis.coord (V i).toPoint
  have hspan : hi - lo = Q.size := by cases axis <;> first | exact Q.width | exact Q.height
  have hmid : axis.other.coord Q.center = (lowerSide.level + upperSide.level) / 2 := by
    cases axis <;> rfl
  have hcrossSpan : upperSide.level - lowerSide.level = Q.size := by
    cases axis <;> first | exact Q.width | exact Q.height
  have hlastV : last.head = V l.length := by
    have hj : l.length - 1 < l.length := by simp [l,CutStub.trace_length]
    have hk : l[l.length-1] = last := by
      change l.getLast? = some last at hLast
      rwa [List.getLast?_eq_getElem?,List.getElem?_eq_getElem hj,Option.some.injEq] at hLast
    change (src.trace ω)[l.length-1] = last at hk
    rw [src.trace_getElem] at hk
    rw [← hk,show l.length = (l.length-1)+1 by omega]
    simp [V,iterate_succ_apply',successor_tail]
  have hwidth' : lo + 1 < hi := by linarith
  have hstep (i : ℕ) : f (i+1) ≤ f i + 1 := by
    simp only [f,V,iterate_succ_apply',successor_tail]
    exact coord_step_le axis _
  have hZero : f 0 ≤ lo := hStart
  have hLast' : hi ≤ f l.length := by
    change hi ≤ axis.coord (V l.length).toPoint
    rw [← hlastV]
    exact hEnd
  have hPerp (i : ℕ) (hi' : i ≤ l.length) :
      |axis.other.coord (V i).toPoint - axis.other.coord Q.center| ≤ Q.size / 80 := by
    rcases hi'.eq_or_lt with he | hl
    · have hml : last ∈ src.trace ω := List.mem_of_getLast? hLast
      rw [he,← hlastV]
      simpa [Dart.point] using hNarrow last hml 1
    · have hm : ((successor ω)^[i] src.dart) ∈ src.trace ω := by
        change i < (src.trace ω).length at hl
        rw [← CutStub.trace_getElem src ω (hi := hl)]
        exact List.getElem_mem hl
      simpa [Dart.point,V] using hNarrow _ hm 0
  have hinside (i : ℕ) (hi' : i ≤ l.length) : V i ∈ R.vertices ↔ lo < f i ∧ f i < hi := by
    have hn := abs_le.mp (hPerp i hi')
    rw [hmid] at hn
    have hh : lowerSide.level < axis.other.coord (V i).toPoint ∧
        axis.other.coord (V i).toPoint < upperSide.level := by
      constructor <;> linarith [hn.1,hn.2,Q.size_pos]
    rw [R.mem_vertices]
    cases axis
    · exact ⟨fun h ↦ h.1,fun h ↦ ⟨h,hh⟩⟩
    · exact ⟨fun h ↦ h.2,fun h ↦ ⟨hh,h⟩⟩
  obtain ⟨a,i,j,hij,hj,hTrace,hDart,haI,haO,hbI,hbO⟩ :=
    capture_projected_terminal ω src.dart l (terminal_head?_eq src ω) (src.trace_follows ω)
      R.vertices f lo hi 1 hstep hwidth' (by linarith) hZero hLast' hinside
  have hsub : (a.trace ω).Sublist (src.trace ω) :=
    hTrace ▸ (List.take_sublist _ _).trans (List.drop_sublist _ _)
  have hTube (d : Dart) (hd : d ∈ a.trace ω) (t : I) := hNarrow d (hsub.subset hd) t
  have hLoAxis : (R.sideLine (enteringSide axis)).axis = axis := by
    cases axis
    · exact R.left_axis
    · exact R.bottom_axis
  have hHiAxis : (R.sideLine (exitingSide axis)).axis = axis := by
    cases axis
    · exact R.right_axis
    · exact R.top_axis
  have window {s : RectSide} {d : CutStub R.vertices} (haxis : (R.sideLine s).axis = axis)
      (htube : ∀ t : I, |axis.other.coord (d.dart.point t) - axis.other.coord Q.center| ≤ Q.size / 80)
      (hgate : (R.sideLine s).Straddles d.dart) : Q.inWindow s d := by
    obtain ⟨t,ht,hEq⟩ := ((R.sideLine s).straddles_iff_exists_crossing d.dart).mp hgate
    have htube' := htube ⟨t,ht.1.le,ht.2.le⟩
    have hc := abs_le.mp htube'
    rw [hmid] at hc
    have hparallel : lowerSide.level < axis.other.coord (d.dart.point t) ∧
        axis.other.coord (d.dart.point t) < upperSide.level := by
      constructor <;> linarith [hc.1,hc.2,Q.size_pos]
    refine ⟨t,ht,⟨hEq,?_⟩,?_⟩
    all_goals
      cases s <;> cases axis <;>
        simp only [ShiftedRectangle.sideLine,R.left_axis,R.right_axis,R.bottom_axis,R.top_axis] at haxis
    all_goals
      first
      | contradiction
      | exact hparallel
      | exact htube'
  have haTail : axis.coord a.dart.tail.toPoint ≤ lo := by rw [hDart]; exact haO
  have haHead : lo < axis.coord a.dart.head.toPoint := by
    rw [hDart,← successor_tail,← iterate_succ_apply' (successor ω) i src.dart]
    exact haI
  have haLattice : axis.coord a.dart.tail.toPoint ≠ lo := by
    have h := (R.sideLine (enteringSide axis)).nonintegral
    cases axis <;> first | exact h a.dart.tail.1 | exact h a.dart.tail.2
  let b := LocalCounts.otherEnd a ω
  have hlastB := lastOutward_eq a ω
  change (a.trace ω).getLast? = some b.dart.reverse at hlastB
  have hbMem : b.dart.reverse ∈ a.trace ω := List.mem_of_getLast? hlastB
  have hBIdx : j-i-1 < (a.trace ω).length := by rw [hTrace,dartInterval_length _ hj]; omega
  have hBDart : b.dart.reverse = (a.trace ω)[j-i-1] := by
    rw [List.getLast?_eq_getElem?,show (a.trace ω).length-1 = j-i-1 by
      rw [hTrace,dartInterval_length _ hj], List.getElem?_eq_getElem hBIdx] at hlastB
    exact (Option.some.inj hlastB).symm
  have hBIter : b.dart.reverse = (successor ω)^[j-1] src.dart := by
    calc
      _ = (a.trace ω)[j-i-1] := hBDart
      _ = (dartInterval l i j)[j-i-1]'(by rw [← hTrace]; exact hBIdx) := by
        apply List.getElem_of_eq hTrace
      _ = _ := by
        rw [dartInterval_getElem _ hj,
          follows_getElem_iterate ω src.dart l (terminal_head?_eq src ω) (src.trace_follows ω)]
        rw [show i + (j-i-1) = j-1 by omega]
  have hBTail : hi ≤ axis.coord b.dart.tail.toPoint := by
    rw [← Dart.head_reverse b.dart,hBIter,← successor_tail,
      ← iterate_succ_apply' (successor ω) (j-1) src.dart,show (j-1).succ = j by omega]
    exact hbO
  have hBHead : axis.coord b.dart.head.toPoint < hi := by
    change axis.coord b.dart.reverse.tail.toPoint < hi
    rw [hBIter]
    exact hbI
  have hbLattice : axis.coord b.dart.tail.toPoint ≠ hi := by
    have h := (R.sideLine (exitingSide axis)).nonintegral
    cases axis <;> first | exact h b.dart.tail.1 | exact h b.dart.tail.2
  have hbt (t : I) :
      |axis.other.coord (b.dart.point t) - axis.other.coord Q.center| ≤ Q.size / 80 := by
    let t' : I := ⟨1-(t : ℝ),by constructor <;> linarith [t.property.1,t.property.2]⟩
    have he : b.dart.reverse.point (t' : ℝ) = b.dart.point (t : ℝ) := by
      exact b.dart.point_reverse (t : ℝ)
    exact he ▸ hTube _ hbMem t'
  refine ⟨a,hsub, window hLoAxis (hTube a.dart ?_) ?_,window hHiAxis hbt ?_,hTube⟩
  · exact List.mem_of_head? (terminal_head?_eq a ω)
  · unfold CutLine.Straddles
    rw [hLoAxis]
    exact Or.inl ⟨lt_of_le_of_ne haTail haLattice,haHead⟩
  · unfold CutLine.Straddles
    rw [hHiAxis]
    exact Or.inr ⟨hBHead,lt_of_le_of_ne hBTail (Ne.symm hbLattice)⟩

end Lorentz.Exposure
