module

public import Lorentz.RectangleElongation.LeftoverSpan
public import Lorentz.ExposureSwitchCap

@[expose] public section

namespace Lorentz.RectangleElongation

open Classical Function Lorentz.LocalCounts Lorentz.Surgery

/-- A labelled output determines the stopped inlet of each leftover once
their side assignments are given. -/
noncomputable def sideDecoder {whole left right : Finset Vertex} (hL : left ⊆ whole)
    (hR : right ⊆ whole) (top bottom joined : CutStub whole) (out : Config) : Finset Config :=
  if hTop : top.dart.head ∈ left then
    if hBottom : bottom.dart.head ∈ right then
      elongationCandidates top joined (clipExterior hL top hTop) (clipExterior hR bottom hBottom) out
    else ∅
  else ∅

theorem sideDecoder_card_le {whole left right : Finset Vertex} (hL : left ⊆ whole)
    (hR : right ⊆ whole) (top bottom joined : CutStub whole) (out : Config) :
    (sideDecoder hL hR top bottom joined out).card ≤ 4 := by
  unfold sideDecoder
  split
  · split
    · exact elongationCandidates_card_le _ _ _ _ _
    · simp
  · simp

/-- Necessary information besides the field and the joined left inlet
consists of the two oriented long leftovers. The two orders of the
first contact are both enumerated. -/
noncomputable def rectangleDecoder {whole left right : Finset Vertex} (hL : left ⊆ whole)
    (hR : right ⊆ whole) (top bottom joined : CutStub whole) (out : Config) : Finset Config :=
  sideDecoder hL hR top bottom joined out ∪
    sideDecoder hR hL top bottom (otherEnd joined out) out

theorem rectangleDecoder_card_le {whole left right : Finset Vertex} (hL : left ⊆ whole)
    (hR : right ⊆ whole) (top bottom joined : CutStub whole) (out : Config) :
    (rectangleDecoder hL hR top bottom joined out).card ≤ 8 :=
  (Finset.card_union_le _ _).trans (Nat.add_le_add
    (sideDecoder_card_le hL hR top bottom joined out)
    (sideDecoder_card_le hR hL top bottom (otherEnd joined out) out))

theorem ClippedOutput.mem_sideDecoder {whole left right : Finset Vertex} {ω : Config}
    {v a b : CutStub whole} {localA : CutStub left} {localB : CutStub right}
    {p : ClippedSplice ω v a b localA localB} (out : ClippedOutput p)
    (hL : left ⊆ whole) (hR : right ⊆ whole) :
    ω ∈ sideDecoder hL hR v (otherEnd v ω) a p.splice.output := by
  have hTop : v.dart.head ∈ left := out.top_start ▸ out.top.head_inside
  have hBottom : (otherEnd v ω).dart.head ∈ right := out.bottom_start ▸ out.bottom.head_inside
  have hT : clipExterior hL v hTop = out.top := stub_eq_of_dart_eq out.top_start.symm
  have hB : clipExterior hR (otherEnd v ω) hBottom = out.bottom :=
    stub_eq_of_dart_eq out.bottom_start.symm
  rw [sideDecoder,dite_eq_left hTop,dite_eq_left hBottom,hT,hB]
  exact out.stopped.recovers

end Lorentz.RectangleElongation
