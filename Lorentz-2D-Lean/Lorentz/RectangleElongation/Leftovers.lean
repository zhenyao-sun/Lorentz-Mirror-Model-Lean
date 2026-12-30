module

public import Lorentz.RectangleElongation.ArrivalCuts
import Mathlib.Tactic

@[expose] public section

namespace Lorentz.RectangleElongation

open Classical Function Lorentz.Geometry Lorentz.LocalCounts Lorentz.Surgery

/-- Cut a full exterior inlet back to a side window that contains
its first inward vertex. -/
def clipExterior {whole side : Finset Vertex} (hSub : side ⊆ whole)
    (a : CutStub whole) (hHead : a.dart.head ∈ side) : CutStub side :=
  ⟨a.dart,hHead,fun h ↦ a.tail_outside (hSub h)⟩

theorem trace_of_clipped_prefix {side whole : Finset Vertex} (old : CutStub whole)
    (hSub : side ⊆ whole) (hHead : old.dart.head ∈ side) (ω : Config) (l : List Dart)
    (hp : l.IsPrefix (old.trace ω))
    (hInside : ∀ d ∈ l.dropLast, d.head ∈ side)
    (hExit : ∃ d ∈ l.getLast?, d.head ∉ side) :
    (clipExterior hSub old hHead).trace ω = l := by
  obtain ⟨rest, htrace⟩ := hp
  have hne : l ≠ [] := by
    intro h
    simp [h] at hExit
  have hf := old.trace_follows ω
  rw [← htrace] at hf
  have hFirst : l.head? = some old.dart := by
    have h := terminal_head?_eq old ω
    rw [← htrace,List.head?_append] at h
    cases l with
    | nil => exact (hne rfl).elim
    | cons d l => simpa using h
  symm
  apply eq_cutTrace_of_follows_exit (clipExterior hSub old hHead) ω l hFirst (List.isChain_append.mp hf).1 _ hExit
  intro i hi
  have hi' : i < l.dropLast.length := by simp; omega
  exact hInside _ (by rw [← List.getElem_dropLast hi']; exact List.getElem_mem _)

private theorem first_read {inside : Finset Vertex} (a : CutStub inside) (ω : Config) :
    a.dart ∈ (a.trace ω).dropLast := by
  have hpos : 0 < (a.trace ω).dropLast.length := by
    simp [a.exitIndex_pos ω]
  have he : (a.trace ω).dropLast[0] = a.dart := by
    rw [List.getElem_dropLast,a.trace_getElem]
    rfl
  exact he ▸ List.getElem_mem hpos

private theorem last_tail_is_read {inside : Finset Vertex} (a : CutStub inside) (ω : Config) :
    ∃ d ∈ (a.trace ω).dropLast, d.head = (otherEnd a ω).dart.head := by
  let i := a.exitIndex ω - 1
  have hi : i < (a.trace ω).dropLast.length := by
    simp [i]
    have hp := a.exitIndex_pos ω
    omega
  let d := (a.trace ω).dropLast[i]
  refine ⟨d,List.getElem_mem hi,?_⟩
  have hidx : a.exitIndex ω = i + 1 := by
    dsimp [i]
    have hp := a.exitIndex_pos ω
    omega
  change d.head = (((successor ω)^[a.exitIndex ω] a.dart).reverse).head
  rw [Dart.head_reverse,hidx,iterate_succ_apply',successor_tail]
  dsimp [d]
  rw [List.getElem_dropLast,a.trace_getElem]

/-- Output stops built from the full traces. Their length witnesses are
actual prefixes to the original side gates. -/
structure ClippedOutput {whole left right : Finset Vertex} {ω : Config}
    {v a b : CutStub whole} {localA : CutStub left} {localB : CutStub right}
    (p : ClippedSplice ω v a b localA localB) where
  top : CutStub left
  bottom : CutStub right
  top_start : top.dart = v.dart
  bottom_start : bottom.dart = (otherEnd v ω).dart
  stopped : StoppedReplay p.splice localA top localB bottom
  top_prefix : (top.trace p.splice.output).IsPrefix (v.trace p.splice.output)
  bottom_prefix : (bottom.trace p.splice.output).IsPrefix ((otherEnd v ω).trace p.splice.output)
  top_gate : (top.trace p.splice.output).getLast? = (localA.trace ω).getLast?
  bottom_gate : (bottom.trace p.splice.output).getLast? = (localB.trace ω).getLast?
  exit_stub : otherEnd a p.splice.output = b
  exit_eq : AxialSeed.terminalExit p.splice.output a = b.dart.tail

private theorem reverse_b_pair_tail {whole : Finset Vertex} {ω ω' : Config}
    (v bRev : CutStub whole) (pre pre' tail : List Dart) (d e : Dart) (ht : tail ≠ [])
    (hv : v.trace ω = pre ++ d :: tail) (hb : bRev.trace ω' = pre' ++ e :: tail) :
    otherEnd bRev ω' = otherEnd v ω := by
  have hlast := terminalParts_last bRev v ht hb hv
  have he := Option.some.inj ((AxialSeed.terminal_last bRev ω').symm.trans
    (hlast.trans (AxialSeed.terminal_last v ω)))
  exact stub_eq_of_dart_eq (congrArg Dart.reverse he)

private theorem read_reverse_suffix {whole : Finset Vertex} {ω : Config} (v : CutStub whole)
    (pre tail : List Dart) (y : Dart) (ht : tail ≠ [])
    (htrace : v.trace ω = pre ++ y :: tail) :
    ∀ d ∈ tail.reverse.map Dart.reverse, d.head ∈ terminalSites v ω := by
  intro d hd
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hd
  have htail : e.tail ∈ (v.trace ω).tail.map Dart.tail := by
    rw [htrace]
    have hne : tail ≠ [] := ht
    have he' := List.mem_reverse.mp he
    cases pre with
    | nil => exact List.mem_map_of_mem he'
    | cons f pre =>
      exact List.mem_map_of_mem (List.mem_append_right _ (List.mem_cons_of_mem _ he'))
  rw [terminalSites_tail,Dart.head_reverse]
  exact List.mem_toFinset.mpr htail

/-- The extension cut includes both transverse endpoints and never cuts
its interior. The two leftovers can therefore be read from those
endpoints up to the original side gates in both physical fields. -/
theorem ClippedSplice.make_outputs {whole left right : Finset Vertex} {ω : Config}
    {v a b : CutStub whole} {localA : CutStub left} {localB : CutStub right}
    (p : ClippedSplice ω v a b localA localB)
    (hLeft : left ⊆ whole) (hRight : right ⊆ whole)
    (hV : terminalSites v ω ⊆ left ∩ right) : Nonempty (ClippedOutput p) := by
  let c := p.splice
  let vb := otherEnd v ω
  let br := otherEnd b ω
  let mid := switch ω c.vSecond.head c.secondPairing
  have hvIn : v.dart.head ∈ terminalSites v ω :=
    List.mem_toFinset.mpr (List.mem_map_of_mem (first_read v ω))
  obtain ⟨d,hd,hvb⟩ := last_tail_is_read v ω
  have hbIn : vb.dart.head ∈ terminalSites v ω :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨d,hd,hvb⟩)
  let top := clipExterior hLeft v (Finset.mem_inter.mp (hV hvIn)).1
  let bottom := clipExterior hRight vb (Finset.mem_inter.mp (hV hbIn)).2
  obtain ⟨_,_,hVo,hAo,hBo,_,hBr⟩ := c.traces
  have hVpart : v.trace ω =
      (c.vBefore ++ c.vFirst :: c.vMiddle) ++ c.vSecond :: c.vAfter := by
    rw [c.vTrace]
    simp [List.append_assoc]
  have hvb_out : (otherEnd br c.output) = vb :=
    reverse_b_pair_tail v br _ _ _ _ _ c.vAfter_ne hVpart hBo
  have hBom : br.trace mid = c.bBefore ++ c.bAt :: c.vAfter := by
    change br.trace (switch ω c.vSecond.head c.secondPairing) = _
    rw [← c.undoFirst,hBr,hBo]
  have hvb_mid : (otherEnd br mid) = vb :=
    reverse_b_pair_tail v br _ _ _ _ _ c.vAfter_ne hVpart hBom
  have hBottomOut : vb.trace c.output =
      c.vAfter.reverse.map Dart.reverse ++ c.bAt.reverse :: c.bBefore.reverse.map Dart.reverse := by
    rw [← hvb_out,trace_otherEnd,hBo]
    simp [List.reverse_append,List.append_assoc]
  have hBottomMid : vb.trace mid =
      c.vAfter.reverse.map Dart.reverse ++ c.bAt.reverse :: c.bBefore.reverse.map Dart.reverse := by
    rw [← hvb_mid,trace_otherEnd,hBom]
    simp [List.reverse_append,List.append_assoc]
  let lTop := c.vBefore ++ c.vFirst :: p.aTail
  let lBottom := c.vAfter.reverse.map Dart.reverse ++ c.bAt.reverse :: p.bTail
  obtain ⟨atRest,hAtRest⟩ := p.aTail_prefix
  obtain ⟨btRest,hBtRest⟩ := p.bTail_prefix
  have hTopPrefix : lTop.IsPrefix (v.trace c.output) := by
    refine ⟨atRest,?_⟩
    rw [hVo,← hAtRest]
    simp [lTop,List.append_assoc]
  have hBottomPrefix : lBottom.IsPrefix (vb.trace c.output) := by
    refine ⟨btRest,?_⟩
    rw [hBottomOut,← hBtRest]
    simp [lBottom,List.append_assoc]
  have hBottomPrefixMid : lBottom.IsPrefix (vb.trace mid) := by
    rw [hBottomMid,← hBottomOut]
    exact hBottomPrefix
  have hTopGate : lTop.getLast? = (localA.trace ω).getLast? := by
    rw [p.aLocal]
    cases hTail : p.aTail with
    | nil => exact (p.aTail_ne hTail).elim
    | cons e t =>
      simp only [lTop,hTail,List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.getLast?_cons_cons]
  have hBottomGate : lBottom.getLast? = (localB.trace ω).getLast? := by
    rw [p.bLocal]
    simp only [lBottom,List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    rfl
  have hlExit : ∃ e ∈ lTop.getLast?, e.head ∉ left := by
    rw [hTopGate]
    exact terminal_last_head_outside localA ω
  have hrExit : ∃ e ∈ lBottom.getLast?, e.head ∉ right := by
    rw [hBottomGate]
    exact terminal_last_head_outside localB ω
  have hlInside : ∀ d ∈ lTop.dropLast, d.head ∈ left := by
    intro d hd
    have hd' : d ∈ c.vBefore ++ [c.vFirst] ∨ d ∈ p.aTail.dropLast := by
      generalize he : p.aTail = tail at hd ⊢
      cases tail with
      | nil => exact (p.aTail_ne he).elim
      | cons a l => simpa [lTop,he,List.dropLast_append_cons,List.dropLast_cons_cons,
          or_assoc] using hd
    rcases hd' with hd | hd
    · have hm : d ∈ (v.trace ω).dropLast := by
        rw [c.vTrace,List.dropLast_append_cons,List.dropLast_cons_of_ne_nil (by simp)]
        rcases List.mem_append.mp hd with hd | hd
        · exact List.mem_append_left _ hd
        · exact List.mem_append_right _ (List.mem_cons.mpr (Or.inl (List.mem_singleton.mp hd)))
      exact (Finset.mem_inter.mp (hV (List.mem_toFinset.mpr (List.mem_map_of_mem hm)))).1
    · have hm : d ∈ (localA.trace ω).dropLast := by
        rw [p.aLocal]
        cases he : p.aTail with
        | nil => exact (p.aTail_ne he).elim
        | cons e l =>
          rw [List.dropLast_append_cons,List.dropLast_cons_cons]
          exact List.mem_append_right _ (List.mem_cons_of_mem _ (he ▸ hd))
      exact terminal_dropLast_head_inside localA ω hm
  have hrInside : ∀ d ∈ lBottom.dropLast, d.head ∈ right := by
    intro d hd
    change d ∈ (c.vAfter.reverse.map Dart.reverse ++ c.bAt.reverse :: p.bTail).dropLast at hd
    rw [List.dropLast_append_cons] at hd
    rcases List.mem_append.mp hd with hd | hd
    · exact (Finset.mem_inter.mp (hV (read_reverse_suffix (v := v) (pre := (c.vBefore ++ c.vFirst :: c.vMiddle))
        (tail := c.vAfter) (y := c.vSecond) c.vAfter_ne hVpart d hd))).2
    · apply terminal_dropLast_head_inside localB ω
      rw [p.bLocal,List.dropLast_append_cons]
      exact List.mem_append_right _ hd
  have hTop : top.trace c.output = lTop :=
    trace_of_clipped_prefix v hLeft _ _ _ hTopPrefix hlInside hlExit
  have hBOut : bottom.trace c.output = lBottom :=
    trace_of_clipped_prefix vb hRight _ _ _ hBottomPrefix hrInside hrExit
  have hBMid : bottom.trace mid = lBottom :=
    trace_of_clipped_prefix vb hRight _ _ _ hBottomPrefixMid hrInside hrExit
  have hExitStub : otherEnd a c.output = b := by
    have hlast : (a.trace c.output).getLast? = (br.trace ω).getLast? := by
      have hh : a.trace c.output = (c.aBefore ++ c.aAt :: c.vMiddle) ++ c.vSecond :: c.bAfter := by
        simpa [List.append_assoc] using hAo
      exact terminalParts_last a br c.bAfter_ne hh c.bTrace
    have he : otherEnd a c.output = otherEnd br ω := by
      apply stub_eq_of_dart_eq
      have hd := Option.some.inj ((AxialSeed.terminal_last a c.output).symm.trans
        (hlast.trans (AxialSeed.terminal_last br ω)))
      exact congrArg Dart.reverse hd
    exact he.trans (otherEnd_otherEnd b ω)
  have hExit : AxialSeed.terminalExit c.output a = b.dart.tail := congrArg (fun z ↦ z.dart.tail) hExitStub
  refine ⟨⟨top,bottom,rfl,rfl,?_,?_,?_,?_,?_,hExitStub,hExit⟩⟩
  · exact ⟨p.aTail,p.bTail,p.aTail_ne,p.aTail_prefix,p.aLocal,p.bLocal,hTop,hBMid,
      p.firstContact,p.secondContact⟩
  · rwa [hTop]
  · rwa [hBOut]
  · exact (congrArg List.getLast? hTop).trans hTopGate
  · exact (congrArg List.getLast? hBOut).trans hBottomGate

end Lorentz.RectangleElongation
