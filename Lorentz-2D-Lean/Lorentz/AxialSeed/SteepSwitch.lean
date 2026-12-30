module

public import Lorentz.AxialSeed.SurgeryData
public import Lorentz.AxialSeed.TopParity
public import Lorentz.StripSwitch

@[expose] public section

namespace Lorentz.AxialSeed

open Lorentz.Geometry Lorentz.LocalCounts Lorentz.Surgery
open Function

private theorem side_height {s : ℤ} (a : CutStub (steepCut s))
    (h : a.dart.tail.1 = -1 ∨ a.dart.tail.1 = 20*s+1) :
    a.dart.tail.2 ≤ 11*s := by
  have hi := (mem_rectangle_iff_depth .left (20*s) (-s) (11*s) a.dart.head).mp a.head_inside
  change (0 ≤ a.dart.head.1 ∧ a.dart.head.1 ≤ 20*s) ∧
    -s ≤ a.dart.head.2 ∧ a.dart.head.2 ≤ 11*s at hi
  cases hd : a.dart.direction <;> simp_all [Dart.head, Direction.step] <;> omega

private theorem top_last_tail {s : ℤ} {ω : Config} {a : CutStub (steepCut s)}
    (h : (terminalExit ω a).2 = 11*s+1) :
    let d := (successor ω)^[a.exitIndex ω] a.dart
    d.tail.1 = d.head.1 ∧ d.tail.2 = 11*s := by
  let d := (successor ω)^[a.exitIndex ω] a.dart
  have ht := CutStub.iterate_tail_inside a ω _ (a.exitIndex_pos ω) le_rfl
  have hi := (mem_rectangle_iff_depth .left (20*s) (-s) (11*s) d.tail).mp ht
  change (0 ≤ d.tail.1 ∧ d.tail.1 ≤ 20*s) ∧ -s ≤ d.tail.2 ∧ d.tail.2 ≤ 11*s at hi
  change d.head.2 = 11*s+1 at h
  change d.tail.1 = d.head.1 ∧ d.tail.2 = 11*s
  cases hd : d.direction <;> simp_all [Dart.head, Direction.step] <;> omega

private theorem contour_separation : ClosedParitySeparation := by
  intro u p q l r hl hr h
  exact closed_walk_parity_separates hl hr h

/-- Ordered top exits in the same cut force a first surviving interior
contact of the actual left path with the actual, reversed right path. -/
theorem steep_firstContact {s : ℤ} {m : ℝ} {ω : Config}
    (hs : 2 ≤ s) (hm : 3/5 ≤ m) (hm₁ : m ≤ 1)
    {a b : CutStub (steepCut s)} (ha : sideTop s m .left ω a)
    (hb : sideTop s m .right ω b) :
    ∃ c : Arrival,
      contactWith (terminalSites (otherEnd b ω) ω) (indexedArrivals (a.trace ω).dropLast) = some c := by
  let al := (successor ω)^[a.exitIndex ω] a.dart
  let bl := (successor ω)^[b.exitIndex ω] b.dart
  let L := (eraseCutTrace a ω).map Arrival.dart
  let R := (b.trace ω).dropLast
  have hAl := terminal_last a ω
  have hBl := terminal_last b ω
  have hAx : a.dart.tail.1 = -1 := ha.1
  have hBx : b.dart.tail.1 = 20*s+1 := by
    have hh := hb.1
    change 20*s - b.dart.tail.1 = -1 at hh
    omega
  have hAy := side_height a (Or.inl hAx)
  have hBy := side_height b (Or.inr hBx)
  have hAt := top_last_tail ha.2.1
  have hBt := top_last_tail hb.2.1
  have hAxy : al.head = (al.head.1, 11*s+1) := Prod.ext rfl ha.2.1
  have hBxy : bl.tail = (bl.head.1, 11*s) := Prod.ext hBt.1 hBt.2
  have hAstart : a.dart.tail = (-1, a.dart.tail.2) := Prod.ext hAx rfl
  have hBstart : b.dart.tail = (20*s+1, b.dart.tail.2) := Prod.ext hBx rfl
  have hL : EdgeWalk (-1, a.dart.tail.2) (L ++ [al]) (al.head.1, 11*s+1) := by
    rw [← hAstart, ← hAxy]
    exact CutStub.erasedCutTrace_edgeWalk a ω al hAl
  have hR : EdgeWalk (20*s+1, b.dart.tail.2) R (bl.head.1, 11*s) := by
    rw [← hBstart, ← hBxy]
    have hf := edgeWalk_of_followed (b.trace_follows ω) (terminal_head?_eq b ω) hBl
    rw [← List.dropLast_append_getLast? bl (show bl ∈ (b.trace ω).getLast? from hBl)] at hf
    exact hf.split_last.1
  have hLmem (d : Dart) (hd : d ∈ L) : d ∈ (a.trace ω).dropLast := by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hd
    exact arrivals_mem_dart ((eraseCutTrace_sublist a ω).subset hc)
  have hTail {c : CutStub (steepCut s)} {d : Dart} (hd : d ∈ (c.trace ω).dropLast) :
      d = c.dart ∨ d.tail ∈ steepCut s := terminal_tail_mem_or_first c ω (List.dropLast_subset _ hd)
  have hMem (v : Vertex) (hv : v ∈ steepCut s) : (0 ≤ v.1 ∧ v.1 ≤ 20*s) ∧
      -s ≤ v.2 ∧ v.2 ≤ 11*s := (mem_rectangle_iff_depth .left _ _ _ v).mp hv
  have hBelow (d : Dart) (hd : d ∈ L) : d.tail.2 ≤ 11*s ∧ d.head.2 ≤ 11*s := by
    have he := hLmem d hd
    exact ⟨(hTail he).elim (fun h ↦ h ▸ hAy) (fun h ↦ (hMem _ h).2.2),
      (hMem _ (terminal_dropLast_head_inside a ω he)).2.2⟩
  have hCols (d : Dart) (hd : d ∈ L) : d.tail.1 ≤ 20*s+1 := by
    rcases hTail (hLmem d hd) with rfl | hi
    · rw [hAx]; omega
    · have h := (hMem _ hi).1.2
      omega
  have hRinside (d : Dart) (hd : d ∈ R) :
      0 ≤ d.tail.1 ∧ 0 ≤ d.head.1 ∧ d.tail.2 ≤ 11*s ∧ d.head.2 ≤ 11*s := by
    have hH := hMem _ (terminal_dropLast_head_inside b ω hd)
    refine ⟨?_,hH.1.1,?_,hH.2.2⟩
    · rcases hTail hd with rfl | hi
      · rw [hBx]; omega
      · exact (hMem _ hi).1.1
    · exact (hTail hd).elim (fun h ↦ h ▸ hBy) (fun h ↦ (hMem _ h).2.2)
  have hgap := steep_exits_separated hs hm hm₁ ha hb
  change s ≤ al.head.1 - bl.head.1 at hgap
  obtain ⟨d, hd, e, he, hx⟩ := ordered_top_walks_meet contour_separation hL hR hAy
    (terminalExit_memColumn hb.2.1).1 (by omega) (terminalExit_memColumn ha.2.1).2
    hAt.1 hBelow hCols hRinside
  have hmeet : ∃ v : Vertex, (d.tail = v ∨ d.head = v) ∧ (e.tail = v ∨ e.head = v) := by
    rcases hx with h | h | h | h
    · exact ⟨d.tail, Or.inl rfl, Or.inl h.symm⟩
    · exact ⟨d.tail, Or.inl rfl, Or.inr h.symm⟩
    · exact ⟨d.head, Or.inr rfl, Or.inl h.symm⟩
    · exact ⟨d.head, Or.inr rfl, Or.inr h.symm⟩
  obtain ⟨v, hvL, hvR⟩ := hmeet
  have hvx : 0 ≤ v.1 := hvR.elim (fun h ↦ h ▸ (hRinside e he).1)
    (fun h ↦ h ▸ (hRinside e he).2.1)
  have hvy : v.2 ≤ 11*s := hvR.elim (fun h ↦ h ▸ (hRinside e he).2.2.1)
    (fun h ↦ h ▸ (hRinside e he).2.2.2)
  have hsne : v ≠ (-1, a.dart.tail.2) := fun h ↦ by rw [h] at hvx; omega
  have hene : v ≠ al.head := fun h ↦ by rw [h, hAxy] at hvy; omega
  obtain ⟨f,hf,hfv⟩ := hL.incident_head hsne ⟨d,hd,hvL⟩
  have hfL : f ∈ L := by
    rcases List.mem_append.mp hf with hm | hm
    · exact hm
    · exact (hene ((List.mem_singleton.mp hm ▸ hfv).symm)).elim
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hfL
  have hvin : v ∈ steepCut s := hfv ▸ terminal_dropLast_head_inside a ω (hLmem _ hfL)
  have he' : e.reverse ∈ (otherEnd b ω).trace ω := by
    rw [trace_otherEnd]
    exact List.mem_map.mpr ⟨e,List.mem_reverse.mpr (List.dropLast_subset _ he),rfl⟩
  have hvR' : e.reverse.tail = v ∨ e.reverse.head = v := by
    rw [Dart.head_reverse]
    exact hvR.symm
  have hcsite : c.site ∈ terminalSites (otherEnd b ω) ω := by
    change c.dart.head ∈ _
    rw [hfv]
    exact terminalSites_of_incident _ _ hvin ⟨e.reverse,he',hvR'⟩
  unfold contactWith
  cases hh : firstContact (fun v ↦ decide (v ∈ terminalSites (otherEnd b ω) ω))
      (erase Arrival.site (indexedArrivals (a.trace ω).dropLast)) with
  | none =>
    have hn := List.find?_eq_none.mp hh c hc
    simp [hcsite] at hn
  | some c => exact ⟨c,rfl⟩

private theorem last_append_two (l r : List Dart) (a b : Dart) :
    (l ++ a :: b :: r).getLast? = (b :: r).getLast? := by
  have h : (b :: r).getLast? ≠ none := by simp
  simp only [List.getLast?_append, List.getLast?_cons_cons]
  cases hh : (b :: r).getLast? with
  | none => exact (h hh).elim
  | some d => rfl

/-- Switching the first surviving contact joins the two side inlets and
leaves the two ordered top ports as one long terminal return. -/
theorem steep_oneSwitch {s : ℤ} {m : ℝ} {ω : Config}
    (hs : 2 ≤ s) (hm : 3/5 ≤ m) (hm₁ : m ≤ 1)
    {a b : CutStub (steepCut s)} (ha : sideTop s m .left ω a)
    (hb : sideTop s m .right ω b) : Nonempty (AxialSwitch ω a b) := by
  let rb := otherEnd b ω
  have hBx : b.dart.tail.1 = 20*s+1 := by
    have hh := hb.1
    change 20*s - b.dart.tail.1 = -1 at hh
    omega
  have hAy := side_height a (Or.inl ha.1)
  have hrby : rb.dart.tail.2 = 11*s+1 := hb.2.1
  have hne : a ≠ rb := fun h ↦ by rw [h, hrby] at hAy; omega
  have hrev : a ≠ reverseStub rb ω := by
    change a ≠ otherEnd (otherEnd b ω) ω
    rw [otherEnd_otherEnd]
    intro h
    have he : a.dart.tail.1 = -1 := ha.1
    rw [h, hBx] at he
    omega
  obtain ⟨c,hc⟩ := steep_firstContact hs hm hm₁ ha hb
  obtain ⟨d,pre,post,before,rest,_,hA,hB,h⟩ :=
    firstContact_terminal_switch_with_inverse a rb ω c hc (terminalSupports_disjoint ω a rb hne hrev)
  obtain ⟨hp,hA',hB',hi⟩ := h
  let p := crossPairing (ω c.site) c.dart.direction.opposite d.direction.opposite
  let out := switch ω c.site p
  have haexit : terminalExit out a = b.dart.tail := by
    have he := congrArg List.getLast? hA'
    rw [last_append_two, ← last_append_two before post d, ← hB, trace_otherEnd,
      List.getLast?_map, List.getLast?_reverse, terminal_head?_eq, Option.map_some,
      terminal_last] at he
    exact (congrArg Dart.head (Option.some.inj he)).trans (Dart.head_reverse _)
  have hbexit : terminalExit out rb = terminalExit ω a := by
    have he := congrArg List.getLast? hB'
    rw [last_append_two, ← last_append_two pre rest c.dart, ← hA,
      terminal_last, terminal_last] at he
    exact congrArg Dart.head (Option.some.inj he)
  have hin : c.site ∈ steepCut s := by
    have hkeep : c ∈ eraseCutTrace a ω := List.mem_of_find?_eq_some hc
    exact terminal_dropLast_head_inside a ω
      (arrivals_mem_dart ((eraseCutTrace_sublist a ω).subset hkeep))
  refine ⟨⟨c.site, hin, p, hp, ⟨ha.1, haexit ▸ hBx⟩, ⟨hrby, hbexit ▸ ha.2.1, ?_⟩, hi⟩⟩
  rw [hbexit]
  exact steep_exits_separated hs hm hm₁ ha hb

end Lorentz.AxialSeed
