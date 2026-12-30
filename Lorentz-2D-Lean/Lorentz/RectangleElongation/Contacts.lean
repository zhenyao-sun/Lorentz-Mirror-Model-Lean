module

public import Lorentz.TiltedRouteJoint
public import Lorentz.AxialSeed.Boundary
import Mathlib.Tactic

@[expose] public section

namespace Lorentz.RectangleElongation

open Classical Function Lorentz.Geometry Lorentz.Surgery unitInterval

private theorem interior_contact_of_incident {inside : Finset Vertex} (a : CutStub inside)
    (ω : Config) (last : Dart) (hLast : (a.trace ω).getLast? = some last)
    {v : Vertex} (hStart : v ≠ a.dart.tail) (hEnd : v ≠ last.head)
    (h : ∃ d ∈ a.trace ω, d.tail = v ∨ d.head = v) : v ∈ terminalSites a ω := by
  have hwalk := edgeWalk_of_followed (a.trace_follows ω) (terminal_head?_eq a ω) hLast
  obtain ⟨d, hd, hv⟩ := hwalk.incident_head hStart h
  have htrace := List.dropLast_append_getLast? last (show last ∈ (a.trace ω).getLast? from hLast)
  rw [← htrace, List.mem_append] at hd
  rcases hd with hd | hd
  · exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨d,hd,hv⟩)
  · rw [List.mem_singleton.mp hd] at hv
    exact (hEnd hv.symm).elim

/-- A side path ends on its own interior cut. Strict bracketing excludes
all four exterior endpoints, so erasing the transverse path still gives a
contact with the actual stopped side path. The two cuts can differ. -/
theorem clipped_transverse_firstContact {full side : Finset Vertex}
    (vertical : CutStub full) (arm : CutStub side) (ω : Config)
    (frame : C(Point, ℂ)) (hinj : Injective frame)
    (hx : ∀ d ∈ arm.trace ω, ∀ t : I,
      (frame vertical.dart.tail.toPoint).re < (frame (d.point t)).re ∧
        (frame (d.point t)).re < (frame (AxialSeed.terminalExit ω vertical).toPoint).re)
    (hy : ∀ d ∈ vertical.trace ω, ∀ t : I,
      (frame arm.dart.tail.toPoint).im < (frame (d.point t)).im ∧
        (frame (d.point t)).im < (frame (AxialSeed.terminalExit ω arm).toPoint).im) :
    ∃ c : Arrival,
      contactWith (terminalSites arm ω) (indexedArrivals (vertical.trace ω).dropLast) = some c := by
  let vl := (successor ω)^[vertical.exitIndex ω] vertical.dart
  let al := (successor ω)^[arm.exitIndex ω] arm.dart
  let L := (eraseCutTrace vertical ω).map Arrival.dart ++ [vl]
  have hVlast := AxialSeed.terminal_last vertical ω
  have hAlast := AxialSeed.terminal_last arm ω
  have hV : EdgeWalk vertical.dart.tail L vl.head :=
    CutStub.erasedCutTrace_edgeWalk vertical ω vl hVlast
  have hA := edgeWalk_of_followed (arm.trace_follows ω) (terminal_head?_eq arm ω) hAlast
  have hsub : L.Sublist (vertical.trace ω) :=
    CutStub.erasedCutTrace_append_sublist vertical ω vl hVlast
  obtain ⟨d,hd,e,he,v,hvd,hve⟩ := tilted_strip_walks_meet hV hA
    (by simp [L]) (by intro h; simp [h] at hAlast) frame hinj
    (fun d hd t ↦ ⟨(hx d hd t).1.le,(hx d hd t).2.le⟩)
    (fun d hd t ↦ ⟨(hy d (hsub.subset hd) t).1.le,(hy d (hsub.subset hd) t).2.le⟩)
  have hX : (frame vertical.dart.tail.toPoint).re < (frame v.toPoint).re ∧
      (frame v.toPoint).re < (frame vl.head.toPoint).re := by
    rcases hve with h | h
    · simpa [Dart.point, h, AxialSeed.terminalExit, vl, al] using hx e he 0
    · simpa [Dart.point, h, AxialSeed.terminalExit, vl, al] using hx e he 1
  have hY : (frame arm.dart.tail.toPoint).im < (frame v.toPoint).im ∧
      (frame v.toPoint).im < (frame al.head.toPoint).im := by
    rcases hvd with h | h
    · simpa [Dart.point, h, AxialSeed.terminalExit, vl, al] using hy d (hsub.subset hd) 0
    · simpa [Dart.point, h, AxialSeed.terminalExit, vl, al] using hy d (hsub.subset hd) 1
  have hv₀ : v ≠ vertical.dart.tail := fun h ↦ by simp [h] at hX
  have hv₁ : v ≠ vl.head := fun h ↦ by simp [h] at hX
  have ha₀ : v ≠ arm.dart.tail := fun h ↦ by simp [h] at hY
  have ha₁ : v ≠ al.head := fun h ↦ by simp [h] at hY
  have hsite := interior_contact_of_incident arm ω al hAlast ha₀ ha₁ ⟨e,he,hve⟩
  obtain ⟨a,ha,hy⟩ := hV.incident_head hv₀ ⟨d,hd,hvd⟩
  change a ∈ (eraseCutTrace vertical ω).map Arrival.dart ++ [vl] at ha
  have ha' : a ∈ (eraseCutTrace vertical ω).map Arrival.dart := by
    rcases List.mem_append.mp ha with ha | ha
    · exact ha
    · exact (hv₁ ((List.mem_singleton.mp ha ▸ hy).symm)).elim
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ha'
  have hcsite : c.site ∈ terminalSites arm ω := by
    change c.dart.head ∈ terminalSites arm ω
    rwa [hy]
  unfold contactWith
  cases h : firstContact (fun x ↦ decide (x ∈ terminalSites arm ω))
      (erase Arrival.site (indexedArrivals (vertical.trace ω).dropLast)) with
  | none =>
    have hnone := List.find?_eq_none.mp h c hc
    simp [hcsite] at hnone
  | some hit => exact ⟨hit,rfl⟩

private theorem indexed_time_increases (l : List Dart) :
    (indexedArrivals l).Pairwise (fun a b ↦ a.time < b.time) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simpa [indexedArrivals, List.getElem_zipIdx] using hij

/-- A first contact with either stopped arm and the first contact with
the opposite arm occur in this order in the original transverse trace.
Mutual exclusion is required only at transverse arrivals. -/
theorem ordered_contacts (left right : Finset Vertex) (l : List Dart)
    (hLeft : ∃ a, contactWith left (indexedArrivals l) = some a)
    (hRight : ∃ a, contactWith right (indexedArrivals l) = some a)
    (hExclusive : ∀ a ∈ indexedArrivals l, a.site ∈ left → a.site ∉ right) :
    ∃ a b, contactWith (left ∪ right) (indexedArrivals l) = some a ∧ a.time < b.time ∧
      ((a.site ∈ left ∧ contactWith right (indexedArrivals l) = some b) ∨
        (a.site ∈ right ∧ contactWith left (indexedArrivals l) = some b)) := by
  let T := erase Arrival.site (indexedArrivals l)
  have hsub : T.Sublist (indexedArrivals l) := erase_sublist _ _
  have htime : T.Pairwise (fun a b ↦ a.time < b.time) :=
    (indexed_time_increases l).sublist hsub
  obtain ⟨aL,hL⟩ := hLeft
  obtain ⟨aR,hR⟩ := hRight
  change T.find? (fun a ↦ decide (a.site ∈ left)) = some aL at hL
  change T.find? (fun a ↦ decide (a.site ∈ right)) = some aR at hR
  have hhitL : aL.site ∈ left := by simpa using List.find?_some hL
  cases hU : T.find? (fun a ↦ decide (a.site ∈ left ∪ right)) with
  | none =>
    have h := (List.find?_eq_none.mp hU) aL (List.mem_of_find?_eq_some hL)
    simp [Finset.mem_union, hhitL] at h
  | some a =>
    obtain ⟨ha,pre,post,hT,hpre⟩ := List.find?_eq_some_iff_append.mp hU
    have he : a.site ∈ left ∨ a.site ∈ right := by simpa [Finset.mem_union] using ha
    have ham : a ∈ T := List.mem_of_find?_eq_some hU
    have honly (x : Arrival) (hx : x ∈ pre) : x.site ∉ left ∧ x.site ∉ right := by
      simpa [Finset.mem_union] using hpre x hx
    have hPair := (List.pairwise_append.mp (hT ▸ htime)).2.1
    have hbTime (b : Arrival) (hb : b ∈ post) : a.time < b.time :=
      (List.pairwise_cons.mp hPair).1 b hb
    rcases he with hA | hA
    · have hnot := hExclusive a (hsub.subset ham) hA
      rw [hT, List.find?_append, List.find?_eq_none.mpr
        (fun x hx ↦ by simpa using (honly x hx).2), List.find?_cons] at hR
      simp [hnot] at hR
      exact ⟨a,aR,hU,hbTime aR (List.mem_of_find?_eq_some hR),Or.inl ⟨hA,by
        change T.find? _ = _
        rw [hT, List.find?_append, List.find?_eq_none.mpr
          (fun x hx ↦ by simpa using (honly x hx).2)]
        simpa [List.find?_cons, hnot] using hR⟩⟩
    · have hnot : a.site ∉ left := fun hh ↦ hExclusive a (hsub.subset ham) hh hA
      rw [hT, List.find?_append, List.find?_eq_none.mpr
        (fun x hx ↦ by simpa using (honly x hx).1), List.find?_cons] at hL
      simp [hnot] at hL
      exact ⟨a,aL,hU,hbTime aL (List.mem_of_find?_eq_some hL),Or.inr ⟨hA,by
        change T.find? _ = _
        rw [hT, List.find?_append, List.find?_eq_none.mpr
          (fun x hx ↦ by simpa using (honly x hx).1)]
        simpa [List.find?_cons, hnot] using hL⟩⟩

end Lorentz.RectangleElongation
