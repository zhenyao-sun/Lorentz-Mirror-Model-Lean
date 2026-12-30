module

public import Lorentz.TiltedRouteJoint

@[expose] public section

namespace Lorentz.Geometry

open Lorentz.Surgery unitInterval

/-- The last leg of a partially assembled route need only cross the fresh
strip on its surviving suffix. Earlier legs can lie outside the transverse
bracket. Erase the fresh trace, so the inverse uses its labelled leftover. -/
theorem route_suffix_firstContact {inside : Finset Vertex} (carrier fresh : CutStub inside)
    (ω : Config) (freshLast : Dart) (hFreshLast : (fresh.trace ω).getLast? = some freshLast)
    {a b : Vertex} {tail : List Dart} (hwalk : EdgeWalk a tail b) (hne : tail ≠ [])
    (htail : tail <:+ carrier.trace ω)
    (frame : C(Point, ℂ)) (hinj : Function.Injective frame)
    (hLong : ∀ d ∈ fresh.trace ω, ∀ t : I,
      (frame a.toPoint).re ≤ (frame (d.point t)).re ∧
      (frame (d.point t)).re ≤ (frame b.toPoint).re)
    (hShort : ∀ d ∈ tail, ∀ t : I,
      (frame fresh.dart.tail.toPoint).im < (frame (d.point t)).im ∧
      (frame (d.point t)).im < (frame freshLast.head.toPoint).im) :
    ∃ hit : Arrival,
      contactWith (terminalSites carrier ω) (indexedArrivals (fresh.trace ω).dropLast) = some hit := by
  let erased := (eraseCutTrace fresh ω).map Arrival.dart ++ [freshLast]
  have hw : EdgeWalk fresh.dart.tail erased freshLast.head :=
    CutStub.erasedCutTrace_edgeWalk fresh ω freshLast hFreshLast
  have hm : erased.Sublist (fresh.trace ω) :=
    CutStub.erasedCutTrace_append_sublist fresh ω freshLast hFreshLast
  obtain ⟨d, hd, e, he, x, hdx, hex⟩ := tilted_strip_walks_meet hwalk hw hne
    (by simp [erased]) frame hinj (fun f hf t ↦ hLong f (hm.subset hf) t)
    (fun f hf t ↦ ⟨(hShort f hf t).1.le, (hShort f hf t).2.le⟩)
  have hx : (frame fresh.dart.tail.toPoint).im < (frame x.toPoint).im ∧
      (frame x.toPoint).im < (frame freshLast.head.toPoint).im := by
    rcases hdx with h | h
    · simpa [Dart.point, h] using hShort d hd 0
    · simpa [Dart.point, h] using hShort d hd 1
  have hstart : x ≠ fresh.dart.tail := fun h ↦ by simp [h] at hx
  have hlast : x ≠ freshLast.head := fun h ↦ by simp [h] at hx
  obtain ⟨f, hf, hfx⟩ := hw.incident_head hstart ⟨e, he, hex⟩
  have hf' : f ∈ (eraseCutTrace fresh ω).map Arrival.dart := by
    rcases List.mem_append.mp hf with h | h
    · exact h
    · exact (hlast ((List.mem_singleton.mp h ▸ hfx).symm)).elim
  obtain ⟨hit, hhit, heq⟩ := List.mem_map.mp hf'
  have hsite : hit.site = x := (congrArg Dart.head heq).trans hfx
  have hxinside : x ∈ inside := hsite ▸ terminal_dropLast_head_inside fresh ω
    (arrivals_mem_dart ((eraseCutTrace_sublist fresh ω).subset hhit))
  have hmember : hit.site ∈ terminalSites carrier ω := hsite ▸
    terminalSites_of_incident carrier ω hxinside ⟨d, htail.sublist.subset hd, hdx⟩
  unfold contactWith
  cases h : firstContact (fun v ↦ decide (v ∈ terminalSites carrier ω))
      (erase Arrival.site (indexedArrivals (fresh.trace ω).dropLast)) with
  | none =>
    have hn := List.find?_eq_none.mp h hit hhit
    simp [hmember] at hn
  | some hit => exact ⟨hit, rfl⟩

private theorem EdgeWalk.suffix_at {a b : Vertex} {l r : List Dart} {d : Dart}
    (h : EdgeWalk a (l ++ d :: r) b) : EdgeWalk d.head r b := by
  induction l generalizing a with
  | nil => cases h with | cons h => exact h
  | cons e l ih => cases h with | cons h => exact ih h

/-- A forward joint carries a suffix of the fresh path after the switch,
keeps the fresh entry as the leftover label, and has a two-field inverse. -/
theorem route_chain_contact_switch {inside : Finset Vertex} (carrier fresh : CutStub inside)
    (ω : Config) (oldLast freshLast : Dart)
    (hOldLast : (carrier.trace ω).getLast? = some oldLast)
    (hFreshLast : (fresh.trace ω).getLast? = some freshLast)
    (hit : Arrival)
    (hcontact : contactWith (terminalSites carrier ω) (indexedArrivals (fresh.trace ω).dropLast) = some hit)
    (hdis : Disjoint (TraceSegment.support (carrier.trace ω)) (TraceSegment.support (fresh.trace ω))) :
    ∃ p : Pairing, p ≠ ω hit.site ∧ hit.site ∈ inside ∧
      let out := switch ω hit.site p
      (carrier.trace out).getLast? = some freshLast ∧
      (fresh.trace out).getLast? = some oldLast ∧
      (∀ d ∈ carrier.trace out, d ∈ carrier.trace ω ∨ d ∈ fresh.trace ω) ∧
      (∀ d ∈ fresh.trace out, d ∈ carrier.trace ω ∨ d ∈ fresh.trace ω) ∧
      (∃ tail : List Dart, tail ≠ [] ∧ tail <:+ carrier.trace out ∧ tail <:+ fresh.trace ω ∧
        EdgeWalk hit.site tail freshLast.head) ∧
      ω ∈ oneSwitchCandidates fresh out (terminalSites carrier out) ∧
      (∀ extra : CutStub inside,
        Disjoint (TraceSegment.support (extra.trace ω)) (TraceSegment.support (carrier.trace ω)) →
        Disjoint (TraceSegment.support (extra.trace ω)) (TraceSegment.support (fresh.trace ω)) →
        extra.trace out = extra.trace ω) := by
  obtain ⟨b, pre, post, before, rest, hmeeting, hFresh, hCarrier, hp, hFreshOut, hCarrierOut, hinv⟩ :=
    firstContact_terminal_switch_with_inverse fresh carrier ω hit hcontact hdis.symm
  have hkeep : hit ∈ eraseCutTrace fresh ω := List.mem_of_find?_eq_some hcontact
  have hmem := arrivals_mem_dart ((eraseCutTrace_sublist fresh ω).subset hkeep)
  refine ⟨_, hp, terminal_dropLast_head_inside fresh ω hmem, ?_, ?_, ?_, ?_, ?_, hinv, ?_⟩
  · rw [hCarrierOut]
    rw [hFresh] at hFreshLast
    simpa only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_cons_cons] using hFreshLast
  · rw [hFreshOut]
    rw [hCarrier] at hOldLast
    simpa only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_cons_cons] using hOldLast
  · intro d hd
    rw [hCarrierOut] at hd
    rw [hFresh, hCarrier]
    simp only [List.mem_append, List.mem_cons] at hd ⊢
    tauto
  · intro d hd
    rw [hFreshOut] at hd
    rw [hFresh, hCarrier]
    simp only [List.mem_append, List.mem_cons] at hd ⊢
    tauto
  · have hwalk := edgeWalk_of_followed (fresh.trace_follows ω) (terminal_head?_eq fresh ω) hFreshLast
    rw [hFresh] at hwalk
    refine ⟨successor ω hit.dart :: rest, List.cons_ne_nil _ _, ?_, ?_, hwalk.suffix_at⟩
    · rw [hCarrierOut]
      exact ⟨before ++ [b], by simp⟩
    · rw [hFresh]
      exact ⟨pre ++ [hit.dart], by simp⟩
  · intro extra hdCarrier hdFresh
    symm
    apply extra.trace_eq_of_agree_on_reads
    intro x hx
    apply (switch_eq_of_ne _ _ _ _ ?_).symm
    intro he
    obtain ⟨n, hn, hx⟩ := Finset.mem_image.mp hx
    let d := (successor ω)^[n] extra.dart
    have hi : n < (extra.trace ω).length := by
      have hn' := Finset.mem_range.mp hn
      rw [CutStub.trace_length]
      omega
    have hd : d ∈ extra.trace ω := by
      have h := List.getElem_mem (l := extra.trace ω) hi
      rwa [extra.trace_getElem] at h
    have hD : d.head = hit.dart.head := hx.trans he
    have ha : hit.dart ∈ fresh.trace ω := by simp [hFresh]
    have ha' : successor ω hit.dart ∈ fresh.trace ω := by simp [hFresh]
    have hb : b ∈ carrier.trace ω := by simp [hCarrier]
    have hb' : successor ω b ∈ carrier.trace ω := by simp [hCarrier]
    obtain ⟨hp₁, hp₂⟩ := contact_port_hypotheses_of_disjoint ω _ _ hit.dart b ha ha' hb hmeeting hdis.symm
    have hbond : d.bond ∈ TraceSegment.support (extra.trace ω) :=
      List.mem_toFinset.mpr (List.mem_map_of_mem hd)
    rcases contact_consumes_bonds ω hit.dart b d hmeeting hD hp₁ hp₂ with h | h | h | h
    · exact Finset.disjoint_left.mp hdFresh hbond (h ▸ List.mem_toFinset.mpr (List.mem_map_of_mem ha))
    · exact Finset.disjoint_left.mp hdCarrier hbond (h ▸ List.mem_toFinset.mpr (List.mem_map_of_mem hb))
    · exact Finset.disjoint_left.mp hdFresh hbond (h ▸ List.mem_toFinset.mpr (List.mem_map_of_mem ha'))
    · exact Finset.disjoint_left.mp hdCarrier hbond (h ▸ List.mem_toFinset.mpr (List.mem_map_of_mem hb'))

end Lorentz.Geometry
