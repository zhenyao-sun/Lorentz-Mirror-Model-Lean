module

public import Lorentz.StripSwitch
public import Lorentz.SupportContacts
public import Lorentz.LocalCounts.TerminalPaths

@[expose] public section

namespace Lorentz.Geometry

open Lorentz.Surgery

/-- The support-line winding argument gives a surviving contact with the
whole cut arc. The near and far vertices may be in the middle of that arc. -/
theorem supporting_return_firstContact {inside : Finset Vertex}
    (returnStub arc : CutStub inside) (ω : Config) (returnLast : Dart)
    (hlast : (returnStub.trace ω).getLast? = some returnLast)
    (p q : Vertex) (walk : List Dart) (hwalk : EdgeWalk p walk q)
    (hsub : walk.Sublist (arc.trace ω))
    (s yOrigin : ℝ) (hs : 0 < s) (hline : returnStub.dart.tail.2 = returnLast.head.2)
    (hbase : returnStub.dart.tail.1 ≤ p.1 ∧ returnStub.dart.tail.2 ≤ p.2 ∧ p.1 < returnLast.head.1)
    (hrow : (p.2 : ℝ) - yOrigin < 21 * s / 4)
    (htube : ∀ d ∈ returnStub.trace ω, supportTube s
      ((d.point (1/2)).1 - ((p.1 : ℝ) + 1/2), (d.point (1/2)).2 - yOrigin))
    (hfar : ∀ d ∈ returnStub.trace ω, d.tail.2 ≤ q.2 ∧ d.head.2 ≤ q.2)
    (hinner : ∀ d ∈ walk, returnStub.dart.tail.2 < d.tail.2 ∧ returnStub.dart.tail.2 < d.head.2) :
    ∃ base : Arrival, contactWith (terminalSites arc ω) (indexedArrivals (returnStub.trace ω).dropLast) =
      some base := by
  let R := (eraseCutTrace returnStub ω).map Arrival.dart ++ [returnLast]
  have hr : EdgeWalk returnStub.dart.tail R returnLast.head :=
    CutStub.erasedCutTrace_edgeWalk returnStub ω returnLast hlast
  have hR : R.Sublist (returnStub.trace ω) :=
    CutStub.erasedCutTrace_append_sublist returnStub ω returnLast hlast
  obtain ⟨a, ha, b, hb, hc⟩ := supportTube_return_meets_arc hr hwalk s yOrigin hs hline hbase
    hrow (fun d hd ↦ htube d (hR.subset hd)) (fun d hd ↦ hfar d (hR.subset hd)) hinner
  have hex : ∃ w, (a.tail = w ∨ a.head = w) ∧ (b.tail = w ∨ b.head = w) := by
    rcases hc with h | h | h | h
    · exact ⟨a.tail, Or.inl rfl, Or.inl h.symm⟩
    · exact ⟨a.tail, Or.inl rfl, Or.inr h.symm⟩
    · exact ⟨a.head, Or.inr rfl, Or.inl h.symm⟩
    · exact ⟨a.head, Or.inr rfl, Or.inr h.symm⟩
  obtain ⟨w, hawa, hawb⟩ := hex
  have hdepth : returnStub.dart.tail.2 < w.2 := hawb.elim
    (fun he ↦ he ▸ (hinner b hb).1) (fun he ↦ he ▸ (hinner b hb).2)
  have hstart : w ≠ returnStub.dart.tail := by
    intro he
    rw [he] at hdepth
    exact lt_irrefl _ hdepth
  have hend : w ≠ returnLast.head := by
    intro he
    rw [he, ← hline] at hdepth
    exact lt_irrefl _ hdepth
  obtain ⟨d, hd, hw⟩ := hr.incident_head hstart ⟨a, ha, hawa⟩
  have hret : d ∈ (eraseCutTrace returnStub ω).map Arrival.dart := by
    rcases List.mem_append.mp hd with hm | hm
    · exact hm
    · exact (hend ((List.mem_singleton.mp hm ▸ hw).symm)).elim
  obtain ⟨base, hbase, he⟩ := List.mem_map.mp hret
  have hSite : base.site = w := (congrArg Dart.head he).trans hw
  have hwin : w ∈ inside := hSite ▸
    terminal_dropLast_head_inside returnStub ω (arrivals_mem_dart
      ((eraseCutTrace_sublist returnStub ω).subset hbase))
  have hhit : base.site ∈ terminalSites arc ω :=
    hSite ▸ terminalSites_of_incident arc ω hwin ⟨b, hsub.subset hb, hawb⟩
  unfold contactWith
  cases hh : firstContact (fun x ↦ decide (x ∈ terminalSites arc ω))
      (erase Arrival.site (indexedArrivals (returnStub.trace ω).dropLast)) with
  | none =>
    have hn := List.find?_eq_none.mp hh base hbase
    simp [hhit] at hn
  | some a => exact ⟨a, rfl⟩

/-- The actual supporting-return switch for an open arc exchanges its two
continuations and is recoverable from the labelled output terminal traces. -/
theorem supporting_return_switch_arc {inside : Finset Vertex}
    (returnStub arc : CutStub inside) (ω : Config) (returnLast arcLast : Dart)
    (hlast : (returnStub.trace ω).getLast? = some returnLast)
    (halast : (arc.trace ω).getLast? = some arcLast)
    (p q : Vertex) (walk : List Dart) (hwalk : EdgeWalk p walk q)
    (hsub : walk.Sublist (arc.trace ω))
    (s yOrigin : ℝ) (hs : 0 < s) (hline : returnStub.dart.tail.2 = returnLast.head.2)
    (hbase : returnStub.dart.tail.1 ≤ p.1 ∧ returnStub.dart.tail.2 ≤ p.2 ∧ p.1 < returnLast.head.1)
    (hrow : (p.2 : ℝ) - yOrigin < 21 * s / 4)
    (htube : ∀ d ∈ returnStub.trace ω, supportTube s
      ((d.point (1/2)).1 - ((p.1 : ℝ) + 1/2), (d.point (1/2)).2 - yOrigin))
    (hfar : ∀ d ∈ returnStub.trace ω, d.tail.2 ≤ q.2 ∧ d.head.2 ≤ q.2)
    (hinner : ∀ d ∈ walk, returnStub.dart.tail.2 < d.tail.2 ∧ returnStub.dart.tail.2 < d.head.2)
    (hdis : Disjoint (TraceSegment.support (returnStub.trace ω)) (TraceSegment.support (arc.trace ω))) :
    ∃ x ∈ inside, ∃ pairing : Pairing, pairing ≠ ω x ∧
      let out := switch ω x pairing
      (returnStub.trace out).getLast? = some arcLast ∧
      (arc.trace out).getLast? = some returnLast ∧
      ω ∈ oneSwitchCandidates returnStub out (terminalSites arc out) := by
  obtain ⟨base, hbase'⟩ := supporting_return_firstContact returnStub arc ω returnLast hlast
    p q walk hwalk hsub s yOrigin hs hline hbase hrow htube hfar hinner
  obtain ⟨b, pre, post, before, rest, _, hl, hr, hp, hl', hr', hback⟩ :=
    firstContact_terminal_switch_with_inverse returnStub arc ω base hbase' hdis
  have hkeep : base ∈ eraseCutTrace returnStub ω := List.mem_of_find?_eq_some hbase'
  have hmem := arrivals_mem_dart ((eraseCutTrace_sublist returnStub ω).subset hkeep)
  refine ⟨base.site, terminal_dropLast_head_inside returnStub ω hmem, _, hp, ?_, ?_, hback⟩
  · rw [hl']
    rw [hr] at halast
    simpa only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_cons_cons] using halast
  · rw [hr']
    rw [hl] at hlast
    simpa only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_cons_cons] using hlast


theorem reverseStub_dart_of_last {inside : Finset Vertex} (a : CutStub inside) (ω : Config)
    (last : Dart) (hl : (a.trace ω).getLast? = some last) :
    (reverseStub a ω).dart = last.reverse := by
  have h := terminal_head?_eq (reverseStub a ω) ω
  rw [reverseStub_trace, List.head?_map, List.head?_reverse, hl, Option.map_some] at h
  exact (Option.some.inj h).symm

@[simp] theorem reverseStub_involution {inside : Finset Vertex} (a : CutStub inside) (ω : Config) :
    reverseStub (reverseStub a ω) ω = a := by
  apply LocalCounts.stub_eq_of_dart_eq
  rw [reverseStub_dart_of_last _ _ a.dart.reverse (by
    rw [reverseStub_trace, List.getLast?_map, List.getLast?_reverse, terminal_head?_eq]
    rfl)]
  exact Dart.reverse_reverse _

/-- Given the two prescribed old arc ports and the output field, the return
start is read by following the second port to the supporting line. -/
noncomputable def supportingArcPortCandidates {inside : Finset Vertex}
    (first second : CutStub inside) (output : Config) : Finset Config :=
  oneSwitchCandidates (reverseStub second output) output (terminalSites first output)

theorem supportingArcPortCandidates_card_le {inside : Finset Vertex}
    (first second : CutStub inside) (output : Config) :
    (supportingArcPortCandidates first second output).card ≤ 2 :=
  oneSwitchCandidates_card_le _ _ _

/-- The supporting arc inverse needs only the two marked ports. The incoming
return stub is reconstructed from the terminal lists in the output. -/
theorem mem_supportingArcPortCandidates {inside : Finset Vertex}
    (returnStub arc : CutStub inside) (old output : Config) (arcLast : Dart)
    (hOld : (arc.trace old).getLast? = some arcLast)
    (hNew : (returnStub.trace output).getLast? = some arcLast)
    (hInv : old ∈ oneSwitchCandidates returnStub output (terminalSites arc output)) :
    old ∈ supportingArcPortCandidates arc (reverseStub arc old) output := by
  have he : reverseStub returnStub output = reverseStub arc old := LocalCounts.stub_eq_of_dart_eq
    ((reverseStub_dart_of_last _ _ _ hNew).trans (reverseStub_dart_of_last _ _ _ hOld).symm)
  rw [supportingArcPortCandidates, ← he, reverseStub_involution]
  exact hInv

end Lorentz.Geometry
