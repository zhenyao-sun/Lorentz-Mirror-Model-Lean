module

public import Lorentz.RectangleElongation.Splices
import Mathlib.Tactic

@[expose] public section

namespace Lorentz.RectangleElongation

open Classical Function Lorentz.Geometry Lorentz.Surgery

/-- The erasure of the stopped output still identifies the original
marked arrival. All replacement sites are charged to the original
tested arms or to the transverse suffix strictly after the mark. -/
theorem stopped_contact_replays (oldSites newSites : Finset Vertex)
    (pre oldTail newTail : List Dart) (d : Dart)
    (hOld : oldTail ≠ []) (hNew : newTail ≠ [])
    (hFirst : contactWith oldSites (indexedArrivals (pre ++ d :: oldTail).dropLast) =
      some ⟨d,pre.length+1⟩)
    (hPre : ∀ e ∈ pre, e.head ≠ d.head)
    (hOldAvoid : ∀ e ∈ oldTail.dropLast, e.head ≠ d.head)
    (hNewHit : d.head ∈ newSites)
    (hNewSites : ∀ z ∈ newSites, z ∈ oldSites ∨
      ∃ e ∈ oldTail.dropLast, e.head = z)
    (hReplace : ∀ e ∈ newTail.dropLast, e.head ≠ d.head ∧
      (e.head ∈ oldSites ∨ ∃ f ∈ oldTail.dropLast, f.head = e.head)) :
    contactWith newSites (indexedArrivals (pre ++ d :: newTail).dropLast) =
      some ⟨d,pre.length+1⟩ := by
  let base : Arrival := ⟨d,pre.length+1⟩
  let prev := indexedArrivals pre
  let oldAfter := arrivalsFrom (pre.length+1) oldTail.dropLast
  let newAfter := arrivalsFrom (pre.length+1) newTail.dropLast
  have hs (l : List Dart) (h : l ≠ []) :
      indexedArrivals (pre ++ d :: l).dropLast =
        prev ++ base :: arrivalsFrom (pre.length+1) l.dropLast := by
    cases l with
    | nil => exact (h rfl).elim
    | cons e l => rw [List.dropLast_append_cons, List.dropLast_cons_cons, indexedArrivals_split]
  have hsite (z : Vertex) (hz : z ∈ newSites) :
      z ∈ oldSites ∨ ∃ e ∈ oldAfter, e.site = z := by
    rcases hNewSites z hz with hz | ⟨e,he,hes⟩
    · exact Or.inl hz
    · have hm : e ∈ oldAfter.map Arrival.dart := by
        change e ∈ (arrivalsFrom (pre.length+1) oldTail.dropLast).map Arrival.dart
        rwa [arrivalsFrom_map_dart]
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
      exact Or.inr ⟨a,ha,hes⟩
  rw [hs oldTail hOld] at hFirst
  rw [hs newTail hNew]
  refine (ContactPrefix.of_firstContact_changed_target prev oldAfter newAfter base
    ?_ ?_ hFirst hNewHit hsite ?_).recovers
  · intro hm
    obtain ⟨e,he,hh⟩ := List.mem_map.mp hm
    exact hPre e.dart (arrivals_mem_dart he) hh
  · intro hm
    obtain ⟨e,he,hh⟩ := List.mem_map.mp hm
    exact hOldAvoid e.dart (arrivalsFrom_mem_dart he) hh
  · intro e he
    obtain ⟨hne,h⟩ := hReplace e.dart (arrivalsFrom_mem_dart he)
    refine ⟨hne,h.elim Or.inl ?_⟩
    rintro ⟨f,hf,hh⟩
    have hf' : f ∈ oldAfter.map Arrival.dart := by
      change f ∈ (arrivalsFrom (pre.length+1) oldTail.dropLast).map Arrival.dart
      rwa [arrivalsFrom_map_dart]
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hf'
    exact Or.inr ⟨a,ha,hh⟩

/-- Interior sites can equivalently be read as the tails after the first
dart. This gives the same set when a stopped prefix is traversed backwards. -/
theorem followed_heads_eq_tails {ω : Config} {l : List Dart} (h : TraceSegment.follows ω l) :
    l.dropLast.map Dart.head = l.tail.map Dart.tail := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    cases l with
    | nil => rfl
    | cons e l =>
      obtain ⟨he,hchain⟩ := List.isChain_cons_cons.mp h
      rw [List.dropLast_cons_cons,List.map_cons,List.tail_cons,List.map_cons]
      exact congrArg₂ List.cons ((successor_tail ω d).symm.trans (congrArg Dart.tail he))
        (ih hchain)

theorem terminalSites_tail {inside : Finset Vertex} (a : CutStub inside) (ω : Config) :
    terminalSites a ω = ((a.trace ω).tail.map Dart.tail).toFinset := by
  unfold terminalSites
  rw [followed_heads_eq_tails (a.trace_follows ω)]

/-- The strict interior of a reversed prefix lies on the original
stopped arm even if the arm is later prolonged in the full rectangle. -/
theorem reversed_prefix_head_site {inside : Finset Vertex} {ω : Config} {a : CutStub inside}
    {l : List Dart} (hp : (l.reverse.map Dart.reverse).IsPrefix (a.trace ω))
    {d : Dart} (hd : d ∈ l.dropLast) : d.head ∈ terminalSites a ω := by
  rw [terminalSites_tail]
  have hcopy : (l.reverse.map Dart.reverse).tail ⊆ (a.trace ω).tail := by
    obtain ⟨rest,hr⟩ := hp
    cases hs : l.reverse.map Dart.reverse with
    | nil => simp
    | cons x xs =>
      rw [hs] at hr
      rw [← hr]
      exact List.subset_append_left xs rest
  have hd' : d.reverse ∈ (l.reverse.map Dart.reverse).tail := by
    have hr : l.reverse.tail = l.dropLast.reverse := by
      simpa only [List.reverse_reverse] using (congrArg List.reverse
        (List.dropLast_reverse (l := l.reverse))).symm
    rw [← List.map_tail, hr]
    exact List.mem_map.mpr ⟨d,List.mem_reverse.mpr hd,rfl⟩
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨d.reverse,hcopy hd',rfl⟩)

theorem terminal_sites_inside {inside : Finset Vertex} {ω : Config} {a : CutStub inside}
    {v : Vertex} (h : v ∈ terminalSites a ω) : v ∈ inside := by
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
  exact terminal_dropLast_head_inside a ω hd

/-- Read the two stopped inverse searches in order. The top clipped
trace is read first, then the restored transverse start and the bottom
clipped trace. -/
noncomputable def elongationCandidates {whole left right : Finset Vertex}
    (v joined : CutStub whole) (top : CutStub left) (bottom : CutStub right)
    (out : Config) : Finset Config :=
  (oneSwitchCandidates top out (terminalSites joined out)).biUnion fun mid ↦
    oneSwitchCandidates v mid (terminalSites bottom mid)

theorem elongationCandidates_card_le {whole left right : Finset Vertex}
    (v joined : CutStub whole) (top : CutStub left) (bottom : CutStub right)
    (out : Config) : (elongationCandidates v joined top bottom out).card ≤ 4 := by
  unfold elongationCandidates
  calc
    _ ≤ ∑ mid ∈ oneSwitchCandidates top out (terminalSites joined out),
        (oneSwitchCandidates v mid (terminalSites bottom mid)).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ oneSwitchCandidates top out (terminalSites joined out), 2 :=
      Finset.sum_le_sum fun m _ ↦ oneSwitchCandidates_card_le _ _ _
    _ ≤ 4 := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact Nat.mul_le_mul_right 2 (oneSwitchCandidates_card_le _ _ _)

end Lorentz.RectangleElongation
