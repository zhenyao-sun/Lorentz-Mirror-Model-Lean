module

public import Lorentz.StripOverlap
public import Lorentz.TerminalPacking

@[expose] public section

namespace Lorentz.Geometry

open Lorentz.Surgery

theorem EdgeWalk.append {u v w : Vertex} {l r : List Dart}
    (hl : EdgeWalk u l v) (hr : EdgeWalk v r w) : EdgeWalk u (l ++ r) w := by
  induction hl with
  | nil _ => exact hr
  | cons _ ih => exact EdgeWalk.cons (ih hr)

theorem EdgeWalk.nil_ends {u v : Vertex} (h : EdgeWalk u [] v) : u = v := by
  cases h
  rfl

theorem EdgeWalk.split_last {u v : Vertex} {l : List Dart} {d : Dart}
    (h : EdgeWalk u (l ++ [d]) v) : EdgeWalk u l d.tail ∧ d.head = v := by
  induction l generalizing u with
  | nil =>
    cases h with
    | cons h' =>
      exact ⟨EdgeWalk.nil _, h'.nil_ends⟩
  | cons a l ih =>
    cases h with
    | cons h' =>
      obtain ⟨hpre, hlast⟩ := ih h'
      exact ⟨EdgeWalk.cons hpre, hlast⟩

/-- Cut a surviving stack back to an already visited vertex. The remaining
darts are a walk to the old occurrence of that vertex. -/
private theorem erasedStack_dropWhile {u v w : Vertex} (stack : List Arrival)
    (h : EdgeWalk u (stack.reverse.map Arrival.dart) v) (hw : w ∈ stack.map Arrival.site) :
    EdgeWalk u ((stack.dropWhile fun a ↦ decide (a.site ≠ w)).reverse.map Arrival.dart) w := by
  induction stack generalizing v with
  | nil => simp at hw
  | cons a stack ih =>
    rw [List.reverse_cons, List.map_append, List.map_singleton] at h
    obtain ⟨hpre, hlast⟩ := h.split_last
    by_cases he : a.site = w
    · have hv : v = w := hlast.symm.trans he
      rw [List.dropWhile_cons]
      simp only [he, ne_self_iff_false, decide_false, Bool.false_eq_true, ite_false,
        List.reverse_cons, List.map_append, List.map_singleton]
      exact hv ▸ h
    · have hm : w ∈ stack.map Arrival.site := by
        simpa only [List.map_cons, List.mem_cons, Ne.symm he, false_or] using hw
      simpa only [List.dropWhile_cons, he, ne_eq, not_false_eq_true, decide_true,
        ite_true] using ih hpre hm

/-- Adding one arrival or erasing a closed excursion preserves the embedded
walk from the starting vertex to the current vertex. -/
theorem erasedStack_step {u v : Vertex} (stack : List Arrival) (a : Arrival)
    (h : EdgeWalk u (stack.reverse.map Arrival.dart) v) (ha : a.dart.tail = v) :
    EdgeWalk u ((eraseStep Arrival.site stack a).reverse.map Arrival.dart) a.site := by
  unfold eraseStep
  split
  · exact erasedStack_dropWhile stack h (by assumption)
  · rw [List.reverse_cons, List.map_append, List.map_singleton]
    exact h.append (ha ▸ EdgeWalk.cons (EdgeWalk.nil a.dart.head))

/-- The reverse-stack chronological erasure preserves both endpoints of a
followed edge walk, including circuits returning to a surviving vertex. -/
theorem eraseFrom_edgeWalk {u v w : Vertex} (stack arrivals : List Arrival)
    (hs : EdgeWalk u (stack.reverse.map Arrival.dart) v)
    (ha : EdgeWalk v (arrivals.map Arrival.dart) w) :
    EdgeWalk u ((eraseFrom Arrival.site stack arrivals).reverse.map Arrival.dart) w := by
  induction arrivals generalizing stack v with
  | nil =>
    cases ha
    exact hs
  | cons a l ih =>
    cases ha with
    | cons ht =>
      rw [eraseFrom_cons]
      exact ih _ (erasedStack_step stack a hs rfl) ht

theorem map_indexedArrivals_dart (l : List Dart) :
    (indexedArrivals l).map Arrival.dart = l := by
  simp [indexedArrivals, List.map_map, Function.comp_def]

/-- Chronological erasure of the interior arrivals followed by the original
outgoing last dart is still a walk between the two original boundary ends. -/
theorem CutStub.erasedCutTrace_edgeWalk {inside : Finset Vertex} (a : CutStub inside)
    (ω : Config) (last : Dart) (hlast : (a.trace ω).getLast? = some last) :
    EdgeWalk a.dart.tail ((eraseCutTrace a ω).map Arrival.dart ++ [last]) last.head := by
  have hfull := edgeWalk_of_followed (a.trace_follows ω) (terminal_head?_eq a ω) hlast
  have hrebuild : (a.trace ω).dropLast ++ [last] = a.trace ω := by
    exact List.dropLast_append_getLast? (l := a.trace ω) last (by simp [hlast])
  rw [← hrebuild] at hfull
  have hinterior := hfull.split_last.1
  have hindexed : EdgeWalk a.dart.tail ((indexedArrivals (a.trace ω).dropLast).map Arrival.dart) last.tail :=
    by simpa only [map_indexedArrivals_dart] using hinterior
  have herased := eraseFrom_edgeWalk [] _ (EdgeWalk.nil a.dart.tail) hindexed
  exact herased.append (EdgeWalk.cons (EdgeWalk.nil last.head))

/-- Erasure retains only original darts, including the appended outward dart. -/
theorem CutStub.erasedCutTrace_append_sublist {inside : Finset Vertex} (a : CutStub inside)
    (ω : Config) (last : Dart) (hlast : (a.trace ω).getLast? = some last) :
    ((eraseCutTrace a ω).map Arrival.dart ++ [last]).Sublist (a.trace ω) := by
  have hsub := (eraseCutTrace_sublist a ω).map Arrival.dart
  rw [map_indexedArrivals_dart] at hsub
  exact (List.dropLast_append_getLast? (l := a.trace ω) last (by simp [hlast])) ▸ hsub.append_right [last]

end Lorentz.Geometry
