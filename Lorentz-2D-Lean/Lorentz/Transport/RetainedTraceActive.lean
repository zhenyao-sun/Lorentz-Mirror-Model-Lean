module

public import Lorentz.Transport.ChosenContactMask
public import Lorentz.Transport.CompletedDepthGap

@[expose] public section

namespace Lorentz.Transport

open Exposure Geometry Surgery
open scoped Classical

/-- At an inactive switch site the two orientations of the inserted
closed list have exactly reversed active head lists, including the
possible singleton case. -/
theorem reversedContactCycle_activeHeads (ω : Config) (b : Dart) (middle : List Dart)
    (active : Finset Vertex) (hnot : b.head ∉ active)
    (hfollow : TraceSegment.follows ω ((successor ω b :: middle) ++ [b])) :
    circuitActiveHeads active (((successor ω b :: middle) ++ [b]).reverse.map Dart.reverse) =
      (circuitActiveHeads active ((successor ω b :: middle) ++ [b])).reverse := by
  let body := successor ω b :: middle
  let L := body ++ [b]
  have ht := followed_heads_dropLast_eq_tails_tail ω L hfollow
  have ht' : L.map Dart.tail = b.head :: body.map Dart.head := by
    change ((successor ω b).tail :: (middle ++ [b]).map Dart.tail) = _
    have htail : (middle ++ [b]).map Dart.tail = (L.map Dart.head).dropLast := ht.symm
    rw [successor_tail,htail]
    simp [L,List.map_append]
  have hr : (L.reverse.map Dart.reverse).map Dart.head = (L.map Dart.tail).reverse := by
    simp [List.map_map,Function.comp_def,List.map_reverse]
  change circuitActiveHeads active (L.reverse.map Dart.reverse) = (circuitActiveHeads active L).reverse
  unfold circuitActiveHeads
  rw [hr,List.filter_reverse,ht']
  simp [L,List.map_append,List.filter_append,hnot]

theorem map_activeArrivals_eq_circuitActiveHeads (active : Finset Vertex) (L : List Dart) :
    (activeArrivals active L).map Dart.head = circuitActiveHeads active L := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    by_cases h : e.head ∈ active <;> simp [activeArrivals,circuitActiveHeads,h] at ih ⊢ <;> rw [ih]

/-- Excluding common active sites on the original retained return is
sufficient for both output depth explorations, even when an erased
prefix contains several visits to the same physical wire. -/
theorem retainedContact_active_gaps {cut : Finset Vertex} (ω : Config) (stub : CutStub cut)
    (active : Finset Vertex) (b : Dart) (middle pre post : List Dart)
    (hnot : b.head ∉ active)
    (hfollow : TraceSegment.follows ω ((successor ω b :: middle) ++ [b]))
    (hcut : ∀ e ∈ (successor ω b :: middle) ++ [b], e.head ∈ cut)
    (hpre : ∀ e ∈ pre, e ∈ stub.trace ω) (hpost : ∀ e ∈ post, e ∈ stub.trace ω)
    (hcommon : ¬ ∃ x ∈ active ∩ ((((successor ω b :: middle) ++ [b]).map Dart.head).toFinset),
      x ∈ ((stub.trace ω).map Dart.head).toFinset) :
    let L := (successor ω b :: middle) ++ [b]
    (∀ e ∈ activeArrivals active L, e.head ∉ ((activeArrivals active pre).map Dart.head).toFinset) ∧
    (∀ e ∈ activeArrivals active (L.reverse.map Dart.reverse),
      e.head ∉ ((activeArrivals active (post.reverse.map Dart.reverse)).map Dart.head).toFinset) := by
  intro L
  constructor
  · intro e he h
    obtain ⟨f,hf,hE⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    obtain ⟨he,hea⟩ := activeArrivals_mem.mp he
    apply hcommon
    exact ⟨e.head,Finset.mem_inter.mpr ⟨hea,List.mem_toFinset.mpr (List.mem_map_of_mem he)⟩,
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨f,hpre f (activeArrivals_mem.mp hf).1,hE⟩)⟩
  · intro e he h
    have hrev : e.head ∈ circuitActiveHeads active (L.reverse.map Dart.reverse) := by
      rw [← map_activeArrivals_eq_circuitActiveHeads]
      exact List.mem_map_of_mem he
    rw [reversedContactCycle_activeHeads ω b middle active hnot hfollow,List.mem_reverse] at hrev
    obtain ⟨hea,g,hg,heq⟩ := mem_circuitActiveHeads.mp hrev
    obtain ⟨f,hf,hE⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (activeArrivals_mem.mp hf).1
    have hTail : j.tail = e.head := by simpa only [Dart.head_reverse] using hE
    have hTailC : j.tail ∈ cut := hTail ▸ (heq ▸ hcut g hg)
    obtain ⟨p,hp,hP⟩ := terminalTrace_head_of_inside_tail stub ω (hpost j (List.mem_reverse.mp hj)) hTailC
    exact hcommon ⟨e.head,Finset.mem_inter.mpr ⟨hea,List.mem_toFinset.mpr (List.mem_map.mpr ⟨g,hg,heq⟩)⟩,
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨p,hp,hP.trans hTail⟩)⟩

end Lorentz.Transport
