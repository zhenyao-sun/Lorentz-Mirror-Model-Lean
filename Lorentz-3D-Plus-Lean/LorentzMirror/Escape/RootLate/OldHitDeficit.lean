import LorentzMirror.Escape.RootLate.OldHitPartition
import LorentzMirror.Escape.RootLate.RelativeDeficit
import LorentzMirror.Escape.Coefficient.PhysicalRunStarts

open SimpleGraph
open scoped Classical

namespace LorentzMirror.Escape.RootLate

open Coefficient

private theorem tail_point {V : Type*} {G : SimpleGraph V} {u v z : V}
    (w : G.Walk u v) (hz : z ∈ w.support.tail) :
    ∃ j, 0 < j ∧ j ≤ w.length ∧ w.getVert j = z := by
  obtain ⟨k,hk,he⟩ := List.mem_iff_getElem.mp hz
  have hk' : k < w.length := by simpa [Walk.length_support] using hk
  have hget : w.support.tail[k] = w.getVert (k+1) := by
    rw [List.getElem_tail]
    exact w.support_getElem_eq_getVert _
  exact ⟨k+1,by omega,by omega,hget.symm.trans he⟩

private theorem edge_head_of_live {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) (hn : ¬w.Nil) : w.edges.head? = some s(u,w.getVert 1) := by
  cases w with
  | nil => exact False.elim (hn (by simp))
  | cons h w => simp

private theorem first_axis_base_two {d : ℕ} {G : SimpleGraph (Site d)} {u v : Site d}
    (w : G.Walk u v) (hG : AxisAligned G) (hd : 0 < d) (hn : ¬w.Nil)
    (a : Fin d) (hchange : w.getVert 1 a ≠ u a)
    (hoff : v ∉ coordinatePlane u {a})
    (base : EarWalk G) (hu : base.1 = u) (hv : base.2.1 = v)
    (hfirst : base.2.2.val.edges.head? = w.edges.head?) :
    2 ≤ (axesOf base.2.2.val hG hd).card := by
  let S := axesOf base.2.2.val hG hd
  have hne : S.Nonempty := axesOf_ear_nonempty base hG hd
  by_contra! he
  have hcard : S.card = 1 := by have := Finset.card_pos.mpr hne; change S.card < 2 at he; omega
  obtain ⟨k,hk⟩ := Finset.card_eq_one.mp hcard
  have hplane : earVertices base ⊆ coordinatePlane u {k} :=
    walk_in_coordinatePlane base.2.2.val hG hd {k} (fun i _ => congrArg (fun z => z i) hu)
      (by change S ⊆ _; rw [hk])
  have hb : ¬base.2.2.val.Nil := fun h => base.2.2.property.1.ne' (Walk.length_eq_zero_iff.mpr h)
  rw [edge_head_of_live _ hb,edge_head_of_live _ hn,Option.some.injEq] at hfirst
  have he' : base.2.2.val.getVert 1 = w.getVert 1 := by
    rcases Sym2.eq_iff.mp hfirst with ⟨_,h⟩ | ⟨h₁,h₂⟩
    · exact h
    · exact False.elim (hchange (congrArg (fun z => z a) (h₁.symm.trans hu)))
  have hm : w.getVert 1 ∈ coordinatePlane u {k} := hplane
    (he' ▸ base.2.2.val.getVert_mem_support 1)
  have hak : a = k := by
    by_contra h
    exact hchange (hm a (by simpa using h))
  subst k
  exact hoff (hplane (hv ▸ base.2.2.val.end_mem_support))

/-- A physical compressed first-old-hit suffix traversing three axes
forces two relative coincidences. The construction uses the open
first-edge path when the endpoints differ and a first-edge cycle when
they agree. -/
theorem compressed_firstOldHit_deficit {d N : ℕ} {s : State d} {η : MarkedEnvironment d}
    (hd : 0 < d) (hη : ValidMarks η) (hN : 0 < N)
    (hfirst : ∀ j, 0 < j → j < N → walk s η j ≠ s)
    (A : Finset (Site d))
    (huA : compressedPoint s η N 0 ∈ A)
    (hvA : compressedPoint s η N (compressedLength s η N) ∈ A)
    (hold : ∀ j, 0 < j → j < compressedLength s η N → compressedPoint s η N j ∉ A)
    (hoff : compressedPoint s η N 0 = compressedPoint s η N (compressedLength s η N) ∨
      compressedPoint s η N (compressedLength s η N) ∉
        coordinatePlane (compressedPoint s η N 0) {compressedAxis s η N 0})
    (hused : 3 ≤ (axesOf (compressedWalk s η N hη) (compressedGraph_axisAligned hη) hd).card) :
    deficit (recorded A (compressedPoint s η N) (compressedLength s η N)) ≥ deficit A + 2 := by
  let u := compressedPoint s η N 0
  let v := compressedPoint s η N (compressedLength s η N)
  let w := compressedWalk s η N hη
  let K := compressedLength s η N
  let G := compressedGraph s η N
  let hG := compressedGraph_axisAligned (s := s) (N := N) hη
  have hlen : w.length = K := compressedWalk_length hη
  have hpos : 0 < K := compressed_length_pos hN
  have hn : ¬w.Nil := fun h => by have hh := Walk.length_eq_zero_iff.mpr h; omega
  have ht : w.IsTrail := compressedWalk_isTrail hη hfirst
  have hold' : ∀ z ∈ walkVertices w, z ∈ A → z = u ∨ z = v := by
    intro z hz hzA
    change z ∈ w.support at hz
    obtain ⟨j,he,hj⟩ := Walk.mem_support_iff_exists_getVert.mp hz
    have hjK : j ≤ K := by omega
    rw [show w.getVert j = compressedPoint s η N j from compressedWalk_getVert hη hjK] at he
    by_cases h : j = 0
    · exact Or.inl (by simpa [h,u] using he.symm)
    · by_cases hh : j = K
      · exact Or.inr (by simpa [hh,v,K] using he.symm)
      · exact False.elim (hold j (by omega) (by omega) (he ▸ hzA))
  have assemble (base : EarWalk G) (es : List (EarWalk G))
      (hbu : base.1 = u) (hbv : base.2.1 = v)
      (hb : base.1 = base.2.1 ∨ base.1 ∉ base.2.2.val.support.tail)
      (hgeom : AttachedEars G (earVertices base) es)
      (hcover : (w.edges : Multiset (Sym2 (Site d))) = earEdges base + (es.map earEdges).sum)
      (hbase : 2 ≤ (axesOf base.2.2.val hG hd).card) :
      deficit (recorded A (compressedPoint s η N) K) ≥ deficit A + 2 := by
    obtain ⟨hrel,htrails,hsupp⟩ := attach_firstOldHit_partition w A base es hn ht hb
      hbu hbv huA hvA hold' hgeom hcover
    have htwo := threeAxis_relative_deficit hG hd w A base es hcover hgeom hrel
      (fun e he => compressed_ear_one_axis_open hη hfirst hd e (htrails e (List.mem_cons_of_mem _ he)))
      hbase hused
    have hsupp' : (base::es).foldl addEarVertices A = A ∪ w.support.toFinset := by
      exact hsupp
    rw [hsupp',show w.support.toFinset = _ from compressedWalk_support hη] at htwo
    exact htwo
  by_cases huv : u = v
  · let wc := w.copy rfl huv.symm
    have htc : wc.IsCircuit := ⟨by simpa [wc] using ht,fun h => hn (by simpa [wc] using h)⟩
    obtain ⟨c,hcu,es,hgeom,hcover⟩ := closedOldTrail_rooted_base wc htc
    let base : EarWalk G := ⟨c.1,c.1,c.2.val,by have := c.2.property.three_le_length; omega,
      c.2.property.support_nodup⟩
    apply assemble base es hcu (hcu.trans huv) (Or.inl rfl) hgeom
    · simpa [wc,base,earEdges,cycleEdges] using hcover
    · exact compressedCycle_two_axes hη hfirst hd c
  · have hstart : u ∉ w.support.tail := by
      intro hu
      obtain ⟨j,hj,hjl,he⟩ := tail_point w hu
      have hjK : j ≤ K := by omega
      rw [show w.getVert j = compressedPoint s η N j from compressedWalk_getVert hη hjK] at he
      by_cases he' : j = K
      · exact huv (by simpa [he',v,K] using he.symm)
      · exact hold j hj (by omega) (he ▸ huA)
    obtain ⟨base,hbu,hbv,hb,hhead,es,hgeom,hcover⟩ := openOldTrail_base_and_ears w ht huv hstart
    apply assemble base es hbu hbv (Or.inr hb) hgeom hcover
    apply first_axis_base_two w hG hd hn (compressedAxis s η N 0) _ (hoff.resolve_left huv) base
      hbu hbv hhead
    rw [show w.getVert 1 = compressedPoint s η N 1 from compressedWalk_getVert hη (by omega)]
    intro he
    apply compressedPoint_ne hη hpos
    funext i
    by_cases hi : i = compressedAxis s η N 0
    · subst i; exact he
    · exact compressedPoint_axial hη hpos hi

end LorentzMirror.Escape.RootLate
