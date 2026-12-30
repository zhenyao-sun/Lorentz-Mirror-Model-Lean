import LorentzMirror.Escape.RootLate.TrailAxisCover
import LorentzMirror.Escape.Coefficient.PhysicalDeficit

open SimpleGraph
open scoped Classical

namespace LorentzMirror.Escape.RootLate

open Coefficient

variable {V : Type*} {G : SimpleGraph V} [DecidableEq V]

private theorem mem_ear_sum {es : List (EarWalk G)} {a : Sym2 V} :
    a ∈ (es.map earEdges).sum ↔ ∃ e ∈ es, a ∈ e.2.2.val.edges := by
  induction es with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons,List.sum_cons,Multiset.mem_add,ih,List.mem_cons,earEdges,Multiset.mem_coe]
    aesop

private theorem mem_fold_ear {A : Finset V} {es : List (EarWalk G)} {z : V} :
    z ∈ es.foldl (fun S e => S ∪ e.2.2.val.support.toFinset) A ↔
      z ∈ A ∨ ∃ e ∈ es, z ∈ e.2.2.val.support := by
  induction es generalizing A with
  | nil => simp
  | cons e es ih =>
    rw [List.foldl_cons,ih]
    simp only [Finset.mem_union,List.mem_toFinset,List.mem_cons]
    aesop

theorem support_oldHit_ear_partition {u v : V} (w : G.Walk u v) (A : Finset V)
    (es : List (EarWalk G)) (hn : ¬w.Nil)
    (he : (w.edges : Multiset (Sym2 V)) = (es.map earEdges).sum) :
    es.foldl (fun S e => S ∪ e.2.2.val.support.toFinset) A = A ∪ w.support.toFinset := by
  ext z
  rw [mem_fold_ear,Finset.mem_union,List.mem_toFinset]
  apply or_congr_right
  rw [Walk.mem_support_iff_exists_mem_edges_of_not_nil hn]
  constructor
  · rintro ⟨e,he',hz⟩
    have hne : ¬e.2.2.val.Nil := fun h => e.2.2.property.1.ne' (Walk.length_eq_zero_iff.mpr h)
    obtain ⟨a,ha,hza⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil hne).mp hz
    refine ⟨a,?_,hza⟩
    change a ∈ (w.edges : Multiset (Sym2 V))
    rw [he]
    exact mem_ear_sum.mpr ⟨e,he',ha⟩
  · rintro ⟨a,ha,hz⟩
    change a ∈ (w.edges : Multiset (Sym2 V)) at ha
    rw [he] at ha
    obtain ⟨e,he',ha'⟩ := mem_ear_sum.mp ha
    have hne : ¬e.2.2.val.Nil := fun h => e.2.2.property.1.ne' (Walk.length_eq_zero_iff.mpr h)
    exact ⟨e,he',(Walk.mem_support_iff_exists_mem_edges_of_not_nil hne).mpr ⟨a,ha',hz⟩⟩

private theorem ear_support_subset {u v : V} (w : G.Walk u v) (es : List (EarWalk G))
    (hn : ¬w.Nil) (he : (w.edges : Multiset (Sym2 V)) = (es.map earEdges).sum)
    {e : EarWalk G} (hme : e ∈ es) : earVertices e ⊆ walkVertices w := by
  intro z hz
  have hs := support_oldHit_ear_partition w ∅ es hn he
  have hh := (mem_fold_ear (A := (∅ : Finset V))).mpr (Or.inr ⟨e,hme,hz⟩)
  simpa [hs,walkVertices] using hh

private theorem interior_not_endpoints {u v : V} (w : G.Walk u v)
    (hnd : w.support.tail.Nodup) (hstart : u = v ∨ u ∉ w.support.tail)
    (i : ℕ) (hi : 0 < i) (hil : i < w.length) :
    w.getVert i ≠ u ∧ w.getVert i ≠ v := by
  have htail (k : ℕ) (hk : k < w.length) :
      w.support.tail[k]'(by simpa [Walk.length_support] using hk) = w.getVert (k+1) := by
    rw [List.getElem_tail]
    exact w.support_getElem_eq_getVert _
  have hlt (k : ℕ) (hk : k < w.length) : k < w.support.tail.length := by
    simpa [Walk.length_support] using hk
  have hv : w.getVert i ≠ v := by
    intro he
    have heq : w.support.tail[i-1]'(hlt _ (by omega)) =
        w.support.tail[w.length-1]'(hlt _ (by omega)) := by
      rw [htail (i-1) (by omega),htail (w.length-1) (by omega),show i-1+1 = i by omega,show w.length-1+1 = w.length by omega,
        Walk.getVert_length,he] <;> omega
    have hh := hnd.getElem_inj_iff.mp heq
    omega
  refine ⟨?_,hv⟩
  rcases hstart with rfl | h
  · exact hv
  · intro he
    have hm := List.getElem_mem (l := w.support.tail) (n := i-1) (hlt _ (by omega))
    rw [htail (i-1) (by omega),show i-1+1 = i by omega,he] at hm
    exact h hm


/-- The old-hit edge partition is attached both in geometric order
and in the actual pre-seed record. -/
theorem attach_firstOldHit_partition {u v : V} (w : G.Walk u v) (A : Finset V)
    (base : EarWalk G) (es : List (EarWalk G))
    (hn : ¬w.Nil) (ht : w.IsTrail)
    (hb : base.1 = base.2.1 ∨ base.1 ∉ base.2.2.val.support.tail)
    (hu : base.1 = u) (hv : base.2.1 = v)
    (huA : u ∈ A) (hvA : v ∈ A)
    (hold : ∀ z ∈ walkVertices w, z ∈ A → z = u ∨ z = v)
    (hgeom : AttachedEars G (earVertices base) es)
    (he : (w.edges : Multiset (Sym2 V)) = earEdges base + (es.map earEdges).sum) :
    AttachedEars G (A : Set V) (base::es) ∧
      (∀ e ∈ base::es, e.2.2.val.IsTrail) ∧
      (base::es).foldl (fun S e => S ∪ e.2.2.val.support.toFinset) A = A ∪ w.support.toFinset
      := by
  have he' : (w.edges : Multiset (Sym2 V)) = ((base::es).map earEdges).sum := he
  have hsub {e : EarWalk G} (hme : e ∈ base::es) : earVertices e ⊆ walkVertices w :=
    ear_support_subset w _ hn he' hme
  have huS : u ∈ earVertices base := hu ▸ base.2.2.val.start_mem_support
  have hvS : v ∈ earVertices base := hv ▸ base.2.2.val.end_mem_support
  refine ⟨.cons (hu.symm ▸ huA) (hv.symm ▸ hvA) ?_ ?_, ?_,support_oldHit_ear_partition w A _ hn he'⟩
  · intro i hi hil hiA
    have him : base.2.2.val.getVert i ∈ walkVertices w :=
      hsub (by simp) (base.2.2.val.getVert_mem_support i)
    obtain ⟨hneU,hneV⟩ := interior_not_endpoints base.2.2.val base.2.2.property.2 hb i hi hil
    rcases hold _ him hiA with he | he
    · exact hneU (he.trans hu.symm)
    · exact hneV (he.trans hv.symm)
  · apply attachedEars_add_old hgeom
    intro e hem i hi hil hiA
    rcases hold _ (hsub (List.mem_cons_of_mem _ hem) (e.2.2.val.getVert_mem_support i)) hiA with h | h
    · exact h ▸ huS
    · exact h ▸ hvS
  · intro e hem
    rw [Walk.isTrail_def] at ht ⊢
    have hw : (w.edges : Multiset (Sym2 V)).Nodup := ht
    rw [he'] at hw
    have hle : earEdges e ≤ ((base::es).map earEdges).sum :=
      List.le_sum_of_mem (List.mem_map.mpr ⟨e,hem,rfl⟩)
    exact Multiset.nodup_of_le hle hw


/-- Closed loop erasure preserves the orientation and the root of the
first-edge base cycle. -/
theorem closedOldTrail_rooted_base {u : V} (w : G.Walk u u) (ht : w.IsCircuit) :
    ∃ c : RootedCycle G, c.1 = u ∧
      ∃ es : List (EarWalk G), AttachedEars G (cycleVertices c) es ∧
        (w.edges : Multiset (Sym2 V)) = cycleEdges c + (es.map earEdges).sum := by
  cases w with
  | nil => exact (ht.not_nil (by simp)).elim
  | cons h w =>
    have hh := (Walk.isTrail_cons h w).mp ht.isTrail
    let c : RootedCycle G := ⟨_,Walk.cons h w.bypass,ht.isCycle_cycleBypass⟩
    obtain ⟨cs,ha,he⟩ := bypass_attachedCycles w hh.1
    have hc : AttachedCycles G (cycleVertices c) cs := ha.mono
      (fun _ hv => List.mem_cons_of_mem _ hv)
    obtain ⟨es,hes,hce,_⟩ := hc.toEars
    refine ⟨c,rfl,es,hes,?_⟩
    simp only [hce,Walk.edges_cons,cycleEdges,c,← Multiset.cons_coe]
    rw [he]
    simp only [← Multiset.singleton_add,add_assoc]

end LorentzMirror.Escape.RootLate
