import LorentzMirror.Escape.RootLate.TrailPlane

open SimpleGraph
open scoped Classical

namespace LorentzMirror.Escape.RootLate

open Coefficient

variable {d : ℕ} {G : SimpleGraph (Site d)} (hG : AxisAligned G) (hd : 0 < d)

private theorem axis_changes_on_edge {u v : Site d} (w : G.Walk u v) {j : ℕ}
    (hj : j < w.length) : w.getVert j (walkAxis w hG hd j) ≠ w.getVert (j+1) (walkAxis w hG hd j) := by
  intro he
  apply (w.adj_getVert_succ hj).ne
  funext i
  by_cases hi : i = walkAxis w hG hd j
  · simpa [hi] using he
  · exact (walkAxis_off w hG hd hj i hi).symm

private theorem changed_axis_mem {u v a b : Site d} (w : G.Walk u v) (i : Fin d)
    (hedge : s(a,b) ∈ w.edges) (hne : a i ≠ b i) : i ∈ axesOf w hG hd := by
  obtain ⟨j,hj,he⟩ := (Walk.mk_mem_edges_iff_exists w).mp hedge
  have hh : i = walkAxis w hG hd j := by
    by_contra h
    have hf := walkAxis_off w hG hd hj i h
    rcases Sym2.eq_iff.mp he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · rw [h₁,h₂] at hf
      exact hne hf.symm
    · rw [h₁,h₂] at hf
      exact hne hf
  exact Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,hh.symm⟩

private theorem mem_sum_earEdges {c : Sym2 (Site d)} {es : List (EarWalk G)} :
    c ∈ (es.map earEdges).sum → ∃ e ∈ es, c ∈ earEdges e := by
  induction es with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons,List.sum_cons,Multiset.mem_add,List.mem_cons]
    rintro (he | he)
    · exact ⟨e,Or.inl rfl,he⟩
    · obtain ⟨a,ha,hm⟩ := ih he
      exact ⟨a,Or.inr ha,hm⟩

theorem trail_axes_of_ear_partition {u v : Site d} (w : G.Walk u v)
    (base : EarWalk G) (es : List (EarWalk G))
    (hcover : (w.edges : Multiset (Sym2 (Site d))) = earEdges base + (es.map earEdges).sum)
    (A : Finset (Fin d)) (hbase : axesOf base.2.2.val hG hd ⊆ A)
    (hears : ∀ e ∈ es, axesOf e.2.2.val hG hd ⊆ A) :
    axesOf w hG hd ⊆ A := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
  have hj' := Finset.mem_range.mp hj
  have he : s(w.getVert j,w.getVert (j+1)) ∈ w.edges :=
    (Walk.mk_mem_edges_iff_exists w).mpr ⟨j,hj',rfl⟩
  have hm : s(w.getVert j,w.getVert (j+1)) ∈
      earEdges base + (es.map earEdges).sum := hcover ▸ he
  have hdiff := axis_changes_on_edge hG hd w hj'
  rcases Multiset.mem_add.mp hm with hb | hh
  · exact hbase (changed_axis_mem hG hd base.2.2.val _ hb hdiff)
  · obtain ⟨e,hE,heE⟩ := mem_sum_earEdges hh
    exact hears e hE (changed_axis_mem hG hd e.2.2.val _ heE hdiff)

/-- If a post-seed trail uses at least three axes, a base using at least
two axes cannot be followed only by open one-axis ears under a relative
deficit of one. The old record affects the deficit, while the plane is
built from the base support and the geometrically attached ears. -/
theorem threeAxis_relative_deficit {u v : Site d} (w : G.Walk u v)
    (A : Finset (Site d)) (base : EarWalk G) (es : List (EarWalk G))
    (hcover : (w.edges : Multiset (Sym2 (Site d))) = earEdges base + (es.map earEdges).sum)
    (hgeom : AttachedEars G (earVertices base) es)
    (hrel : AttachedEars G (A : Set (Site d)) (base::es))
    (hopen : ∀ e ∈ es, (axesOf e.2.2.val hG hd).card = 1 → e.1 ≠ e.2.1)
    (hbase : 2 ≤ (axesOf base.2.2.val hG hd).card)
    (hused : 3 ≤ (axesOf w hG hd).card) :
    deficit ((base::es).foldl addEarVertices A) ≥ deficit A + 2 := by
  by_contra! h
  have hb := relative_smallDeficit_base_axes hG hd A base es hrel hbase (by omega)
  let J := axesOf base.2.2.val hG hd
  have he : earVertices base ⊆ coordinatePlane base.1 J :=
    walk_in_coordinatePlane base.2.2.val hG hd J (fun _ _ => rfl) (by rfl)
  have hp := AttachedEars.axes_subset_plane hG hd hgeom base.1 J he
    (fun e he => ⟨hb.2 e he,hopen e he (hb.2 e he)⟩)
  have hs := Finset.card_le_card (trail_axes_of_ear_partition hG hd w base es hcover J (by rfl) hp)
  change (axesOf w hG hd).card ≤ (axesOf base.2.2.val hG hd).card at hs
  omega

end LorentzMirror.Escape.RootLate
