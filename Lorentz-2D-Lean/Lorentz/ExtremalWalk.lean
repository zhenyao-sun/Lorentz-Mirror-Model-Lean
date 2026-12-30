module

public import Lorentz.ErasedWalk

@[expose] public section

namespace Lorentz.Geometry

/-- A vertex occurrence on a finite walk, including its starting vertex. -/
def walkVertices (u : Vertex) (l : List Dart) : List Vertex := u :: l.map Dart.head

theorem EdgeWalk.splitAt_vertex {u v p : Vertex} {l : List Dart} (h : EdgeWalk u l v)
    (hp : p ∈ walkVertices u l) :
    ∃ before after, l = before ++ after ∧ EdgeWalk u before p ∧ EdgeWalk p after v := by
  induction h with
  | nil u =>
    have he : p = u := by simpa [walkVertices] using hp
    subst p
    exact ⟨[],[],rfl,.nil _,.nil _⟩
  | @cons d l v h ih =>
    change p ∈ d.tail :: d.head :: l.map Dart.head at hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨[],d::l,rfl,.nil _,.cons h⟩
    · obtain ⟨before,after,he,hbefore,hafter⟩ := ih hp
      exact ⟨d::before,after,by rw [he]; rfl,.cons hbefore,hafter⟩

theorem EdgeWalk.end_mem_walkVertices {u v : Vertex} {l : List Dart} (h : EdgeWalk u l v) :
    v ∈ walkVertices u l := by
  induction h with
  | nil u => simp [walkVertices]
  | @cons d l v h ih => exact List.mem_cons_of_mem _ ih

theorem EdgeWalk.dart_endpoints_mem_walkVertices {u v : Vertex} {l : List Dart} (h : EdgeWalk u l v)
    {d : Dart} (hd : d ∈ l) : d.tail ∈ walkVertices u l ∧ d.head ∈ walkVertices u l := by
  induction h with
  | nil _ => simp at hd
  | @cons e l v h ih =>
    rcases List.mem_cons.mp hd with rfl | hd
    · simp [walkVertices]
    · exact (ih hd).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)

/-- From a coordinate minimum of a walk, continue along its suffix to its
end, without ever crossing below the selected supporting extremum. -/
theorem EdgeWalk.min_coordinate_suffix {u v : Vertex} {l : List Dart} (h : EdgeWalk u l v) (f : Vertex → ℤ) :
    ∃ p ∈ walkVertices u l, ∃ after : List Dart, after.Sublist l ∧ EdgeWalk p after v ∧
      (∀ w ∈ walkVertices u l, f p ≤ f w) ∧ ∀ d ∈ after, f p ≤ f d.tail ∧ f p ≤ f d.head := by
  classical
  let vals := (walkVertices u l).toFinset.image f
  have hne : vals.Nonempty := ⟨f u,Finset.mem_image_of_mem _ (List.mem_toFinset.mpr (by simp [walkVertices]))⟩
  obtain ⟨p,hp,he⟩ := Finset.mem_image.mp (Finset.min'_mem vals hne)
  have hmin (w) (hw : w ∈ walkVertices u l) : f p ≤ f w := by
    rw [he]
    exact Finset.min'_le vals _ (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hw))
  obtain ⟨bef,aft,hs,_,ha⟩ := h.splitAt_vertex (List.mem_toFinset.mp hp)
  have hsub : aft.Sublist l := hs.symm ▸ List.sublist_append_right _ _
  exact ⟨p,List.mem_toFinset.mp hp,aft,hsub,ha,hmin,fun d hd ↦
    (h.dart_endpoints_mem_walkVertices (hsub.subset hd)).imp (hmin _) (hmin _)⟩

/-- A closed walk can be cut at an extremal vertex and then followed to
any other vertex, using only its own directed bonds. -/
theorem EdgeWalk.closed_supporting_arc {u : Vertex} {l : List Dart} (h : EdgeWalk u l u)
    (f : Vertex → ℤ) (near far : Vertex) (hn : near ∈ walkVertices u l) (hf : far ∈ walkVertices u l)
    (hmin : ∀ w ∈ walkVertices u l, f near ≤ f w) :
    ∃ arc : List Dart, EdgeWalk near arc far ∧
      (∀ d ∈ arc, d ∈ l) ∧ ∀ d ∈ arc, f near ≤ f d.tail ∧ f near ≤ f d.head := by
  obtain ⟨bef,aft,he,hb,ha⟩ := h.splitAt_vertex hn
  have hloop := ha.append hb
  have hF : far ∈ walkVertices near (aft ++ bef) := by
    rw [he] at hf
    simp only [walkVertices, List.mem_cons, List.map_append, List.mem_append] at hf ⊢
    rcases hf with rfl | hf | hf
    · have hu := ha.end_mem_walkVertices
      simp only [walkVertices, List.mem_cons] at hu
      exact hu.imp id Or.inl
    · exact Or.inr (Or.inr hf)
    · exact Or.inr (Or.inl hf)
  obtain ⟨arc,_,hrot,harc,_⟩ := hloop.splitAt_vertex hF
  have hd (d) (hm : d ∈ arc) : d ∈ l := by
    have hR : d ∈ aft ++ bef := hrot.symm ▸ List.mem_append_left _ hm
    rw [he, List.mem_append] at ⊢
    exact (List.mem_append.mp hR).symm
  exact ⟨arc,harc,hd,fun d hm ↦ (h.dart_endpoints_mem_walkVertices (hd d hm)).imp (hmin _) (hmin _)⟩

end Lorentz.Geometry
