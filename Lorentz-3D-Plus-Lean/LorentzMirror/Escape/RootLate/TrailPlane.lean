import LorentzMirror.Escape.RootLate.OldEndpointTrail
import LorentzMirror.Escape.Coefficient.PhysicalRays

open SimpleGraph

namespace LorentzMirror.Escape.RootLate

open Coefficient

def coordinatePlane {d : ℕ} (x : Site d) (A : Finset (Fin d)) : Set (Site d) :=
  {z | ∀ i ∉ A, z i = x i}

theorem walk_in_coordinatePlane {d : ℕ} {G : SimpleGraph (Site d)}
    {u v x : Site d} (w : G.Walk u v) (hG : AxisAligned G) (hd : 0 < d)
    (A : Finset (Fin d)) (hu : u ∈ coordinatePlane x A) (haxes : axesOf w hG hd ⊆ A) :
    walkVertices w ⊆ coordinatePlane x A := by
  intro z hz i hi
  obtain ⟨n,he,hn⟩ := Walk.mem_support_iff_exists_getVert.mp hz
  rw [← he]
  clear he hz
  induction n with
  | zero => simpa using hu i hi
  | succ n ih =>
    have hn' : n < w.length := hn
    have hmem : walkAxis w hG hd n ∈ A :=
      haxes (Finset.mem_image.mpr ⟨n,Finset.mem_range.mpr hn',rfl⟩)
    rw [walkAxis_off w hG hd hn' i (fun e => hi (e ▸ hmem))]
    exact ih (by omega)

theorem ear_one_axis_in_plane {d : ℕ} {G : SimpleGraph (Site d)}
    (hG : AxisAligned G) (hd : 0 < d) (e : EarWalk G) (x : Site d)
    (A : Finset (Fin d)) (h₁ : e.1 ∈ coordinatePlane x A)
    (h₂ : e.2.1 ∈ coordinatePlane x A) (hne : e.1 ≠ e.2.1)
    (hcard : (axesOf e.2.2.val hG hd).card = 1) :
    axesOf e.2.2.val hG hd ⊆ A ∧ earVertices e ⊆ coordinatePlane x A := by
  obtain ⟨k,hk⟩ := Finset.card_eq_one.mp hcard
  have he : k ∈ A := by
    by_contra hka
    have hplane := walk_in_coordinatePlane (x := e.1) e.2.2.val hG hd {k}
      (fun _ _ => rfl) (by rw [hk])
    have hright : e.2.1 ∈ coordinatePlane e.1 {k} :=
      hplane e.2.2.val.end_mem_support
    apply hne
    funext i
    by_cases hi : i = k
    · subst i
      exact (h₁ k hka).trans (h₂ k hka).symm
    · exact (hright _ (by simpa using hi)).symm
  have ha : axesOf e.2.2.val hG hd ⊆ A := by rw [hk]; simpa
  exact ⟨ha,walk_in_coordinatePlane e.2.2.val hG hd A h₁ ha⟩

/-- The compressed physical graph has no closed simple ear that uses
only one axis. This applies to any extracted post-seed subtrail before
the first directed return. -/
theorem compressed_ear_one_axis_open {d : ℕ} {s : State d} {η : MarkedEnvironment d} {N : ℕ}
    (hη : ValidMarks η) (hfirst : ∀ j, 0 < j → j < N → walk s η j ≠ s)
    (hd : 0 < d) (e : EarWalk (compressedGraph s η N)) (ht : e.2.2.val.IsTrail)
    (hcard : (axesOf e.2.2.val (compressedGraph_axisAligned hη) hd).card = 1) :
    e.1 ≠ e.2.1 := by
  rcases e with ⟨u,v,w⟩
  intro h
  change u = v at h
  subst v
  let c : RootedCycle (compressedGraph s η N) :=
    ⟨u,w.val,⟨⟨ht,by
      intro hn
      have h := congrArg Walk.length hn
      exact w.property.1.ne' h⟩,w.property.2⟩⟩
  have htwo := compressedCycle_two_axes hη hfirst hd c
  change (axesOf w.val (compressedGraph_axisAligned hη) hd).card = 1 at hcard
  change 2 ≤ (axesOf w.val (compressedGraph_axisAligned hη) hd).card at htwo
  omega

/-- Attaching one-axis open ears never enlarges the set of axes
of the physical plane already occupied by the base. -/
theorem AttachedEars.axes_subset_plane {d : ℕ} {G : SimpleGraph (Site d)}
    (hG : AxisAligned G) (hd : 0 < d) {S : Set (Site d)} {es : List (EarWalk G)}
    (h : AttachedEars G S es) (x : Site d) (A : Finset (Fin d))
    (hS : S ⊆ coordinatePlane x A)
    (hone : ∀ e ∈ es, (axesOf e.2.2.val hG hd).card = 1 ∧ e.1 ≠ e.2.1) :
    ∀ e ∈ es, axesOf e.2.2.val hG hd ⊆ A := by
  induction h with
  | nil => simp
  | @cons S e es h₁ h₂ _ htail ih =>
    have hh := hone e (List.mem_cons_self)
    have he := ear_one_axis_in_plane hG hd e x A (hS h₁) (hS h₂) hh.2 hh.1
    have ha : S ∪ earVertices e ⊆ coordinatePlane x A := Set.union_subset hS he.2
    intro a hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact he.1
    · exact ih ha (fun e he => hone e (List.mem_cons_of_mem _ he)) a hmem

private theorem list_sum_nonneg_and_term_le {T : Type*} (f : T → ℤ)
    (hf : ∀ t, 0 ≤ f t) (l : List T) :
    0 ≤ (l.map f).sum ∧ ∀ t ∈ l, f t ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons]
    refine ⟨add_nonneg (hf a) ih.1,?_⟩
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact le_add_of_nonneg_right ih.1
    · exact (ih.2 t ht).trans (le_add_of_nonneg_left (hf a))

/-- A relative deficit of at most one, after a base using at least two
axes, forces the base onto exactly two axes and every further attached
ear onto one. The initial old set is retained in the deficit. -/
theorem relative_smallDeficit_base_axes {d : ℕ} {G : SimpleGraph (Site d)}
    (hG : AxisAligned G) (hd : 0 < d) (A : Finset (Site d))
    (base : EarWalk G) (es : List (EarWalk G))
    (h : AttachedEars G (A : Set (Site d)) (base::es))
    (hbase : 2 ≤ (axesOf base.2.2.val hG hd).card)
    (hbudget : deficit ((base::es).foldl addEarVertices A) ≤ deficit A+1) :
    (axesOf base.2.2.val hG hd).card = 2 ∧ ∀ e ∈ es, (axesOf e.2.2.val hG hd).card = 1 := by
  let f := fun e : EarWalk G => ((axesOf e.2.2.val hG hd).card : ℤ)-1
  have hf (e : EarWalk G) : 0 ≤ f e := by
    have hp := Finset.card_pos.mpr (axesOf_ear_nonempty e hG hd)
    dsimp [f]
    omega
  have hs := list_sum_nonneg_and_term_le f hf es
  have hi := h.deficit_increase hG hd
  change deficit A + ((base::es).map f).sum ≤ _ at hi
  rw [List.map_cons,List.sum_cons] at hi
  have hb : (2:ℤ) ≤ (axesOf base.2.2.val hG hd).card := by exact_mod_cast hbase
  have hb' : f base = 1 := by
    have hbase' : 1 ≤ f base := by dsimp [f]; omega
    omega
  refine ⟨by dsimp [f] at hb'; omega,?_⟩
  intro e he
  have h₁ := hs.2 e he
  have h₂ := hf e
  change (0:ℤ) ≤ (axesOf e.2.2.val hG hd).card-1 at h₂
  change ((axesOf e.2.2.val hG hd).card : ℤ)-1 ≤ _ at h₁
  omega

end LorentzMirror.Escape.RootLate
