import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps

namespace LorentzMirror.Retention

open SimpleGraph

/-- A distance bound witnessed by finite edge walks. -/
def HasWalkBound {V : Type*} (G : SimpleGraph V) (N : ℕ) : Prop :=
  ∀ a b, ∃ w : G.Walk a b, w.length ≤ N

theorem pathGraph_walk_bound (n : ℕ) : HasWalkBound (pathGraph n) (n - 1) := by
  have forward (a b : Fin n) (h : a.val ≤ b.val) :
      ∃ w : (pathGraph n).Walk a b, w.length = b.val - a.val := by
    suffices h' : ∀ m (a b : Fin n), b.val = a.val + m →
        ∃ w : (pathGraph n).Walk a b, w.length = m by
      exact h' _ a b (by omega)
    intro m
    induction m with
    | zero =>
      intro a b h
      have hab : a = b := Fin.ext (by omega)
      subst b
      exact ⟨.nil, rfl⟩
    | succ m ih =>
      intro a b h
      let c : Fin n := ⟨a.val + 1, by have := b.isLt; omega⟩
      obtain ⟨w, hw⟩ := ih c b (by dsimp [c]; omega)
      refine ⟨.cons ((pathGraph_adj).mpr (Or.inl rfl)) w, ?_⟩
      simp [hw]
  intro a b
  rcases le_total a.val b.val with hab | hba
  · obtain ⟨w, hw⟩ := forward a b hab
    exact ⟨w, by have := b.isLt; omega⟩
  · obtain ⟨w, hw⟩ := forward b a hba
    exact ⟨w.reverse, by rw [Walk.length_reverse]; have := a.isLt; omega⟩

theorem boxProd_walk_bound {L C : Type*} {G : SimpleGraph L} {H : SimpleGraph C}
    {m n : ℕ} (hG : HasWalkBound G m) (hH : HasWalkBound H n) :
    HasWalkBound (G □ H) (m + n) := by
  rintro ⟨a,c⟩ ⟨b,d⟩
  obtain ⟨u, hu⟩ := hG a b
  obtain ⟨v, hv⟩ := hH c d
  let ul := u.map (boxProdLeft G H c).toHom
  let vl := v.map (boxProdRight G H b).toHom
  refine ⟨ul.append vl, ?_⟩
  calc
    (ul.append vl).length = ul.length + vl.length := Walk.length_append ul vl
    _ ≤ _ := Nat.add_le_add (by simpa only [ul, Walk.length_map] using hu)
      (by simpa only [vl, Walk.length_map] using hv)

theorem pathGraph_neighbor {n : ℕ} (hn : 2 ≤ n) (a : Fin n) :
    ∃ b, (pathGraph n).Adj a b := by
  by_cases h : a.val + 1 < n
  · exact ⟨⟨a.val + 1, h⟩, pathGraph_adj.mpr (Or.inl rfl)⟩
  · exact ⟨⟨a.val - 1, by have := a.isLt; omega⟩,
      pathGraph_adj.mpr (Or.inr (by have := a.isLt; dsimp; omega))⟩

theorem boxProd_two_neighbors {L C : Type*} {G : SimpleGraph L} {H : SimpleGraph C}
    (hG : ∀ a, ∃ b, G.Adj a b) (hH : ∀ x, ∃ y, H.Adj x y) (x : L × C) :
    ∃ y z, (G □ H).Adj x y ∧ (G □ H).Adj x z ∧ y ≠ z := by
  obtain ⟨b, hb⟩ := hG x.1
  obtain ⟨c, hc⟩ := hH x.2
  exact ⟨(b, x.2), (x.1, c), Or.inl ⟨hb,rfl⟩, Or.inr ⟨hc,rfl⟩,
    fun he => hb.ne (congrArg Prod.fst he).symm⟩

/-- In a rectangular product, after deleting at most two points, a walk can
step into an intact column, reach an intact layer, and continue within that
layer. The bound keeps track of the two detours and the two column traversals. -/
theorem boxProd_delete_two_walk_bound {L C : Type*} [Fintype L] [DecidableEq L] [DecidableEq C]
    {G : SimpleGraph L} {H : SimpleGraph C} {m n : ℕ}
    (hL : 3 ≤ Fintype.card L) (hG : HasWalkBound G m) (hH : HasWalkBound H n)
    (hN : ∀ c, ∃ d e, H.Adj c d ∧ H.Adj c e ∧ d ≠ e)
    (deleted : Finset (L × C)) (hdeleted : deleted.card ≤ 2) :
    HasWalkBound ((G □ H).induce {x | x ∉ deleted}) (2 * (m + 1) + n) := by
  classical
  let good : Set (L × C) := {x | x ∉ deleted}
  let K := (G □ H).induce good
  let layers := deleted.image Prod.fst
  let columns := deleted.image Prod.snd
  have hLayers : layers.card ≤ 2 := Finset.card_image_le.trans hdeleted
  have hCols : columns.card ≤ 2 := Finset.card_image_le.trans hdeleted
  obtain ⟨l, hl⟩ : ∃ l, l ∉ layers := by
    by_contra! h
    have hall := Finset.eq_univ_of_forall h
    rw [hall, Finset.card_univ] at hLayers
    omega
  have layer_good (c : C) : (l, c) ∈ good :=
    fun hx => hl (Finset.mem_image.mpr ⟨(l,c), hx, rfl⟩)
  have column_good {c : C} (hc : c ∉ columns) (a : L) : (a,c) ∈ good :=
    fun hx => hc (Finset.mem_image.mpr ⟨(a,c), hx, rfl⟩)
  let layer : H →g K :=
    ⟨fun c => ⟨(l,c), layer_good c⟩, fun hac => Or.inr ⟨hac, rfl⟩⟩
  let column (c : C) (hc : c ∉ columns) : G →g K :=
    ⟨fun a => ⟨(a,c), column_good hc a⟩, fun hac => Or.inl ⟨hac, rfl⟩⟩
  have find_column (x : good) : ∃ c, ∃ w : K.Walk x (layer c), w.length ≤ m+1 := by
    rcases x with ⟨⟨a,c⟩, hx⟩
    by_cases hc : c ∈ columns
    · obtain ⟨d, e, hd, he, hne⟩ := hN c
      have hout : d ∉ columns ∨ e ∉ columns := by
        by_contra! hh
        have h : ({c,d,e} : Finset C) ⊆ columns := by
          intro x hx
          simp at hx
          rcases hx with rfl | rfl | rfl
          · exact hc
          · exact hh.1
          · exact hh.2
        have h3 := (Finset.card_triple_eq_three_iff.mpr ⟨hd.ne, he.ne, hne⟩)
        have hb := Finset.card_le_card h
        omega
      obtain ⟨z, hz, ho⟩ : ∃ z, H.Adj c z ∧ z ∉ columns :=
        hout.elim (fun h => ⟨d,hd,h⟩) (fun h => ⟨e,he,h⟩)
      obtain ⟨w, hw⟩ := hG a l
      have hed : K.Adj ⟨(a,c), hx⟩ (column z ho a) := Or.inr ⟨hz, rfl⟩
      refine ⟨z, .cons hed (w.map (column z ho)), ?_⟩
      simpa [Walk.length_map] using Nat.add_le_add_right hw 1
    · obtain ⟨w, hw⟩ := hG a l
      exact ⟨c, w.map (column c hc), by rw [Walk.length_map]; omega⟩
  intro x y
  obtain ⟨c, u, hu⟩ := find_column x
  obtain ⟨d, v, hv⟩ := find_column y
  obtain ⟨w, hw⟩ := hH c d
  refine ⟨(u.append (w.map layer)).append v.reverse, ?_⟩
  simp only [Walk.length_append, Walk.length_map, Walk.length_reverse]
  omega

/-- Deleting at most two children in a three-dimensional rectangular grid
with side lengths at least three leaves an explicit detour length bound. -/
theorem rectangularGrid3_delete_two_walk_bound (a b c : ℕ)
    (ha : 3 ≤ a) (hb : 3 ≤ b) (hc : 3 ≤ c) (deleted : Finset (Fin a × (Fin b × Fin c)))
    (hdeleted : deleted.card ≤ 2) :
    HasWalkBound ((pathGraph a □ (pathGraph b □ pathGraph c)).induce {x | x ∉ deleted})
      (2*a + (b-1) + (c-1)) := by
  have hL : 3 ≤ Fintype.card (Fin a) := by simpa using ha
  have h := boxProd_delete_two_walk_bound hL (pathGraph_walk_bound a)
    (boxProd_walk_bound (pathGraph_walk_bound b) (pathGraph_walk_bound c))
    (boxProd_two_neighbors (pathGraph_neighbor (by omega)) (pathGraph_neighbor (by omega)))
    deleted hdeleted
  convert h using 1 <;> omega

/-- The tangential coordinates of an `n`-dimensional box of side `b`. -/
def GridCoordinates (b : ℕ) : ℕ → Type
  | 0 => Unit
  | n + 1 => Fin b × GridCoordinates b n

instance (b n : ℕ) : Fintype (GridCoordinates b n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (Fintype (Fin b × GridCoordinates b n))

instance (b n : ℕ) : DecidableEq (GridCoordinates b n) := by
  induction n with
  | zero => exact inferInstanceAs (DecidableEq Unit)
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (DecidableEq (Fin b × GridCoordinates b n))

def gridCoordinatesGraph (b : ℕ) : (n : ℕ) → SimpleGraph (GridCoordinates b n)
  | 0 => ⊥
  | n + 1 => pathGraph b □ gridCoordinatesGraph b n

theorem gridCoordinates_walk_bound (b n : ℕ) :
    HasWalkBound (gridCoordinatesGraph b n) (n * (b - 1)) := by
  induction n with
  | zero =>
    rintro ⟨⟩ ⟨⟩
    exact ⟨.nil, by change 0 ≤ _; omega⟩
  | succ n ih =>
    change HasWalkBound (pathGraph b □ gridCoordinatesGraph b n) ((n+1) * (b-1))
    simpa only [Nat.add_mul, one_mul, Nat.add_comm] using
      boxProd_walk_bound (pathGraph_walk_bound b) ih

private theorem gridCoordinates_neighbor {b : ℕ} (hb : 2 ≤ b) (n : ℕ)
    (a : GridCoordinates b (n + 1)) :
    ∃ v, (gridCoordinatesGraph b (n + 1)).Adj a v := by
  obtain ⟨x, hx⟩ := pathGraph_neighbor hb a.1
  exact ⟨(x,a.2), Or.inl ⟨hx,rfl⟩⟩

/-- Rectangular grids with one normal side of length `a` and `n+2`
tangential sides of length `b` admit short detours past two deleted children.
This includes dimension three, with no special condition at a corner. -/
theorem rectangularGrid_delete_two_walk_bound (a b n : ℕ) (ha : 3 ≤ a) (hb : 2 ≤ b)
    (deleted : Finset (Fin a × GridCoordinates b (n + 2))) (hd : deleted.card ≤ 2) :
    HasWalkBound ((pathGraph a □ gridCoordinatesGraph b (n+2)).induce {x | x ∉ deleted})
      (2*a + (n + 2) * (b-1)) := by
  have h := boxProd_delete_two_walk_bound (L := Fin a)
    (by simpa using ha) (pathGraph_walk_bound a) (gridCoordinates_walk_bound b (n+2))
    (boxProd_two_neighbors (pathGraph_neighbor hb) (gridCoordinates_neighbor hb n))
    deleted hd
  convert h using 1 <;> omega

end LorentzMirror.Retention
