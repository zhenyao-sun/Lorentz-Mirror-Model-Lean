import LorentzMirror.Escape.RootLate.GridBoundaryCharge
import LorentzMirror.Escape.Retention.PhysicalWitnessSupport
import LorentzMirror.Moments.ProjectionPhysicalGrid
import LorentzMirror.Moments.RetainedProjection

namespace LorentzMirror.Escape.RootLate

open LorentzMirror.Retention LorentzMirror.Moments CutVolume
open scoped Classical

variable {d : ℕ}

/-- The full finite lattice tile enumerates exactly the cells whose
physical ancestor lies in the chosen set of top indices. -/
theorem mem_fullTileSupport_iff {b : ℕ} (hb : 0 < b) (roots : Finset (Site d))
    (H : ℕ) (x : Site d) :
    x ∈ fullTileSupport b roots H ↔ (tileParent b)^[H] x ∈ roots := by
  induction H generalizing x with
  | zero => rfl
  | succ H ih =>
    rw [fullTileSupport_succ hb, mem_retainedTileChildren hb, Function.iterate_succ_apply]
    exact and_iff_left_of_imp (fun _ => trivial) |>.trans (ih _)

/-- The actual enclosing site set is the union of the elementary cells
in the full tile. It includes descendants of bad parents. -/
noncomputable def rootTileSites (b H width : ℕ) (origin root : Site d) : Finset (Site d) :=
  (fullTileSupport b {root} H).biUnion fun x => cellSites (scaledCellCorner origin width x) width

theorem mem_rootTileSites_iff {b : ℕ} (hb : 0 < b) (H width : ℕ) (origin root z : Site d) :
    z ∈ rootTileSites b H width origin root ↔
      ∃ x : Site d, (tileParent b)^[H] x ∈ ({root} : Finset _) ∧
        z ∈ cellSites (scaledCellCorner origin width x) width := by
  simp only [rootTileSites, Finset.mem_biUnion, mem_fullTileSupport_iff hb]

/-- The physical observation region has a cardinal bound depending
only on the observed level and the elementary width. -/
theorem rootTileSites_card_le {b : ℕ} (hb : 0 < b) (j width : ℕ) (origin root : Site d) :
    (rootTileSites b j width origin root).card ≤ (b^d)^j * width^d := by
  have hfull : (fullTileSupport b {root} j).card ≤ (b^d)^j := by
    induction j with
    | zero => simp [fullTileSupport_zero]
    | succ j ih =>
      rw [fullTileSupport_succ hb, retainedTileChildren]
      calc
        _ ≤ _ := Finset.card_le_card
          (@Finset.filter_subset _ (fun _ => True) (fun _ => Classical.propDecidable True) _)
        _ ≤ ∑ q ∈ fullTileSupport b {root} j, (physicalChildren b q).card := Finset.card_biUnion_le
        _ = (fullTileSupport b {root} j).card * b^d := by simp [physicalChildren_card]
        _ ≤ (b^d)^(j+1) := by rw [pow_succ]; exact Nat.mul_le_mul_right _ ih
  have hc (c : Site d) : (cellSites c width).card ≤ width^d := by
    unfold cellSites
    simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using
      (Finset.card_image_le (s := (Finset.univ : Finset (Fin d → Fin width))))
  calc
    _ ≤ ∑ x ∈ fullTileSupport b {root} j, (cellSites (scaledCellCorner origin width x) width).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ fullTileSupport b {root} j, width^d := Finset.sum_le_sum fun _ _ => hc _
    _ = (fullTileSupport b {root} j).card * width^d := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hfull

/-- Every physically retained elementary cell sits inside the original
full tile, with the same scaled lattice coordinates. -/
theorem retainedCell_subset_rootTileSites {b H : ℕ} (hb : 0 < b) (width : ℕ)
    (origin root : Site d) (base : Site d → Prop)
    {x : Site d} (hx : x ∈ physicalTileFrontier b H base {root} H) :
    cellSites (scaledCellCorner origin width x) width ⊆ rootTileSites b H width origin root :=
  fun _ hz => Finset.mem_biUnion.mpr
    ⟨x, physicalTileFrontier_subset_full hb base (fun _ => id) H hx, hz⟩

/-- A neighboring elementary index inside the same top tile provides
the exact kept side for the observed central cell. -/
theorem neighborCell_subset_rootTileSites {b H : ℕ} (hb : 0 < b) (width : ℕ)
    (origin root x : Site d) (axis : Fin d) (side : Bool)
    (hx : (tileParent b)^[H] (GridLink.head (x, (axis, side))) = root) :
    cellSites (scaledCellCorner origin width (GridLink.head (x,(axis,side)))) width ⊆
      rootTileSites b H width origin root :=
  fun z hz => (mem_rootTileSites_iff hb H width origin root z).2
    ⟨GridLink.head (x,(axis,side)), Finset.mem_singleton.mpr hx, hz⟩

/-- The chart used by the fixed-exterior estimate sees exactly the
same physical elementary cell as the retained mean. -/
theorem cellSites_eq_gridRegion (c : Site d) (sign : Fin d → Bool) (width : ℕ) :
    cellSites c width = gridRegion c sign width := by
  ext z
  rw [mem_gridRegion_iff]
  constructor
  · intro hz j
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hz
    have hq := (q j).isLt
    simp only
    omega
  · intro hz
    let q (j : Fin d) : Fin width := ⟨(z j-c j).toNat, by have := hz j; omega⟩
    refine Finset.mem_image.mpr ⟨q, Finset.mem_univ _, ?_⟩
    funext j
    dsimp [q]
    have hj := hz j
    omega

/-- The actual centre elementary index and its axial neighbors are
strictly inside the full tile of the zero root at any positive depth. -/
theorem centreTile_neighbor_ancestor {b H : ℕ} (hb : 3 ≤ b) (hH : 0 < H)
    (v : Port d) :
    let center : Site d := fun _ => (b : ℤ)^H/2
    (tileParent b)^[H] center = 0 ∧
      (tileParent b)^[H] (GridLink.head (center, v)) = 0 := by
  intro center
  have hsize : (3 : ℤ) ≤ (b : ℤ)^H := by
    have hb' : (3 : ℤ) ≤ b := by exact_mod_cast hb
    calc
      3 ≤ (b : ℤ) := hb'
      _ = (b : ℤ)^1 := (pow_one _).symm
      _ ≤ (b : ℤ)^H := pow_le_pow_right₀ (by omega) hH
  constructor
  · funext j
    rw [iterate_tileParent_apply]
    exact Int.ediv_eq_zero_of_lt (by dsimp [center]; omega) (by dsimp [center]; omega)
  · funext j
    rw [iterate_tileParent_apply]
    change ((b : ℤ)^H/2 + v.displacement j) / (b : ℤ)^H = 0
    have hd : -1 ≤ v.displacement j ∧ v.displacement j ≤ 1 := by
      rcases v with ⟨a, s⟩
      cases s <;> simp [Port.displacement] <;> split <;> omega
    exact Int.ediv_eq_zero_of_lt (by omega) (by omega)

/-- All elementary faces owned by the central level-j tile are kept
at every strictly larger enclosing height. The observation region
can be fixed by translating the physical origin of the tile. -/
theorem centralObservation_neighbor_ancestor {b j above : ℕ} (hb : 3 ≤ b) (ha : 0 < above)
    (x : Site d) (v : Port d)
    (hx : (tileParent b)^[j] x = (fun _ => (b : ℤ)^above/2)) :
    (tileParent b)^[above+j] (GridLink.head (x,v)) = 0 := by
  have hstep (y : Site d) (a : Fin d) : axisStep y (GridLink.head (y,(a,true))) a :=
    ⟨by simp [GridLink.head, Port.displacement], fun i hi => by simp [GridLink.head, Port.displacement, hi]⟩
  have hneg (y : Site d) (a : Fin d) : axisStep (GridLink.head (y,(a,false))) y a :=
    ⟨by simp [GridLink.head, Port.displacement], fun i hi => by simp [GridLink.head, Port.displacement, hi]⟩
  have hxy : (tileGrid d).Adj x (GridLink.head (x,v)) := by
    obtain ⟨a,s⟩ := v
    cases s
    · exact ⟨a, Or.inr (hneg x a)⟩
    · exact ⟨a, Or.inl (hstep x a)⟩
  rcases tileAncestor_eq_or_adj (by omega : 0 < b) hxy j with he | hadj
  · rw [Function.iterate_add_apply, ← he, hx]
    exact (centreTile_neighbor_ancestor hb ha v).1
  · rw [hx] at hadj
    obtain ⟨a, hf | hf⟩ := hadj
    · have he : (tileParent b)^[j] (GridLink.head (x,v)) =
          GridLink.head ((fun _ => (b : ℤ)^above/2), (a,true)) := by
        funext i
        by_cases hi : i = a
        · subst i
          simpa [GridLink.head, Port.displacement] using hf.1
        · simpa [GridLink.head, Port.displacement, hi] using hf.2 i hi
      rw [Function.iterate_add_apply, he]
      exact (centreTile_neighbor_ancestor hb ha (a,true)).2
    · have he : (tileParent b)^[j] (GridLink.head (x,v)) =
          GridLink.head ((fun _ => (b : ℤ)^above/2), (a,false)) := by
        funext i
        by_cases hi : i = a
        · subst i
          have h : (b : ℤ)^above/2 = ((tileParent b)^[j] (x + v.displacement)) a + 1 := hf.1
          change ((tileParent b)^[j] (x + v.displacement)) a =
            (b : ℤ)^above/2 + Port.displacement (a,false) a
          rw [show Port.displacement (a,false) a = -1 by simp [Port.displacement]]
          omega
        · simpa [GridLink.head, Port.displacement, hi] using (hf.2 i hi).symm
      rw [Function.iterate_add_apply, he]
      exact (centreTile_neighbor_ancestor hb ha (a,false)).2

/-- The original retained hierarchy contains an elementary index when
its actual chain of lower ancestors passes the physical goodness tests. -/
theorem mem_retained_root_frontier_of_ancestors {b H : ℕ} (hb : 0 < b)
    (base : Site d → Prop) (root x : Site d)
    (hroot : (tileParent b)^[H] x = root)
    (hgood : ∀ j < H, physicalTileGood b base j ((tileParent b)^[j] x)) :
    x ∈ physicalTileFrontier b H base {root} H := by
  have hmem : ∀ k ≤ H, (tileParent b)^[H-k] x ∈ physicalTileFrontier b H base {root} k := by
    intro k
    induction k with
    | zero => simpa [physicalTileFrontier] using hroot
    | succ k ih =>
      intro hk
      rw [physicalTileFrontier, mem_retainedTileChildren hb]
      have he : tileParent b ((tileParent b)^[H-(k+1)] x) = (tileParent b)^[H-k] x := by
        calc
          _ = (tileParent b)^[H-(k+1)+1] x := (Function.iterate_succ_apply' _ _ _).symm
          _ = _ := congrArg (fun j => (tileParent b)^[j] x) (by omega)
      exact ⟨he.symm ▸ ih (by omega), fun _ => hgood _ (by omega)⟩
  simpa using hmem H le_rfl

end LorentzMirror.Escape.RootLate
