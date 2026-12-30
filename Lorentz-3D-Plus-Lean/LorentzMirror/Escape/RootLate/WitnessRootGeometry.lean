import LorentzMirror.Escape.RootLate.WitnessMixedLoads
import LorentzMirror.Escape.RootLate.ActualRootTile

namespace LorentzMirror.Escape.RootLate

open LorentzMirror.Retention LorentzMirror.Moments LorentzMirror.Moments.CutVolume
open scoped Classical BigOperators

variable {d width : ℕ} [NeZero width]

theorem tileGrid_exists_port {x y : Site d} (h : (tileGrid d).Adj x y) :
    ∃ v : Port d, GridLink.head (x,v) = y := by
  rcases h with ⟨a,h | h⟩
  · refine ⟨(a,true),?_⟩
    funext j
    by_cases hj : j = a
    · subst j
      simp [GridLink.head, Port.displacement, h.1]
    · simp [GridLink.head, Port.displacement,hj,h.2 j hj]
  · refine ⟨(a,false),?_⟩
    funext j
    by_cases hj : j = a
    · subst j
      have hh := h.1
      simp [GridLink.head,Port.displacement]
      omega
    · simp [GridLink.head,Port.displacement,hj,h.2 j hj]

/-- Real and artificial cells have disjoint physical site sets when
their top ancestors differ. -/
theorem cellSites_disjoint_rootTile_of_ancestor_ne {b H : ℕ} (hb : 0 < b)
    (origin root x : Site d) (hx : (tileParent b)^[H] x ≠ root) :
    Disjoint (cellSites (scaledCellCorner origin width x) width)
      (rootTileSites b H width origin root) := by
  apply Finset.disjoint_left.mpr
  intro z hz hr
  obtain ⟨y,hy,hz'⟩ := (mem_rootTileSites_iff hb H width origin root z).mp hr
  have hxy : x ≠ y := fun he => hx (he.symm ▸ Finset.mem_singleton.mp hy)
  exact Finset.disjoint_left.mp (scaledCellCorner_disjoint origin (NeZero.pos width) hxy) hz hz'

/-- The artificial-copy sink mass vanishes on all good real cells. -/
theorem witnessGhostMass_zero_on_real {b H : ℕ} (hb : 0 < b)
    (base : Site d → Prop) (root ghost : Site d) (hne : root ≠ ghost)
    {x : Site d} (hx : x ∈ (fullTileSupport b {root} H).filter base) :
    physicalTileMass b H (groundAugmentedGood b H ghost base) ghost H x = 0 := by
  have hr := (mem_fullTileSupport_iff hb {root} H x).mp (Finset.mem_filter.mp hx).1
  apply physicalTileMass_zero_off_full hb _ (Finset.mem_singleton_self ghost) H x
  intro hg
  exact hne ((Finset.mem_singleton.mp hr).symm.trans
    (Finset.mem_singleton.mp ((mem_fullTileSupport_iff hb {ghost} H x).mp hg)))

/-- Every bad witness leaf is inside the real top tile. Its distinct
good partner is either a good real cell or a cell of the artificial
copy. The latter case uses the real bad cell's outward face. -/
theorem witness_leaf_classification {b H : ℕ} (hb : 0 < b)
    (root ghost : Site d) (hne : root ≠ ghost) (base : Site d → Prop)
    {x y : Site d} (hx : x ∈ fullTileSupport b {root,ghost} H)
    (hy : y ∈ fullTileSupport b {root,ghost} H)
    (hg : groundAugmentedGood b H ghost base x)
    (hbad : ¬ groundAugmentedGood b H ghost base y)
    (hadj : (tileGrid d).Adj x y) :
    let real := (fullTileSupport b {root} H).filter base
    (tileParent b)^[H] y = root ∧ y ∉ real ∧
      ((x ∈ real ∧ ∃ v : Port d, GridLink.head (x,v) = y) ∨
      ((tileParent b)^[H] x = ghost ∧ ∃ v : Port d, GridLink.head (y,v) = x)) := by
  intro real
  have hy' := (mem_fullTileSupport_iff hb {root,ghost} H y).mp hy
  have hyn : (tileParent b)^[H] y = root := by
    rcases Finset.mem_insert.mp hy' with he | he
    · exact he
    · exact False.elim (hbad (Or.inr (Finset.mem_singleton.mp he)))
  refine ⟨hyn,fun h => hbad (Or.inl (Finset.mem_filter.mp h).2),?_⟩
  have hx' := (mem_fullTileSupport_iff hb {root,ghost} H x).mp hx
  rcases Finset.mem_insert.mp hx' with he | he
  · have hxGood : base x := hg.resolve_right (fun hh => hne (he.symm.trans hh))
    exact Or.inl ⟨Finset.mem_filter.mpr
      ⟨(mem_fullTileSupport_iff hb {root} H x).mpr (Finset.mem_singleton.mpr he),hxGood⟩,
      tileGrid_exists_port hadj⟩
  · exact Or.inr ⟨Finset.mem_singleton.mp he,tileGrid_exists_port hadj.symm⟩

/-- If a bad elementary leaf faces its partner in the artificial copy,
every port of the real face is an outer terminal of the actual box. -/
theorem artificialWitness_outerFace_geometry {b H : ℕ} (hb : 0 < b)
    (origin root ghost y x : Site d) (hne : root ≠ ghost)
    (hy : (tileParent b)^[H] y = root) (hx : (tileParent b)^[H] x = ghost)
    (v : Port d) (hxy : GridLink.head (y,v) = x) (a : OuterFacePort width v.1) :
    let corner := scaledCellCorner origin width y
    let z := outerFaceDart corner v.2 a
    z.1 ∈ rootTileSites b H width origin root ∧
      (reverseState z).1 ∉ rootTileSites b H width origin root := by
  intro corner z
  let k : Fin width := if v.2 then ⟨width-1,by have := NeZero.pos width; omega⟩ else 0
  have hz : z.1 ∈ cellSites corner width := a.val.site_mem_cell _ k
  refine ⟨(mem_rootTileSites_iff hb H width origin root z.1).mpr
    ⟨y,Finset.mem_singleton.mpr hy,hz⟩,?_⟩
  have hk : if v.2 then k.val+1 = width else k.val = 0 := by
    obtain ⟨axis,side⟩ := v
    cases side <;> simp [k,Nat.sub_add_cancel (NeZero.pos width)]
  have hs := scaledFace_step_in_neighbor origin y a.val k v.2 hk
  rw [a.property] at hs
  have hz' : (reverseState z).1 ∈ cellSites (scaledCellCorner origin width x) width := by
    rw [← hxy]
    exact hs
  exact fun hn => Finset.disjoint_left.mp (cellSites_disjoint_rootTile_of_ancestor_ne hb
    origin root x (fun he => hne (he.symm.trans hx))) hz' hn

end LorentzMirror.Escape.RootLate
