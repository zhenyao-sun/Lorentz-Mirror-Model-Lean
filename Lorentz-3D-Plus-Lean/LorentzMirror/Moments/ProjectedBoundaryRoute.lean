import LorentzMirror.Moments.ProjectedRoutes
import LorentzMirror.Escape.Retention.PhysicalGroundTile

namespace LorentzMirror.Moments

open LorentzMirror.Retention SimpleGraph
open scoped Classical

variable {d : ℕ}

private theorem frontier_mono_regions {b h : ℕ} (hb : 0 < b)
    {source target : Site d → Prop} (hbase : ∀ x, source x → target x)
    {roots roots' : Finset (Site d)} (hroots : roots ⊆ roots') (k : ℕ) :
    physicalTileFrontier b h source roots k ⊆ physicalTileFrontier b h target roots' k := by
  induction k with
  | zero => exact hroots
  | succ k ih =>
    intro x hx
    have hm := (mem_retainedTileChildren hb _ _ _).mp hx
    apply (mem_retainedTileChildren hb _ _ _).mpr
    refine ⟨ih hm.1, fun hk => ?_⟩
    exact goodAt_mono (L := fun _ => Site d) (fun _ => physicalChildren b)
      (old := source) (new := target) hbase _ _ (hm.2 hk)

/-- A projected real cell next to the exterior at level (j) has
a simple route into the artificial neighboring ground tile. The
route stays inside this two-ancestor patch and has length bounded
by its physical volume. -/
theorem RetainedProjection.actual_boundary_path (b n top : ℕ) (hb : 3 ≤ b)
    {base : Site (n+3) → Prop} {roots : Finset (Site (n+3))}
    (hgood : ∀ x ∈ roots, physicalTileGood b base top x)
    {x : FullBottom b top roots} (q : RetainedProjection b top base roots x)
    (ghost : Site (n+3))
    (hface : (tileGrid (n+3)).Adj ((tileParent b)^[q.level] x.val) ghost) :
    let j := q.level
    let root := (tileParent b)^[j] x.val
    let area := physicalTileFrontier b j (groundAugmentedGood b j ghost base) {root,ghost} j
    ∃ (u v : area) (p : (finiteTileGrid area).Walk u v),
      u.val = q.target.val ∧ (tileParent b)^[j] v.val = ghost ∧
      p.IsPath ∧ p.length < 2 * (b^j)^(n+3) := by
  classical
  intro j root area
  have hb' : 0 < b := by omega
  have hroot : physicalTileGood b base j root := by
    have hh := physicalTileFrontier_good hb' base roots hgood (top-j) (Nat.sub_le _ _) root
      q.retainedAncestor
    have he : top - (top - j) = j := by have := q.bounded; omega
    rw [he] at hh
    exact hh
  have hroot' : ∀ p ∈ ({root,ghost} : Finset (Site (n+3))),
      physicalTileGood b (groundAugmentedGood b j ghost base) j p :=
    groundAugmentedGood_roots hb' base root ghost hroot
  have hq₀ : q.target.val ∈ physicalTileFrontier b j base {root} j := by
    have he := physicalTileFrontier_shift_mem hb' base roots {root} (top-j) (Nat.sub_le _ _)
      (Finset.singleton_subset_iff.mpr q.retainedAncestor) j q.target.val
    rw [Nat.sub_sub_self q.bounded, Nat.sub_add_cancel q.bounded] at he
    exact he.mpr ⟨q.target.property, Finset.mem_singleton.mpr q.targetAncestor⟩
  have hq : q.target.val ∈ area := frontier_mono_regions hb' (fun _ he => Or.inl he)
    (by simp) j hq₀
  have hsize : 3 ≤ b^(n+3) := by
    calc
      _ ≤ b := hb
      _ = b^1 := by simp
      _ ≤ _ := Nat.pow_le_pow_right hb' (by omega)
  obtain ⟨w, hw, hghost⟩ := frontier_has_bottom_descendant hb' hsize
    (groundAugmentedGood b j ghost base) {root,ghost} hroot' (k := 0)
    (Nat.zero_le j) (show ghost ∈ ({root,ghost} : Finset (Site (n+3))) by simp)
  have hconn : ∀ a ∈ ({root,ghost} : Finset (Site (n+3))), ∀ c ∈ ({root,ghost} : Finset _),
      Relation.ReflTransGen (fun u v => (tileGrid (n+3)).Adj u v ∧ v ∈ ({root,ghost} : Finset _)) a c := by
    have hadj : (tileGrid (n+3)).Adj root ghost := hface
    intro a ha c hc
    have ha' : a = root ∨ a = ghost := by simpa using ha
    have hc' : c = root ∨ c = ghost := by simpa using hc
    rcases ha' with rfl | rfl <;> rcases hc' with rfl | rfl
    · exact .refl
    · exact Relation.ReflTransGen.single ⟨hadj, hc⟩
    · exact Relation.ReflTransGen.single ⟨hadj.symm, hc⟩
    · exact .refl
  let u : area := ⟨q.target.val, hq⟩
  let v : area := ⟨w, hw⟩
  obtain ⟨p, hp, hlen⟩ := retainedFrontier_simplePath (x := u) (y := v)
    (physicalTileFrontier_reachable b n j hb _ {root,ghost} hroot' hconn j _ u.property _ v.property)
  let A := area.filter fun z => (tileParent b)^[j] z = root
  let C := area.filter fun z => (tileParent b)^[j] z = ghost
  have hA := physicalAncestorBlock_card b j hb' A x.val (fun z hz => (Finset.mem_filter.mp hz).2)
  have hC := physicalAncestorBlock_card b j hb' C w (fun z hz => by
    have he := (Finset.mem_filter.mp hz).2
    exact he.trans (by simpa only [Nat.sub_zero] using hghost.symm))
  have hcover : area ⊆ A ∪ C := by
    intro z hz
    have hp := frontier_ancestor hb' (groundAugmentedGood b j ghost base) {root,ghost} 0 j
      (show z ∈ physicalTileFrontier b j (groundAugmentedGood b j ghost base) {root,ghost} (0+j) by
        simpa using hz)
    have he : (tileParent b)^[j] z = root ∨ (tileParent b)^[j] z = ghost := by
      simpa [physicalTileFrontier] using hp
    exact Finset.mem_union.mpr (he.imp (fun he => Finset.mem_filter.mpr ⟨hz, he⟩)
      (fun he => Finset.mem_filter.mpr ⟨hz, he⟩))
  have hcard := (Finset.card_le_card hcover).trans (Finset.card_union_le A C)
  exact ⟨u, v, p, rfl, by simpa [v] using hghost, hp, by omega⟩

/-- The artificial good test leaves every subtree outside the ghost
ancestor unchanged, at its actual physical scale. -/
theorem groundGood_agree_outside_ghost {b H : ℕ} (hb : 0 < b)
    (base : Site d → Prop) (ghost : Site d) (h : ℕ) (hh : h ≤ H)
    (x : Site d) (hx : (tileParent b)^[H-h] x ≠ ghost) :
    physicalTileGood b (groundAugmentedGood b H ghost base) h x ↔
      physicalTileGood b base h x := by
  induction h generalizing x with
  | zero =>
    change (base x ∨ (tileParent b)^[H] x = ghost) ↔ base x
    exact or_iff_left (by simpa using hx)
  | succ h ih =>
    change ((physicalChildren b x).filter (fun y =>
      ¬physicalTileGood b (groundAugmentedGood b H ghost base) h y)).card ≤ 1 ↔
      ((physicalChildren b x).filter (fun y => ¬physicalTileGood b base h y)).card ≤ 1
    have he : (physicalChildren b x).filter (fun y =>
        ¬physicalTileGood b (groundAugmentedGood b H ghost base) h y) =
        (physicalChildren b x).filter (fun y => ¬physicalTileGood b base h y) := by
      apply Finset.filter_congr
      intro y hy
      apply not_congr
      apply ih (by omega)
      have hp := (mem_physicalChildren hb x y).mp hy
      rw [show H - h = (H - (h+1)) + 1 by omega, Function.iterate_succ_apply, hp]
      exact hx
    rw [he]

/-- Before entering the ghost subtree, the augmented frontier agrees
with the original frontier restricted to the real ancestor. -/
theorem groundAugmentedFrontier_real {b H : ℕ} (hb : 0 < b) (base : Site d → Prop)
    (root ghost : Site d) (hne : root ≠ ghost) (k : ℕ) (hk : k ≤ H)
    (x : Site d) (hx : (tileParent b)^[k] x = root)
    (hm : x ∈ physicalTileFrontier b H (groundAugmentedGood b H ghost base) {root,ghost} k) :
    x ∈ physicalTileFrontier b H base {root} k := by
  induction k generalizing x with
  | zero =>
    simpa only [Function.iterate_zero, id_eq, physicalTileFrontier, Finset.mem_singleton] using hx
  | succ k ih =>
    have hg := (mem_retainedTileChildren hb _ _ _).mp hm
    have hp : (tileParent b)^[k] (tileParent b x) = root := by
      rw [← Function.iterate_succ_apply]
      exact hx
    apply (mem_retainedTileChildren hb _ _ _).mpr
    refine ⟨ih (by omega) _ hp hg.1, fun hkt => ?_⟩
    apply (groundGood_agree_outside_ghost hb base ghost (H-(k+1)) (Nat.sub_le _ _) x ?_).mp
      (hg.2 hkt)
    rw [Nat.sub_sub_self (by omega : k+1 ≤ H), hx]
    exact hne

/-- Stop the route to the artificial ground tile at its first ghost
vertex. All strictly earlier vertices are in the actual real
retained frontier. -/
theorem RetainedProjection.actual_boundary_first_exit (b n top : ℕ) (hb : 3 ≤ b)
    {base : Site (n+3) → Prop} {roots : Finset (Site (n+3))}
    (hgood : ∀ x ∈ roots, physicalTileGood b base top x)
    {x : FullBottom b top roots} (q : RetainedProjection b top base roots x)
    (ghost : Site (n+3))
    (hface : (tileGrid (n+3)).Adj ((tileParent b)^[q.level] x.val) ghost) :
    let j := q.level
    let root := (tileParent b)^[j] x.val
    let area := physicalTileFrontier b j (groundAugmentedGood b j ghost base) {root,ghost} j
    ∃ (u v : area) (p : (finiteTileGrid area).Walk u v),
      u.val = q.target.val ∧ (tileParent b)^[j] v.val = ghost ∧
      p.IsPath ∧ p.length < 2 * (b^j)^(n+3) ∧
      ∀ i < p.length, (p.getVert i).val ∈ physicalTileFrontier b top base roots top := by
  classical
  intro j root area
  have hb' : 0 < b := by omega
  have hne : root ≠ ghost := hface.ne
  have hreal (a : area) (ha : (tileParent b)^[j] a.val ≠ ghost) :
      a.val ∈ physicalTileFrontier b top base roots top := by
    have hh := frontier_ancestor hb' (groundAugmentedGood b j ghost base) {root,ghost} 0 j
      (show a.val ∈ physicalTileFrontier b j (groundAugmentedGood b j ghost base) {root,ghost} (0+j) by
        simpa using a.property)
    have hs : (tileParent b)^[j] a.val = root ∨ (tileParent b)^[j] a.val = ghost := by
      simpa [physicalTileFrontier] using hh
    have hroot := hs.resolve_right ha
    have hm := groundAugmentedFrontier_real hb' base root ghost hne j le_rfl a.val hroot a.property
    have hsingleton : ({root} : Finset (Site (n+3))) ⊆ physicalTileFrontier b top base roots (top-j) :=
      Finset.singleton_subset_iff.mpr q.retainedAncestor
    have he := physicalTileFrontier_shift_mem hb' base roots {root} (top-j) (Nat.sub_le _ _)
      hsingleton j a.val
    rw [Nat.sub_sub_self q.bounded, Nat.sub_add_cancel q.bounded] at he
    exact (he.mp hm).1
  obtain ⟨u, v, p, hu, hv, hp, hlen⟩ := q.actual_boundary_path b n top hb hgood ghost hface
  have hex : ∃ k ≤ p.length, (tileParent b)^[j] (p.getVert k).val = ghost :=
    ⟨p.length, le_rfl, by rw [p.getVert_length]; exact hv⟩
  let k := Nat.find hex
  have hk := Nat.find_spec hex
  refine ⟨u, p.getVert k, p.take k, hu, hk.2, hp.take k, ?_, ?_⟩
  · rw [Walk.take_length, min_eq_left hk.1]
    exact hk.1.trans_lt hlen
  · intro i hi
    rw [Walk.take_length, min_eq_left hk.1] at hi
    rw [Walk.take_getVert, min_eq_right hi.le]
    exact hreal _ (fun he => Nat.find_min hex hi ⟨hi.le.trans hk.1, he⟩)

/-- For an actual exterior elementary link, its coarse exterior
neighbor is distinct and its entire ghost tile is outside the
physical top region. The first-exit path therefore terminates at
an exterior lattice site after visiting only real retained sites. -/
theorem RetainedProjection.actual_exterior_link_path (b n top : ℕ) (hb : 3 ≤ b)
    {base : Site (n+3) → Prop} {roots : Finset (Site (n+3))}
    (hgood : ∀ x ∈ roots, physicalTileGood b base top x)
    {x : FullBottom b top roots} (q : RetainedProjection b top base roots x)
    (y : Site (n+3)) (hxy : (tileGrid (n+3)).Adj x.val y)
    (hy : (tileParent b)^[top] y ∉ roots) :
    let j := q.level
    let ghost := (tileParent b)^[j] y
    let area := physicalTileFrontier b j (groundAugmentedGood b j ghost base)
      {(tileParent b)^[j] x.val, ghost} j
    ∃ (u v : area) (p : (finiteTileGrid area).Walk u v),
      u.val = q.target.val ∧ (tileParent b)^[top] v.val ∉ roots ∧
      p.IsPath ∧ p.length < 2 * (b^j)^(n+3) ∧
      ∀ i < p.length, (p.getVert i).val ∈ physicalTileFrontier b top base roots top := by
  intro j ghost area
  have hj : j ≤ top := q.bounded
  have hlift {s t : Site (n+3)} (he : (tileParent b)^[j] s = (tileParent b)^[j] t) :
      (tileParent b)^[top] s = (tileParent b)^[top] t := by
    have h := congrArg ((tileParent b)^[top-j]) he
    rwa [← Function.iterate_add_apply, ← Function.iterate_add_apply, Nat.sub_add_cancel hj] at h
  have hne : (tileParent b)^[j] x.val ≠ ghost := fun he => hy (hlift he ▸ x.property)
  have hface := (tileAncestor_eq_or_adj (by omega : 0 < b) hxy j).resolve_left hne
  obtain ⟨u, v, p, hu, hv, hp, hn, hpre⟩ := q.actual_boundary_first_exit b n top hb hgood ghost hface
  exact ⟨u, v, p, hu, fun he => hy (hlift hv ▸ he), hp, hn, hpre⟩


end LorentzMirror.Moments
