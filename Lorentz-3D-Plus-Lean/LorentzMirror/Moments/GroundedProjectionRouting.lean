import LorentzMirror.Moments.ProjectedBoundaryRoute

namespace LorentzMirror.Moments

open LorentzMirror.Retention LorentzMirror.Retention.CurrentLevel SimpleGraph
open scoped Classical BigOperators

variable {d : ℕ}

/-- The finite grounded comparison graph has the real retained cells
and the exterior neighbors of those cells. It excludes nonretained
real cells, so zero extension never charges a hole. -/
noncomputable def projectionGroundSites (b top : ℕ) (roots real : Finset (Site d)) : Finset (Site d) :=
  real ∪ (((real ×ˢ (Finset.univ : Finset (Port d))).image GridLink.head).filter
    (fun x => (tileParent b)^[top] x ∉ roots))

theorem mem_projectionGroundSites_of_real (b top : ℕ) (roots real : Finset (Site d))
    {x : Site d} (hx : x ∈ real) : x ∈ projectionGroundSites b top roots real :=
  Finset.mem_union_left _ hx

theorem mem_projectionGroundSites_of_exterior (b top : ℕ) (roots real : Finset (Site d))
    {x y : Site d} (hx : x ∈ real) (hxy : (tileGrid d).Adj x y)
    (hy : (tileParent b)^[top] y ∉ roots) :
    y ∈ projectionGroundSites b top roots real := by
  obtain ⟨v, hv⟩ := (tileGrid_adj_iff_port x y).mp hxy
  exact Finset.mem_union_right _ (Finset.mem_filter.mpr
    ⟨Finset.mem_image.mpr ⟨(x, v), Finset.mem_product.mpr ⟨hx, Finset.mem_univ _⟩, hv.symm⟩, hy⟩)

/-- Relabel a path into the finite comparison graph using only its
physical support. This preserves endpoint divergence, simplicity,
length and the physical support of nonzero current coefficients. -/
theorem finiteTilePath_unit_on_support (s t : Finset (Site d))
    {x y : s} (p : (finiteTileGrid s).Walk x y) (hp : p.IsPath)
    (hs : ∀ z ∈ p.support, z.val ∈ t) :
    let M := tileCurrentLevel t
    let a : t := ⟨x.val, hs x p.start_mem_support⟩
    let c : t := ⟨y.val, hs y p.end_mem_support⟩
    ∃ J : M.Edge → ℝ,
      (∀ v, M.divergence J v = (if a = v then 1 else 0) - (if c = v then 1 else 0)) ∧
      M.energy J = p.length ∧
      ∀ f, J f ≠ 0 → (J f)^2 = 1 ∧ ∃ w ∈ p.support, w.val = (M.tail f).val := by
  classical
  intro M a c
  let K : Set s := {w | w.val ∈ t}
  let f : (finiteTileGrid s).induce K →g finiteTileGrid t :=
    { toFun := fun w => ⟨w.val.val, w.property⟩
      map_rel' := fun {_ _} h => h }
  have hf : Function.Injective f := by
    intro u v he
    exact Subtype.ext (Subtype.ext (congrArg (fun w : t => w.val) he))
  let p₀ := p.induce K hs
  let P : (finiteTileGrid t).Walk a c := p₀.map f
  have hp₀ : p₀.IsPath := by
    have he : (p₀.map (SimpleGraph.Embedding.induce _).toHom).IsPath := by simpa [p₀] using hp
    exact (Walk.isPath_map_iff_of_injective (f := (SimpleGraph.Embedding.induce (G := finiteTileGrid s) K).toHom)
      (SimpleGraph.Embedding.induce (G := finiteTileGrid s) K).injective).mp he
  have hP : P.IsPath := hp₀.map hf
  have hlen : P.length = p.length := by
    have he := Walk.length_map (p := p₀) (SimpleGraph.Embedding.induce _).toHom
    simpa [P, p₀] using he.symm
  let R := SimpleGraphCurrent.ofWalk (finiteTileGrid t) P
  have hnodup : R.edges.Nodup := List.Nodup.of_map Subtype.val (by
    rw [SimpleGraphCurrent.ofWalk_edges]; exact hP.isTrail.edges_nodup)
  let J : M.Edge → ℝ := R.unit
  refine ⟨J, fun v => R.divergence_unit v, ?_, ?_⟩
  · change (∑ e, (R.unit e)^2) = _
    rw [R.unit_energy hnodup, SimpleGraphCurrent.ofWalk_length, hlen]
  · intro e he
    have hmem : e ∈ R.edges := by
      by_contra! hn
      exact he (R.unit_eq_zero_of_notMem hn)
    have hedge : e.val ∈ P.edges := by
      rw [← SimpleGraphCurrent.ofWalk_edges]
      exact List.mem_map.mpr ⟨e, hmem, rfl⟩
    have he' : s(M.tail e, M.head e) ∈ P.edges := by
      rw [show s(M.tail e, M.head e) = e.val from
        SimpleGraphCurrent.edge_mk_tail_head (finiteTileGrid t) e]
      exact hedge
    have htail : M.tail e ∈ P.support := P.fst_mem_support_of_mem_edges he'
    change (show t from M.tail e) ∈ P.support at htail
    have hmap : (show t from M.tail e) ∈ p₀.support.map f := by
      simpa only [P, Walk.support_map] using htail
    obtain ⟨z, hz, hz'⟩ := List.mem_map.mp hmap
    have hz₀ : z.val ∈ p.support := by
      simpa only [p₀, Walk.support_induce, List.mem_attachWith] using hz
    exact ⟨simpleRoute_unit_sq R hnodup e he, z.val, hz₀, congrArg (fun w : t => w.val) hz'⟩

/-- An exterior projected link sends unit mass from the retained
projection to the first real exterior neighbor in the common graph. -/
theorem RetainedProjection.actual_exterior_link_unit (b n top : ℕ) (hb : 3 ≤ b)
    {base : Site (n+3) → Prop} {roots : Finset (Site (n+3))}
    (hgood : ∀ x ∈ roots, physicalTileGood b base top x)
    {x : FullBottom b top roots} (q : RetainedProjection b top base roots x)
    (y : Site (n+3)) (hxy : (tileGrid (n+3)).Adj x.val y)
    (hy : (tileParent b)^[top] y ∉ roots) :
    let j := q.level
    let real := physicalTileFrontier b top base roots top
    let t := projectionGroundSites b top roots real
    let M := tileCurrentLevel t
    let a : t := ⟨q.target.val, mem_projectionGroundSites_of_real b top roots real q.target.property⟩
    ∃ (z : t) (J : M.Edge → ℝ),
      (tileParent b)^[top] z.val ∉ roots ∧
      (∀ v, M.divergence J v = (if a = v then 1 else 0) - (if z = v then 1 else 0)) ∧
      M.energy J ≤ 2 * (b : ℝ)^((n+3)*j) ∧
      ∀ f, J f ≠ 0 → (J f)^2 = 1 ∧
        ((tileParent b)^[j] (M.tail f).val = (tileParent b)^[j] x.val ∨
          (tileParent b)^[j] (M.tail f).val = (tileParent b)^[j] y) := by
  classical
  intro j real t M a
  let root := (tileParent b)^[j] x.val
  let ghost := (tileParent b)^[j] y
  let area := physicalTileFrontier b j (groundAugmentedGood b j ghost base) {root,ghost} j
  obtain ⟨u, v, p, hu, hv, hp, hlen, hpre⟩ := q.actual_exterior_link_path b n top hb hgood y hxy hy
  have huv : u ≠ v := by
    intro he
    apply hv
    rw [← he, hu]
    have hb' : 0 < b := by omega
    exact frontier_ancestor hb' base roots 0 top (by simpa only [Nat.zero_add] using q.target.property)
  have hpos : 0 < p.length := (Walk.not_nil_iff_lt_length).mp (fun he => huv (Walk.Nil.eq he))
  have hprev : (p.getVert (p.length - 1)).val ∈ real := hpre _ (by omega)
  have hlast := p.adj_getVert_succ (show p.length - 1 < p.length by omega)
  rw [show p.length - 1 + 1 = p.length by omega, p.getVert_length] at hlast
  have hv' : v.val ∈ t := mem_projectionGroundSites_of_exterior b top roots real hprev hlast hv
  have hs (w : area) (hw : w ∈ p.support) : w.val ∈ t := by
    obtain ⟨i, he, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hw
    rcases lt_or_eq_of_le hi with hi | hi
    · rw [← he]
      exact mem_projectionGroundSites_of_real b top roots real (hpre i hi)
    · rw [hi, p.getVert_length] at he
      rwa [← he]
  obtain ⟨J, hJ, hE, hsupp⟩ := finiteTilePath_unit_on_support area t p hp hs
  refine ⟨⟨v.val, hv'⟩, J, hv, ?_, ?_, ?_⟩
  · have hau : (⟨u.val, hs u p.start_mem_support⟩ : t) = a := Subtype.ext hu
    intro v
    simpa only [hau] using hJ v
  · rw [hE, Nat.mul_comm (n+3) j, pow_mul]
    exact_mod_cast hlen.le
  · intro f hf
    obtain ⟨h₁, w, hw, he⟩ := hsupp f hf
    have hh := frontier_ancestor (by omega : 0 < b)
      (groundAugmentedGood b j ghost base) {root,ghost} 0 j
      (show w.val ∈ physicalTileFrontier b j (groundAugmentedGood b j ghost base)
        {root,ghost} (0+j) by simpa only [Nat.zero_add] using w.property)
    rw [he] at hh
    exact ⟨h₁, by simpa only [physicalTileFrontier, Finset.mem_insert, Finset.mem_singleton] using hh⟩

/-- An interior link uses the same comparison graph, with zero
current on the added exterior vertices and their incident edges. -/
theorem RetainedProjection.actual_interior_ground_unit (b n top : ℕ) (hb : 3 ≤ b)
    {base : Site (n+3) → Prop} {roots : Finset (Site (n+3))}
    (hgood : ∀ x ∈ roots, physicalTileGood b base top x)
    {x y : FullBottom b top roots} (q : RetainedProjection b top base roots x)
    (r : RetainedProjection b top base roots y) (hxy : (tileGrid (n+3)).Adj x.val y.val) :
    let j := max q.level r.level
    let real := physicalTileFrontier b top base roots top
    let t := projectionGroundSites b top roots real
    let M := tileCurrentLevel t
    let a : t := ⟨q.target.val, mem_projectionGroundSites_of_real b top roots real q.target.property⟩
    let c : t := ⟨r.target.val, mem_projectionGroundSites_of_real b top roots real r.target.property⟩
    ∃ J : M.Edge → ℝ,
      (∀ v, M.divergence J v = (if a = v then 1 else 0) - (if c = v then 1 else 0)) ∧
      M.energy J ≤ 2 * (b : ℝ)^((n+3)*j) ∧
      ∀ f, J f ≠ 0 → (J f)^2 = 1 ∧
        ((tileParent b)^[j] (M.tail f).val = (tileParent b)^[j] x.val ∨
          (tileParent b)^[j] (M.tail f).val = (tileParent b)^[j] y.val) := by
  classical
  intro j real t M a c
  let area := physicalTileFrontier b j base {(tileParent b)^[j] x.val, (tileParent b)^[j] y.val} j
  obtain ⟨u, v, p, hu, hv, hp, hlen, hregion⟩ := q.actual_link_path b n top hb hgood r hxy
  have hs (w : area) (_ : w ∈ p.support) : w.val ∈ t :=
    mem_projectionGroundSites_of_real b top roots real (hregion w.val w.property).1
  obtain ⟨J, hJ, hE, hsupp⟩ := finiteTilePath_unit_on_support area t p hp hs
  have hau : (⟨u.val, hs u p.start_mem_support⟩ : t) = a := Subtype.ext hu
  have hcv : (⟨v.val, hs v p.end_mem_support⟩ : t) = c := Subtype.ext hv
  refine ⟨J, fun w => by simpa only [hau, hcv] using hJ w, ?_, ?_⟩
  · rw [hE, Nat.mul_comm (n+3) j, pow_mul]
    exact_mod_cast hlen.le
  · intro f hf
    obtain ⟨h₁, w, hw, he⟩ := hsupp f hf
    exact ⟨h₁, he ▸ (hregion w.val w.property).2⟩


/-- Extend a cell potential by zero at the actual exterior comparison
vertices. -/
noncomputable def projectionZeroExtend {real : Finset (Site d)} (U : real → ℝ) (x : Site d) : ℝ :=
  if h : x ∈ real then U ⟨x, h⟩ else 0

private theorem unitCurrent_test (M : CurrentLevel) (a c : M.Vertex)
    (J : M.Edge → ℝ) (U : M.Vertex → ℝ)
    (hJ : ∀ v, M.divergence J v = (if a = v then 1 else 0) - (if c = v then 1 else 0)) :
    U c - U a = ∑ e, (-J e) * (U (M.tail e) - U (M.head e)) := by
  have h := sum_currentDivergence_mul M.tail M.head J U
  change (∑ v, M.divergence J v * U v) = _ at h
  simp only [hJ, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul] at h
  have hs (v : M.Vertex) : (∑ x, if v = x then U x else 0) = U v := by
    rw [Finset.sum_eq_single v]
    · exact if_pos rfl
    · intro x _ hx
      exact if_neg (Ne.symm hx)
    · intro hx
      exact (hx (Finset.mem_univ v)).elim
  rw [hs, hs] at h
  calc
    _ = -(U a - U c) := (neg_sub _ _).symm
    _ = -(∑ e, J e * (U (M.tail e) - U (M.head e))) := congrArg Neg.neg h
    _ = _ := by rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl (fun _ _ => by ring)

/-- Weighted projection energy on one finite physical graph, with
both interior and exterior links and with zero exterior potentials.
This is the routed comparison in (9) before replacing the comparison
graph's energy by the cut-network shared-face energy. -/
theorem retainedProjection_grounded_dual (b n top : ℕ) (hb : 3 ≤ b)
    (base : Site (n+3) → Prop) (roots : Finset (Site (n+3)))
    (hgood : ∀ x ∈ roots, physicalTileGood b base top x)
    (links : Finset (GridLink (n+3)))
    (hl : ∀ f ∈ links, (tileParent b)^[top] f.1 ∈ roots)
    (U : ↥(physicalTileFrontier b top base roots top) → ℝ) (flow : links → ℝ) :
    let q := retainedProjection (show 0 < b by omega)
      (show 3 ≤ b^(n+3) from hb.trans (by
        simpa using Nat.pow_le_pow_right (show 0 < b by omega) (show 1 ≤ n+3 by omega)))
      base roots hgood
    let level := fun f : links =>
      let left := (q ⟨f.val.1, hl _ f.property⟩).level
      if hy : (tileParent b)^[top] f.val.head ∈ roots then
        max left (q ⟨f.val.head, hy⟩).level
      else left
    let D := fun x : Site (n+3) =>
      if hx : (tileParent b)^[top] x ∈ roots then U (q ⟨x, hx⟩).target else 0
    let M := tileCurrentLevel (projectionGroundSites b top roots (physicalTileFrontier b top base roots top))
    (∑ f : links, flow f * (D f.val.head - D f.val.1))^2 ≤
      (16 * (n+3 : ℝ) * ∑ e : M.Edge,
        (projectionZeroExtend U (M.tail e).val - projectionZeroExtend U (M.head e).val)^2) *
        ∑ f : links, (b : ℝ)^((2 * (n+3) + 1) * level f) * (flow f)^2 := by
  classical
  intro q level D M
  let real := physicalTileFrontier b top base roots top
  let l (f : links) := q ⟨f.val.1, hl _ f.property⟩
  let U₀ (v : M.Vertex) := projectionZeroExtend U v.val
  let drop (e : M.Edge) := U₀ (M.tail e) - U₀ (M.head e)
  have hAdj (f : links) : (tileGrid (n+3)).Adj f.val.1 f.val.head :=
    (tileGrid_adj_iff_port _ _).mpr ⟨f.val.2, rfl⟩
  have hlevel (f : links) : level f ≤ top := by
    dsimp [level]
    split
    · exact max_le (l f).bounded (q ⟨f.val.head, ‹_›⟩).bounded
    · exact (l f).bounded
  have hunit (f : links) : ∃ J : M.Edge → ℝ,
      (D f.val.head - D f.val.1 = ∑ e, J e * drop e) ∧
      (∑ e, (J e)^2) ≤ 2 * (b : ℝ)^((n+3)*level f) ∧
      ∀ e, J e ≠ 0 → (J e)^2 = 1 ∧
        ((tileParent b)^[level f] f.val.1 = (tileParent b)^[level f] (M.tail e).val ∨
          (tileParent b)^[level f] f.val.head = (tileParent b)^[level f] (M.tail e).val) := by
    let a : M.Vertex := ⟨(l f).target.val,
      mem_projectionGroundSites_of_real b top roots real (l f).target.property⟩
    have hleft : U₀ a = D f.val.1 := by
      simp only [U₀, a, projectionZeroExtend, dite_eq_left (l f).target.property, D, dite_eq_left (hl _ f.property)]
      rfl
    by_cases hy : (tileParent b)^[top] f.val.head ∈ roots
    · let r := q ⟨f.val.head, hy⟩
      let c : M.Vertex := ⟨r.target.val, mem_projectionGroundSites_of_real b top roots real r.target.property⟩
      have hright : U₀ c = D f.val.head := by
        simp only [U₀, c, projectionZeroExtend, dite_eq_left r.target.property, D, dite_eq_left hy]
        rfl
      obtain ⟨J, hJ, hE, hs⟩ := (l f).actual_interior_ground_unit b n top hb hgood r (hAdj f)
      have he : level f = max (l f).level r.level := by simp only [level, dif_pos hy, l, r]
      refine ⟨fun e => -J e, ?_, ?_, ?_⟩
      · rw [← hright, ← hleft]
        exact unitCurrent_test M a c J U₀ hJ
      · simpa only [neg_sq, he, CurrentLevel.energy] using hE
      · intro e hz
        obtain ⟨h₁, h₂⟩ := hs e (neg_ne_zero.mp hz)
        exact ⟨by simpa only [neg_sq] using h₁, by simpa only [he] using h₂.imp Eq.symm Eq.symm⟩
    · obtain ⟨c, J, hc, hJ, hE, hs⟩ := (l f).actual_exterior_link_unit b n top hb hgood
        f.val.head (hAdj f) hy
      have hn : c.val ∉ real := by
        intro hm
        exact hc (frontier_ancestor (by omega : 0 < b) base roots 0 top
          (show c.val ∈ physicalTileFrontier b top base roots (0+top) by simpa only [Nat.zero_add] using hm))
      have hright : U₀ c = D f.val.head := by
        have hn' : c.val ∉ physicalTileFrontier b top base roots top := hn
        simp only [U₀, projectionZeroExtend, dite_eq_right hn', D, dite_eq_right hy]
      have he : level f = (l f).level := by simp only [level, dif_neg hy, l]
      refine ⟨fun e => -J e, ?_, ?_, ?_⟩
      · rw [← hright, ← hleft]
        exact unitCurrent_test M a c J U₀ hJ
      · simpa only [neg_sq, he, CurrentLevel.energy] using hE
      · intro e hz
        obtain ⟨h₁, h₂⟩ := hs e (neg_ne_zero.mp hz)
        exact ⟨by simpa only [neg_sq] using h₁, by simpa only [he] using h₂.imp Eq.symm Eq.symm⟩
  let a (e : M.Edge) (f : links) := (hunit f).choose e
  have h := projectedRouting_dual b top (by omega) links level hlevel (fun e => (M.tail e).val) a
    (fun e f he => ((hunit f).choose_spec.2.2 e he).1)
    (fun e f he => ((hunit f).choose_spec.2.2 e he).2)
    (fun f => (hunit f).choose_spec.2.1) D drop (fun f => (hunit f).choose_spec.1) flow
  simpa only [Nat.cast_add, Nat.cast_ofNat, drop, U₀] using h


end LorentzMirror.Moments
