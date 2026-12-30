import LorentzMirror.Escape.Retention.PhysicalTileHierarchy

namespace LorentzMirror.Retention

open SimpleGraph CurrentLevel
open scoped Classical BigOperators

/-- Adjoin an all-good copy of the top tile across a selected face.
Its elementary descendants are marked good by their actual ancestor
under successive physical parent maps. -/
def groundAugmentedGood {d : ℕ} (b h : ℕ) (ghost : Site d) (base : Site d → Prop)
    (x : Site d) : Prop := base x ∨ (tileParent b)^[h] x = ghost

theorem groundAugmentedGood_at_ancestor {d b H : ℕ} (hb : 0 < b)
    (ghost : Site d) (base : Site d → Prop) (h : ℕ) (hh : h ≤ H) (x : Site d)
    (hx : (tileParent b)^[H-h] x = ghost) :
    physicalTileGood b (groundAugmentedGood b H ghost base) h x := by
  induction h generalizing x with
  | zero =>
    exact Or.inr (by simpa using hx)
  | succ h ih =>
    change ((physicalChildren b x).filter fun y =>
      ¬physicalTileGood b (groundAugmentedGood b H ghost base) h y).card ≤ 1
    have he : (physicalChildren b x).filter (fun y =>
        ¬physicalTileGood b (groundAugmentedGood b H ghost base) h y) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro y hy
      obtain ⟨hyx,hn⟩ := Finset.mem_filter.mp hy
      have hp := (mem_physicalChildren hb x y).mp hyx
      apply hn (ih (by omega) y ?_)
      rw [show H-h = (H-(h+1))+1 by omega,Function.iterate_succ_apply,hp]
      exact hx
    rw [he]
    simp

theorem groundAugmentedGood_roots {d b h : ℕ} (hb : 0 < b) (base : Site d → Prop)
    (root ghost : Site d) (hroot : physicalTileGood b base h root) :
    ∀ x ∈ ({root,ghost} : Finset (Site d)),
      physicalTileGood b (groundAugmentedGood b h ghost base) h x := by
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact goodAt_mono (L := fun _ => Site d) (fun _ => physicalChildren b)
      (old := base) (new := groundAugmentedGood b h ghost base)
      (fun _ hx => Or.inl hx) h x hroot
  · have hghost : x = ghost := Finset.mem_singleton.mp hx
    subst x
    exact groundAugmentedGood_at_ancestor hb ghost base h le_rfl ghost (by simp)

private theorem positiveTileLevel_edge_of_step {d : ℕ} {s : Finset (Site d)}
    (a b : ↥s) (i : Fin d) (hab : axisStep a.val b.val i) :
    ∃ e : (positiveTileLevel s).Edge, (positiveTileLevel s).tail e = a ∧
      (positiveTileLevel s).head e = b := by
  let E : (finiteTileGrid s).edgeSet := ⟨s(a,b),⟨i,Or.inl hab⟩⟩
  let e : (positiveTileLevel s).Edge := E
  have he : s((positiveTileLevel s).tail e,(positiveTileLevel s).head e) = s(a,b) := by
    let L := tileCurrentLevel s
    change s((if physicalTileFlip s e then L.head e else L.tail e),
      (if physicalTileFlip s e then L.tail e else L.head e)) = s(a,b)
    have he' : s(L.tail e,L.head e) = s(a,b) := SimpleGraphCurrent.edge_mk_tail_head (finiteTileGrid s) E
    cases h : physicalTileFlip s e
    · simpa only [h,Bool.false_eq_true,ite_false] using he'
    · have hz : s(L.head e,L.tail e) = s(a,b) := Sym2.eq_swap.trans he'
      simpa only [h,ite_true] using hz
  have hp := (Sym2.mk_eq_mk_iff
    (p := ((positiveTileLevel s).tail e,(positiveTileLevel s).head e)) (q := (a,b))).mp he
  refine ⟨e,?_⟩
  rcases hp with hp | hp
  · exact ⟨congrArg Prod.fst hp,congrArg Prod.snd hp⟩
  · have htail : (positiveTileLevel s).tail e = b := congrArg Prod.fst hp
    have hhead : (positiveTileLevel s).head e = a := congrArg Prod.snd hp
    obtain ⟨j,hj⟩ := positiveTileLevel_axis s e
    rw [htail,hhead] at hj
    have hji : j = i := by
      by_contra h
      have h1 := hj.2 i (Ne.symm h)
      have h2 := hab.1
      omega
    subst j
    have h1 := hj.1
    have h2 := hab.1
    omega

/-- The physical unit top current to an adjacent all-good ground tile,
refined to the chosen elementary scale. Its norm is bounded by
the physical hierarchy's contraction factor to the depth. -/
theorem physicalGroundTile_current (b n h : ℕ) (hb : 3 ≤ b)
    (base : Site (n+3) → Prop) (root ghost : Site (n+3)) (axis : Fin (n+3))
    (hroot : physicalTileGood b base h root) (hface : axisStep root ghost axis) :
    let roots : Finset (Site (n+3)) := {root,ghost}
    let good := groundAugmentedGood b h ghost base
    let levels (j : ℕ) := positiveTileLevel (physicalTileFrontier b h good roots j)
    let p (j : ℕ) : (levels (j+1)).Vertex → (levels j).Vertex :=
      retainedTileParent (by omega) (physicalTileFrontier b h good roots j) (physicalChildTest b h good j)
    let η := ((2*(n+3) : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1))
    ∃ J : (levels h).Edge → ℝ,
      (levels h).divergence J = descendantWeights (L := fun j => (levels j).Vertex) p
        (fun x : ↥roots => (if root = x.val then 1 else 0) - (if ghost = x.val then 1 else 0)) h ∧
      (levels h).energy J ≤ η^h := by
  classical
  intro roots good levels p η
  let a : ↥roots := ⟨root,by simp [roots]⟩
  let b' : ↥roots := ⟨ghost,by simp [roots]⟩
  obtain ⟨e,he₁,he₂⟩ := positiveTileLevel_edge_of_step a b' axis hface
  obtain ⟨J,hJ,hE⟩ := physicalTileHierarchy_unitEdge b n h hb good roots
    (groundAugmentedGood_roots (by omega) base root ghost hroot) e h
  refine ⟨J,?_,hE⟩
  change (levels h).divergence J = descendantWeights (L := fun j => (levels j).Vertex) p
    (fun x : ↥roots => (if root = x.val then 1 else 0) - (if ghost = x.val then 1 else 0)) h
  rw [hJ,he₁,he₂]
  congr 1
  funext (x : ↥roots)
  have ea : a = x ↔ root = x.val := ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
  have eb : b' = x ↔ ghost = x.val := ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
  change (@ite ℝ (a = x) (Classical.propDecidable _) 1 0 -
      @ite ℝ (b' = x) (Classical.propDecidable _) 1 0) =
    (if root = x.val then 1 else 0) - (if ghost = x.val then 1 else 0)
  congr 1
  · exact ite_congr (propext ea) (fun _ => rfl) (fun _ => rfl)
  · exact ite_congr (propext eb) (fun _ => rfl) (fun _ => rfl)

end LorentzMirror.Retention
