import LorentzMirror.Escape.Retention.PhysicalWitnessTree
import LorentzMirror.Escape.Retention.PhysicalGroundTile

namespace LorentzMirror.Retention

open scoped Classical

private theorem child_has_adjacent_sibling {d b : ℕ} (hd : 0 < d) (hb : 2 ≤ b)
    (x : Site d) :
    ∃ y ∈ physicalChildren b (tileParent b x), (tileGrid d).Adj x y := by
  let q := tileParent b x
  have hx : x ∈ physicalChildren b q := (mem_physicalChildren (by omega) q x).mpr rfl
  obtain ⟨v,_,hv⟩ := Finset.mem_image.mp hx
  let a : Fin d := ⟨0,hd⟩
  let w := fun k : Fin b => Function.update v a k
  let y (k : Fin b) : Site d := fun j => q j*b+(w k j).val
  have hy (k : Fin b) : y k ∈ physicalChildren b q :=
    Finset.mem_image.mpr ⟨w k,Finset.mem_univ _,rfl⟩
  have hcoord (k : Fin b) (j : Fin d) (hj : j ≠ a) : y k j = x j := by
    rw [← hv]
    simp [y,w,Function.update_of_ne hj]
  have hcoordA (k : Fin b) : y k a-x a = (k.val:ℤ)-(v a).val := by
    have he := congrFun hv a
    simp [y,w,← he]
  by_cases hh : (v a).val+1 < b
  · let k : Fin b := ⟨(v a).val+1,hh⟩
    refine ⟨y k,hy k,a,Or.inl ⟨?_,hcoord k⟩⟩
    have he := hcoordA k
    change y k a-x a = (((v a).val+1:ℕ):ℤ)-(v a).val at he
    omega
  · have hpos : 0 < (v a).val := by have := (v a).isLt; omega
    let k : Fin b := ⟨(v a).val-1,by have := (v a).isLt; omega⟩
    refine ⟨y k,hy k,a,Or.inr ⟨?_,fun i hi => (hcoord k i hi).symm⟩⟩
    have he := hcoordA k
    change y k a-x a = (((v a).val-1:ℕ):ℤ)-(v a).val at he
    omega

/-- Below a good parent the sole bad child has an adjacent good
sibling. This is the physical starting pair of the binary witness
algorithm for a highest bad ancestor strictly below the top. -/
theorem exists_highestBadTile_sibling_witness {d b h : ℕ} (hd : 0 < d) (hb : 3 ≤ b)
    (base : Site d → Prop) (x : Site d)
    (hbad : ¬physicalTileGood b base h x)
    (hgood : physicalTileGood b base (h+1) (tileParent b x)) :
    ∃ w : TileWitness b base h, w.bad = x ∧ tileParent b w.good = tileParent b x := by
  obtain ⟨y,hy,hxy⟩ := child_has_adjacent_sibling (b := b) hd (by omega) x
  have hyGood : physicalTileGood b base h y := by
    by_contra hn
    have hx : x ∈ physicalChildren b (tileParent b x) :=
      (mem_physicalChildren (by omega) _ _).mpr rfl
    have hneq : x ≠ y := by
      intro he
      subst y
      rcases hxy with ⟨i,hi | hi⟩ <;> have hh := hi.1 <;> omega
    have hsub : ({x,y} : Finset (Site d)) ⊆
        ((physicalChildren b (tileParent b x)).filter fun z => ¬physicalTileGood b base h z) := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact Finset.mem_filter.mpr ⟨hx,hbad⟩
      · obtain rfl := Finset.mem_singleton.mp hz
        exact Finset.mem_filter.mpr ⟨hy,hn⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_pair hneq] at hc
    exact (by decide : ¬ (2:ℕ) ≤ 1) (hc.trans hgood)
  exact ⟨⟨x,y,hxy,hbad,hyGood⟩,rfl,(mem_physicalChildren (by omega) _ _).mp hy⟩


/-- Adding an artificial copy changes no goodness tests in a
separate real top tile or in any of that tile's descendants. -/
theorem groundAugmentedGood_iff_of_separate_ancestor {d b H h : ℕ} (hb : 0 < b)
    (ghost : Site d) (base : Site d → Prop) (x : Site d) (hh : h ≤ H)
    (hx : (tileParent b)^[H-h] x ≠ ghost) :
    physicalTileGood b (groundAugmentedGood b H ghost base) h x ↔ physicalTileGood b base h x := by
  induction h generalizing x with
  | zero =>
    change base x ∨ (tileParent b)^[H] x = ghost ↔ base x
    have he : (tileParent b)^[H] x ≠ ghost := by simpa using hx
    simp [he]
  | succ h ih =>
    change ((physicalChildren b x).filter (fun y =>
      ¬physicalTileGood b (groundAugmentedGood b H ghost base) h y)).card ≤ 1 ↔
      ((physicalChildren b x).filter (fun y => ¬physicalTileGood b base h y)).card ≤ 1
    have he : (physicalChildren b x).filter (fun y =>
        ¬physicalTileGood b (groundAugmentedGood b H ghost base) h y) =
        (physicalChildren b x).filter (fun y => ¬physicalTileGood b base h y) := by
      apply Finset.filter_congr
      intro y hy
      have hp := (mem_physicalChildren hb x y).mp hy
      have hn : (tileParent b)^[H-h] y ≠ ghost := by
        rw [show H-h = (H-(h+1))+1 by omega,Function.iterate_succ_apply,hp]
        exact hx
      exact not_congr (ih y (by omega) hn)
    rw [he]

/-- If the real top tile fails, its witness pair starts with an
actual adjacent artificial all-good tile. Their distinct top
indices keep all real-cell tests unchanged. -/
theorem exists_topBadTile_groundWitness {d b h : ℕ} (hd : 0 < d) (hb : 0 < b)
    (base : Site d → Prop) (x : Site d) (hbad : ¬physicalTileGood b base h x) :
    ∃ ghost : Site d, ∃ a : Fin d, axisStep x ghost a ∧
      ∃ w : TileWitness b (groundAugmentedGood b h ghost base) h,
        w.bad = x ∧ w.good = ghost := by
  let a : Fin d := ⟨0,hd⟩
  let ghost : Site d := fun i => if i = a then x i+1 else x i
  have hstep : axisStep x ghost a := ⟨by simp [ghost],fun i hi => by simp [ghost,hi]⟩
  have hne : x ≠ ghost := by
    intro he
    have hev := congrFun he a
    linarith only [hev,hstep.1]
  have hx : (tileParent b)^[h-h] x ≠ ghost := by simpa using hne
  let w : TileWitness b (groundAugmentedGood b h ghost base) h :=
    ⟨x,ghost,⟨a,Or.inl hstep⟩,
      fun h => hbad ((groundAugmentedGood_iff_of_separate_ancestor hb ghost base x le_rfl hx).mp h),
      groundAugmentedGood_at_ancestor hb ghost base h le_rfl ghost (by simp)⟩
  exact ⟨ghost,a,hstep,w,rfl,rfl⟩

end LorentzMirror.Retention
