import LorentzMirror.Escape.Retention.HighestBadTileWitness
import LorentzMirror.Escape.RootLate.WitnessGoodCurrent
import LorentzMirror.Escape.RootLate.WitnessRootGeometry

namespace LorentzMirror.Retention

open CurrentLevel LorentzMirror.Escape.RootLate
open scoped Classical BigOperators

noncomputable def groundedWitnessEnergyConstant (b n : ℕ) : ℝ :=
  let η := ((2*(n+3) : ℕ) : ℝ)*((12+30*((n:ℝ)+6))/(b:ℝ)^(n+1))
  (Real.sqrt (4*(b:ℝ)^(n+3))/(1-Real.sqrt (2*η)) +
    Real.sqrt ((b^(n+3) : ℕ) : ℝ)/(1-Real.sqrt η)+1)^2

private theorem topWitness_energy_le (b n h : ℕ)
    (hgap : 2*(((2*(n+3) : ℕ) : ℝ)*((12+30*((n:ℝ)+6))/(b:ℝ)^(n+1))) < 1) :
    let η := ((2*(n+3) : ℕ) : ℝ)*((12+30*((n:ℝ)+6))/(b:ℝ)^(n+1))
    (witnessTreeNorm b (n+3) h η)^2 ≤
      (2:ℝ)^h * groundedWitnessEnergyConstant b n := by
  intro η
  have hη : 0 ≤ η := by dsimp [η]; positivity
  have hη' : η < 1 := by change 2*η < 1 at hgap; linarith
  have hpos : 0 < 1-Real.sqrt η :=
    sub_pos.mpr ((Real.sqrt_lt' (by norm_num : (0:ℝ) < 1)).mpr (by simpa using hη'))
  have hn : 0 ≤ witnessTreeNorm b (n+3) h η := by unfold witnessTreeNorm; positivity
  have hg : 2*η < 1 := hgap
  have hupper := witnessTree_ground_budget_le b (n+3) h hη hg
  refine (pow_le_pow_left₀ hn (le_add_of_nonneg_right (Real.sqrt_nonneg _)) 2).trans (hupper.trans ?_)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_left₀ (by
    have ht : Real.sqrt (2*η) < 1 := (Real.sqrt_lt' (by norm_num : (0:ℝ) < 1)).mpr (by simpa using hg)
    exact add_nonneg (div_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr ht.le)) zero_le_one)
  have hb := div_nonneg (Real.sqrt_nonneg ((b^(n+3) : ℕ) : ℝ)) hpos.le
  dsimp [groundedWitnessEnergyConstant,η] at hb ⊢
  linarith only [hb]


/-- The highest bad physical tile inside a prescribed root yields one
coded witness and an actual current on good edges that drains to an
adjacent artificial copy. The leaf count and energy are uniform in
both tile levels. -/
theorem exists_highestBad_groundedCurrent (b n h m : ℕ) (hb : 3 ≤ b)
    (base : Site (n+3) → Prop) (x root : Site (n+3))
    (hroot : (tileParent b)^[m] x = root)
    (hbad : ¬physicalTileGood b base h x)
    (hgood : ∀ r, 0 < r → r ≤ m → physicalTileGood b base (h+r) ((tileParent b)^[r] x))
    (hgap : 2*(((2*(n+3) : ℕ) : ℝ)*((12+30*((n:ℝ)+6))/(b:ℝ)^(n+1))) < 1) :
    ∃ ghost : Site (n+3), root ≠ ghost ∧
    ∃ points leafs : Finset (Site (n+3)), points ⊆ fullTileSupport b {root,ghost} (h+m) ∧
      leafs ⊆ points ∧ leafs.card = 2^h ∧
    ∃ bad : Site (n+3) → Site (n+3), Set.InjOn bad leafs ∧
      (∀ y ∈ leafs,
        groundAugmentedGood b (h+m) ghost base y ∧ ¬groundAugmentedGood b (h+m) ghost base (bad y) ∧
        (tileGrid (n+3)).Adj y (bad y) ∧ bad y ∈ fullTileSupport b {root,ghost} (h+m)) ∧
    ∃ code : BadWitnessCode b (n+3) h, leafs.image bad = code.leaves h x ∧
    ∃ flow : (positiveTileLevel points).Edge → ℝ,
      GoodEdgeSupport points (groundAugmentedGood b (h+m) ghost base) flow ∧
      (∀ y : (positiveTileLevel points).Vertex, y.val ∈ (fullTileSupport b {root} (h+m)).filter base →
        (positiveTileLevel points).divergence flow y = (if y.val ∈ leafs then 1 else 0)) ∧
      (positiveTileLevel points).energy flow ≤ (2:ℝ)^h*groundedWitnessEnergyConstant b n := by
  classical
  have hb₀ : 0 < b := by omega
  cases m with
  | zero =>
    simp only [Function.iterate_zero, id_eq] at hroot
    subst root
    simp only [Nat.add_zero]
    obtain ⟨ghost,a,ha,w,hwb,hwg⟩ := exists_topBadTile_groundWitness (by omega) hb₀ base x hbad
    have hne : x ≠ ghost := by
      intro he
      have e := congrFun he a
      linarith only [ha.1,e]
    obtain ⟨wb,wg,we,wbt,wgt⟩ := w
    change wb = x at hwb
    change wg = ghost at hwg
    subst wb
    subst wg
    let w : TileWitness b (groundAugmentedGood b h ghost base) h := ⟨x,ghost,we,wbt,wgt⟩
    obtain ⟨leafs,hleafs,hcard,bad,hinj,hpair,code,hcode,flow,hdiv,henergy,hflow⟩ :=
      w.treeFlow_goodEdges hb (groundAugmentedGood b h ghost base) h
    refine ⟨ghost,hne,fullTileSupport b {x,ghost} h,leafs,Finset.Subset.refl _,hleafs,hcard,
      bad,hinj,hpair,code,hcode,flow,hflow,?_,henergy.trans (topWitness_energy_le b n h hgap)⟩
    intro y hy
    rw [hdiv,witnessGhostMass_zero_on_real hb₀ base x ghost hne hy,mul_zero,sub_zero]
  | succ m =>
    let M := m+1
    let H := h+M
    let a : Fin (n+3) := ⟨0,by omega⟩
    let ghost : Site (n+3) := fun i => if i = a then root i+1 else root i
    have hface : axisStep root ghost a := ⟨by simp [ghost],fun _ hi => by simp [ghost,hi]⟩
    have hne : root ≠ ghost := by
      intro he
      have e := congrFun he a
      linarith only [hface.1,e]
    have hone : physicalTileGood b base (h+1) (tileParent b x) := hgood 1 (by omega) (by omega)
    obtain ⟨w₀,hwb,hws⟩ := exists_highestBadTile_sibling_witness (by omega) hb base x hbad hone
    let parent := tileParent (d := n+3) b
    let z (r : ℕ) := if r = 0 then w₀.good else parent^[r] x
    have hsucc (r : ℕ) : parent (z r) = z (r+1) := by
      by_cases hr : r = 0
      · subst r
        simpa [z,parent,hwb] using hws
      · simp [z,hr,Function.iterate_succ_apply',parent]
    have hzM : z M = root := by simpa [z,M,parent] using hroot
    have hiter (r k : ℕ) : parent^[k] (z r) = z (r+k) := by
      induction k with
      | zero => simp
      | succ k ih => rw [Function.iterate_succ_apply',ih,hsucc,Nat.add_assoc]
    have hzroot (r : ℕ) (hr : r ≤ M) : parent^[M-r] (z r) = root := by
      rw [hiter,Nat.add_sub_of_le hr,hzM]
    let augmented := groundAugmentedGood b H ghost base
    have hbad' : ¬physicalTileGood b augmented h x := by
      apply (not_congr (groundAugmentedGood_iff_of_separate_ancestor hb₀ ghost base x
        (by dsimp [H]; omega) ?_)).mpr hbad
      change parent^[H-h] x ≠ ghost
      rw [show H-h = M by dsimp [H]; omega,hroot]
      exact hne
    have hzGood (r : ℕ) (hr : r ≤ M) : physicalTileGood b augmented (h+r) (z r) := by
      have hreal : physicalTileGood b base (h+r) (z r) := by
        by_cases hr₀ : r = 0
        · subst r
          simpa [z] using w₀.good_test
        · simpa [z,hr₀,parent] using hgood r (by omega) hr
      apply (groundAugmentedGood_iff_of_separate_ancestor hb₀ ghost base (z r) (by dsimp [H]; omega) ?_).mpr hreal
      change parent^[H-(h+r)] (z r) ≠ ghost
      rw [show H-(h+r) = M-r by dsimp [H]; omega,hzroot r hr]
      exact hne
    let w : TileWitness b augmented h :=
      ⟨x,z 0,by simpa [z,← hwb] using w₀.edge,hbad',by simpa using hzGood 0 (by omega)⟩
    have htop : physicalTileGood b base (h+M) (z M) := by
      rw [hzM,← hroot]
      exact hgood M (by dsimp [M]; omega) le_rfl
    have hface' : axisStep (z M) ghost a := hzM.symm ▸ hface
    have hc (r : ℕ) (hr : r < M) :
        z r ∈ goodChildren b (z (r+1)) (physicalTileGood b augmented (h+r)) := by
      exact Finset.mem_filter.mpr ⟨(mem_physicalChildren hb₀ _ _).mpr (hsucc r),hzGood r hr.le⟩
    have hh (r : ℕ) (hr : r < M) :
        ((physicalChildren b (z (r+1))).filter
          (fun y => ¬physicalTileGood b augmented (h+r) y)).card ≤ 1 :=
      hzGood (r+1) (by omega)
    obtain ⟨leafs,hleafs,hcard,bad,hinj,hpair,code,hcode,flow,hdiv,henergy,hflow⟩ :=
      w.treeFlow_through_retainedAncestors_goodEdges b n h M hb base z ghost a htop hface' rfl hc hh hgap
    let tree := fullTileSupport b {x,z 0} h
    let ancestors := ((Finset.range M).biUnion fun r =>
      physicalTileFrontier b (h+r) augmented
        (goodChildren b (z (r+1)) (physicalTileGood b augmented (h+r))) (h+r)) ∪
      physicalTileFrontier b (h+M) augmented {z M,ghost} (h+M)
    have htree : tree ⊆ fullTileSupport b {root,ghost} H := by
      intro y hy
      have he := (mem_fullTileSupport_iff hb₀ {x,z 0} h y).mp hy
      have hp : parent^[H] y = parent^[M] (parent^[h] y) := by
        change parent^[h+M] y = _
        calc
          parent^[h+M] y = parent^[M+h] y := congrArg (fun t => parent^[t] y) (Nat.add_comm _ _)
          _ = _ := Function.iterate_add_apply _ _ _ _
      apply (mem_fullTileSupport_iff hb₀ _ _ _).mpr
      rw [hp]
      rcases Finset.mem_insert.mp he with he | he
      · rw [he,hroot]
        simp
      · rw [Finset.mem_singleton.mp he, hiter, Nat.zero_add,hzM]
        simp
    have hanc : ancestors ⊆ fullTileSupport b {root,ghost} H := by
      intro y hy
      rcases Finset.mem_union.mp hy with hl | hr
      · obtain ⟨r,hr,hy⟩ := Finset.mem_biUnion.mp hl
        have hr' := Finset.mem_range.mp hr
        have hmem := physicalTileFrontier_subset_full hb₀ augmented (Finset.Subset.refl _) (h+r) hy
        have hp := (mem_fullTileSupport_iff hb₀ _ _ _).mp hmem
        have hchild := (mem_physicalChildren hb₀ _ _).mp (Finset.mem_filter.mp hp).1
        change parent (parent^[h+r] y) = z (r+1) at hchild
        apply (mem_fullTileSupport_iff hb₀ _ _ _).mpr
        change parent^[H] y ∈ ({root,ghost} : Finset _)
        rw [show H = (M-(r+1))+(1+(h+r)) by dsimp [H]; omega,Function.iterate_add_apply,
          Function.iterate_add_apply,Function.iterate_one,hchild,hzroot (r+1) (by omega)]
        simp
      · have hh := physicalTileFrontier_subset_full hb₀ augmented (Finset.Subset.refl _) (h+M) hr
        simpa only [hzM] using hh
    have hpoints : tree ∪ ancestors ⊆ fullTileSupport b {root,ghost} H := Finset.union_subset htree hanc
    refine ⟨ghost,hne,tree ∪ ancestors,leafs,hpoints,hleafs.trans Finset.subset_union_left,hcard,
      bad,hinj,?_,code,hcode,flow,hflow,?_,henergy⟩
    · intro y hy
      obtain ⟨hgy,hby,hay,hy'⟩ := hpair y hy
      exact ⟨hgy,hby,hay,htree hy'⟩
    · intro y hy
      rw [hdiv,witnessGhostMass_zero_on_real hb₀ base root ghost hne hy,mul_zero,sub_zero]

end LorentzMirror.Retention
