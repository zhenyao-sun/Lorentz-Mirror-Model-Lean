import LorentzMirror.Moments.PhysicalSingleCellGround

namespace LorentzMirror.Moments

open LorentzMirror.Retention LorentzMirror.Retention.CurrentLevel
open scoped Classical BigOperators

/-- The descendant-weighted mean of a retained level-h ancestor has
grounded dual norm squared proportional to (eta^h), uniformly in the
top-box height. The weight is the actual equal-child split on retained
descendants. -/
theorem physicalAncestorMeanGround_test (b n H h : ℕ) (hb : 3 ≤ b) (hh : h ≤ H)
    (base : Site (n+3) → Prop) (a ghost : Site (n+3)) (axis : Fin (n+3))
    (hroot : physicalTileGood b base H a) (hface : axisStep a ghost axis)
    (x : ↥(physicalTileFrontier b H base {a} H))
    (U : ↥(physicalTileFrontier b H base {a} H) → ℝ) :
    let real := physicalTileFrontier b H base {a} H
    let η := ((2*(n+3) : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1))
    let M := tileCurrentLevel (projectionGroundSites b H {a} real)
    let v := projectionZeroExtend U
    let mass := physicalTileMass b h (groundAugmentedGood b H ghost base) ((tileParent b)^[h] x.val) h
    η < 1 → (∑ z : real, mass z.val * U z)^2 ≤
      (η^h*(Real.sqrt ((b^(n+3) : ℕ) : ℝ)/(1-Real.sqrt η)+1)^2) *
        ∑ e : M.Edge, (v (M.tail e).val - v (M.head e).val)^2 := by
  classical
  intro real η M v mass₀ hη
  have hb₀ : 0 < b := by omega
  let m := H-h
  have hhH : h+m = H := Nat.add_sub_of_le hh
  let root (r : ℕ) := (tileParent b)^[h+r] x.val
  have ha : root m = a := by
    have he : h+m = H := hhH
    dsimp only [root]
    rw [he]
    have hp := frontier_ancestor hb₀ base {a} 0 H (by simpa only [Nat.zero_add] using x.property)
    exact Finset.mem_singleton.mp hp
  have hne : a ≠ ghost := by
    intro he
    have hh := hface.1
    rw [← he] at hh
    omega
  let good := groundAugmentedGood b H ghost base
  let roots : Finset (Site (n+3)) := {a,ghost}
  let top := physicalTileFrontier b H good roots H
  have hg (z : Site (n+3)) (hz : z ∈ roots) := groundAugmentedGood_roots hb₀ base a ghost hroot z hz
  have hroot_mono (k : ℕ) : physicalTileFrontier b H good {a} k ⊆ physicalTileFrontier b H good roots k := by
    induction k with
    | zero =>
      intro z hz
      change z ∈ {a} at hz
      change z ∈ roots
      simp [Finset.mem_singleton.mp hz, roots]
    | succ k ih =>
      intro z hz
      change z ∈ retainedTileChildren b (physicalTileFrontier b H good {a} k) _ at hz
      change z ∈ retainedTileChildren b (physicalTileFrontier b H good roots k) _
      obtain ⟨hp, ht⟩ := (mem_retainedTileChildren hb₀ _ _ _).mp hz
      exact (mem_retainedTileChildren hb₀ _ _ _).mpr ⟨ih hp,ht⟩
  have hreal (k : ℕ) : physicalTileFrontier b H base {a} k ⊆ physicalTileFrontier b H good roots k :=
    (physicalTileFrontier_mono_base hb₀ (fun _ hx => Or.inl hx) {a} k).trans (hroot_mono k)
  have hanc (r : ℕ) (hr : r ≤ m) : root r ∈ physicalTileFrontier b H good roots (H-(h+r)) := by
    apply hreal
    apply frontier_ancestor hb₀ base {a} (H-(h+r)) (h+r)
    rw [Nat.sub_add_cancel (by omega)]
    exact x.property
  have hpar (r : ℕ) : tileParent b (root r) = root (r+1) := by
    simp only [root,← Nat.add_assoc, Function.iterate_succ_apply']
  have hchild (r : ℕ) (hr : r < m) :
      root r ∈ goodChildren b (root (r+1)) (physicalTileGood b good (h+r)) := by
    apply Finset.mem_filter.mpr
    refine ⟨(mem_physicalChildren hb₀ _ _).mpr (hpar r),?_⟩
    have he : H-(H-(h+r)) = h+r := by omega
    have hz := physicalTileFrontier_good hb₀ good roots hg (H-(h+r)) (Nat.sub_le _ _) (root r)
      (hanc r hr.le)
    rwa [he] at hz
  have hhole (r : ℕ) (hr : r < m) :
      ((physicalChildren b (root (r+1))).filter fun y => ¬physicalTileGood b good (h+r) y).card ≤ 1 := by
    let k := H-(h+(r+1))
    have hk : k < H := by dsimp [k]; omega
    have ht : H-(k+1) = h+r := by dsimp [k]; omega
    have hs := physicalTileFrontier_oneBad hb₀ good roots hg k (root (r+1)) (hanc (r+1) (by omega))
    simpa only [physicalChildTest, hk, ht, true_implies] using hs
  let loc (r : ℕ) := physicalTileFrontier b (h+r) good
    (goodChildren b (root (r+1)) (physicalTileGood b good (h+r))) (h+r)
  let points := ((Finset.range m).biUnion loc) ∪ top
  have hpoints : points ⊆ top := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · obtain ⟨r,hr,hrz⟩ := Finset.mem_biUnion.mp hz
      have hr' := Finset.mem_range.mp hr
      have hp : goodChildren b (root (r+1)) (physicalTileGood b good (h+r)) ⊆
          physicalTileFrontier b H good roots (H-(h+r)) := by
        intro y hy
        obtain ⟨hy₁,hy₂⟩ := Finset.mem_filter.mp hy
        have he : H-(h+r) = H-(h+(r+1))+1 := by omega
        rw [he]
        change y ∈ retainedTileChildren b (physicalTileFrontier b H good roots (H-(h+(r+1)))) _
        refine (mem_retainedTileChildren hb₀ _ _ _).mpr ⟨?_, ?_⟩
        · rw [(mem_physicalChildren hb₀ _ _).mp hy₁]
          exact hanc _ (by omega)
        · intro _
          have he : H-(H-(h+(r+1))+1) = h+r := by omega
          rw [he]
          exact hy₂
      have hs := physicalTileFrontier_shift_mem hb₀ good roots _ (H-(h+r)) (Nat.sub_le _ _) hp (h+r) z
      rw [Nat.sub_sub_self (by omega : h+r ≤ H), Nat.sub_add_cancel (by omega : h+r ≤ H)] at hs
      exact (hs.mp hrz).1
    · exact hz
  have hpout : ∀ z ∈ points, z ∉ real → (tileParent b)^[H] z ∉ ({a} : Finset _) := by
    intro z hz hn hp
    apply hn
    have ht := hpoints hz
    have hs : ({a,ghost} : Finset (Site (n+3))) = {ghost,a} := Finset.pair_comm _ _
    change z ∈ physicalTileFrontier b H good {a,ghost} H at ht
    rw [hs] at ht
    exact groundAugmentedFrontier_mem_real hb₀ base {a} ghost H le_rfl z ht
      (by rw [Finset.mem_singleton.mp hp]; exact hne)
  have hghost (z) (hz : z ∈ real) : physicalTileMass b H good ghost H z = 0 := by
    unfold physicalTileMass
    apply physicalDescendantWeight_eq_zero_outside hb₀ good {ghost}
    · intro y hy
      exact ite_eq_right (by simpa only [Finset.mem_singleton] using hy)
    · intro he
      have hp := frontier_ancestor hb₀ base {a} 0 H (by simpa only [Nat.zero_add] using hz)
      have hg := frontier_ancestor hb₀ good {ghost} 0 H (by simpa only [Nat.zero_add] using he)
      exact hne ((Finset.mem_singleton.mp hp).symm.trans (Finset.mem_singleton.mp hg))
  let G := positiveTileLevel points
  let mass (z : Site (n+3)) := physicalTileMass b h good (root 0) h z
  let sink (z : Site (n+3)) := physicalTileMass b H good ghost H z
  have hj := physicalRetainedCurrent_to_artificial b n h m hb base root ghost axis
      (by simpa only [hhH,ha] using hroot) (by simpa only [ha] using hface)
  have hsupp : (((Finset.range m).biUnion fun r =>
        physicalTileFrontier b (h+r) (groundAugmentedGood b (h+m) ghost base)
          (goodChildren b (root (r+1)) (physicalTileGood b (groundAugmentedGood b (h+m) ghost base) (h+r)))
          (h+r)) ∪ physicalTileFrontier b (h+m) (groundAugmentedGood b (h+m) ghost base)
            {root m,ghost} (h+m)) = points := by
    simp only [points,loc,top,good,roots,hhH,ha]
  dsimp only at hj
  rw [hsupp] at hj
  obtain ⟨J,hJ,hE⟩ := hj (by simpa only [hhH] using hchild) (by simpa only [hhH] using hhole) hη
  have hJ' (z : G.Vertex) : G.divergence J z = mass z.val - sink z.val := by
    simpa only [hhH] using hJ z
  change G.energy J ≤ _ at hE
  have hterms (z : G.Vertex) : G.divergence J z * v z.val = mass z.val * v z.val := by
    rw [hJ']
    by_cases hz : z.val ∈ real
    · rw [show sink z.val = 0 from hghost _ hz,sub_zero]
    · rw [show v z.val = 0 from dite_eq_right hz,mul_zero,mul_zero]
  have hrs : real ⊆ points := fun _ hz => Finset.mem_union_right _ (hreal H hz)
  have hs : (∑ z : G.Vertex, mass z.val * v z.val) = ∑ z : real, mass z.val * U z := by
    have hh' : (∑ z ∈ real, mass z * v z) = ∑ z ∈ points, mass z * v z :=
      Finset.sum_subset hrs (fun z _ hz => by rw [show v z = 0 from dite_eq_right hz,mul_zero])
    calc
      _ = ∑ z : ↥points, mass z.val * v z.val :=
        Fintype.sum_equiv (show G.Vertex ≃ ↥points from Equiv.refl _) _ _ (fun _ => rfl)
      _ = ∑ z ∈ points, mass z * v z := by
        simpa only [Finset.attach_eq_univ] using (Finset.sum_attach points (fun z => mass z*v z))
      _ = ∑ z ∈ real, mass z * v z := hh'.symm
      _ = _ := by
        rw [← Finset.sum_attach real]
        simp only [Finset.attach_eq_univ]
        exact Finset.sum_congr rfl fun z _ => by
          rw [show v z.val = U z from dite_eq_left z.property]
  have ht := sum_currentDivergence_mul G.tail G.head J (fun z => v z.val)
  change (∑ z : G.Vertex, G.divergence J z * v z.val) =
    ∑ e : G.Edge, J e * (v (G.tail e).val - v (G.head e).val) at ht
  simp_rw [hterms] at ht
  rw [hs] at ht
  have he := augmentedPositiveGrid_energy_le_comparison b H {a} real points hpout U
  change (∑ z : real, mass z.val * U z)^2 ≤ _
  rw [ht]
  exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ J (fun e => v (G.tail e).val - v (G.head e).val)).trans
    (mul_le_mul hE he (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by dsimp [η]; positivity))

end LorentzMirror.Moments
