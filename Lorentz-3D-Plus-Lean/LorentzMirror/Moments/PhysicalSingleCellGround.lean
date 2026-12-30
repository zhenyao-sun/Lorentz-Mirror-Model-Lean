import LorentzMirror.Moments.PhysicalGroundTileSupport
import LorentzMirror.Moments.OldProjectionRoute
import LorentzMirror.Escape.Retention.PhysicalRetainedGround

namespace LorentzMirror.Moments

open LorentzMirror.Retention LorentzMirror.Retention.CurrentLevel
open scoped Classical BigOperators

/-- Test the unit mass at any retained elementary cell by the actual
retained-chain current. Its energy bound is uniform in the top height. -/
theorem physicalSingleCellGround_test (b n H : ℕ) (hb : 3 ≤ b)
    (base : Site (n+3) → Prop) (a ghost : Site (n+3)) (axis : Fin (n+3))
    (hroot : physicalTileGood b base H a) (hface : axisStep a ghost axis)
    (x : ↥(physicalTileFrontier b H base {a} H))
    (U : ↥(physicalTileFrontier b H base {a} H) → ℝ) :
    let real := physicalTileFrontier b H base {a} H
    let η := ((2*(n+3) : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1))
    let M := tileCurrentLevel (projectionGroundSites b H {a} real)
    let v := projectionZeroExtend U
    η < 1 → (U x)^2 ≤
      (Real.sqrt ((b^(n+3) : ℕ) : ℝ)/(1-Real.sqrt η)+1)^2 *
        ∑ e : M.Edge, (v (M.tail e).val - v (M.head e).val)^2 := by
  classical
  intro real η M v hη
  have hb₀ : 0 < b := by omega
  let root (r : ℕ) := (tileParent b)^[r] x.val
  have ha : root H = a := by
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
  have hanc (r : ℕ) (hr : r ≤ H) : root r ∈ physicalTileFrontier b H good roots (H-r) := by
    apply hreal
    apply frontier_ancestor hb₀ base {a} (H-r) r
    rw [Nat.sub_add_cancel hr]
    exact x.property
  have hpar (r : ℕ) : tileParent b (root r) = root (r+1) := by
    simp only [root, Function.iterate_succ_apply']
  have hchild (r : ℕ) (hr : r < H) :
      root r ∈ goodChildren b (root (r+1)) (physicalTileGood b good r) := by
    apply Finset.mem_filter.mpr
    exact ⟨(mem_physicalChildren hb₀ _ _).mpr (hpar r),
      by simpa only [Nat.sub_sub_self hr.le] using
        physicalTileFrontier_good hb₀ good roots hg (H-r) (Nat.sub_le _ _) (root r) (hanc r hr.le)⟩
  have hhole (r : ℕ) (hr : r < H) :
      ((physicalChildren b (root (r+1))).filter fun y => ¬physicalTileGood b good r y).card ≤ 1 := by
    let k := H-(r+1)
    have hk : k < H := by dsimp [k]; omega
    have ht : H-(k+1) = r := by dsimp [k]; omega
    have hs := physicalTileFrontier_oneBad hb₀ good roots hg k (root (r+1)) (hanc (r+1) (by omega))
    simpa only [physicalChildTest, hk, ht, true_implies] using hs
  let loc (r : ℕ) := physicalTileFrontier b r good
    (goodChildren b (root (r+1)) (physicalTileGood b good r)) r
  let points := ((Finset.range H).biUnion loc) ∪ top
  have hpoints : points ⊆ top := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · obtain ⟨r,hr,hrz⟩ := Finset.mem_biUnion.mp hz
      have hr' := Finset.mem_range.mp hr
      have hp : goodChildren b (root (r+1)) (physicalTileGood b good r) ⊆
          physicalTileFrontier b H good roots (H-r) := by
        intro y hy
        obtain ⟨hy₁,hy₂⟩ := Finset.mem_filter.mp hy
        have he : H-r = H-(r+1)+1 := by omega
        rw [he]
        change y ∈ retainedTileChildren b (physicalTileFrontier b H good roots (H-(r+1))) _
        refine (mem_retainedTileChildren hb₀ _ _ _).mpr ⟨?_, ?_⟩
        · rw [(mem_physicalChildren hb₀ _ _).mp hy₁]
          exact hanc _ (by omega)
        · intro _
          have he : H-(H-(r+1)+1) = r := by omega
          rw [he]
          exact hy₂
      have hs := physicalTileFrontier_shift_mem hb₀ good roots _ (H-r) (Nat.sub_le _ _) hp r z
      rw [Nat.sub_sub_self hr'.le, Nat.sub_add_cancel hr'.le] at hs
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
  have hflow : ∃ J : G.Edge → ℝ,
      (∀ z : G.Vertex, G.divergence J z =
        (if z.val = x.val then 1 else 0) - physicalTileMass b H good ghost H z.val) ∧
      G.energy J ≤ (Real.sqrt ((b^(n+3) : ℕ) : ℝ)/(1-Real.sqrt η)+1)^2 := by
    have hj := physicalRetainedCurrent_to_artificial b n 0 H hb base root ghost axis
      (by simpa only [Nat.zero_add,ha] using hroot) (by simpa only [ha] using hface)
      (by simpa only [Nat.zero_add] using hchild) (by simpa only [Nat.zero_add] using hhole)
      (by simpa only [Nat.zero_add] using hη)
    have hsupp : (((Finset.range H).biUnion fun r =>
        physicalTileFrontier b (0+r) (groundAugmentedGood b (0+H) ghost base)
          (goodChildren b (root (r+1)) (physicalTileGood b (groundAugmentedGood b (0+H) ghost base) (0+r)))
          (0+r)) ∪ physicalTileFrontier b (0+H) (groundAugmentedGood b (0+H) ghost base)
            {root H,ghost} (0+H)) = points := by
      simp only [points, loc, top, good, roots, Nat.zero_add, ha]
    rw [hsupp] at hj
    obtain ⟨J, hJ, hE⟩ := hj
    refine ⟨J, ?_, ?_⟩
    · intro z
      have hz := hJ z
      by_cases he : z.val = x.val <;>
        simpa only [Nat.zero_add, good, physicalTileMass, physicalDescendantWeight, root,
          Function.iterate_zero_apply, he, ite_true, ite_false] using hz
    · simpa only [pow_zero, one_mul, η] using hE
  obtain ⟨J, hJ, hE⟩ := hflow
  have htest (z : G.Vertex) : G.divergence J z * v z.val =
      if z.val = x.val then U x else 0 := by
    have hd := hJ z
    change G.divergence J z = (if z.val = x.val then 1 else 0) -
      physicalTileMass b H good ghost H z.val at hd
    by_cases hz : z.val ∈ real
    · rw [hd, hghost _ hz, sub_zero]
      by_cases he : z.val = x.val
      · have he' : (⟨z.val,hz⟩ : real) = x := Subtype.ext he
        have hv : v z.val = U ⟨z.val,hz⟩ := dite_eq_left hz
        rw [ite_eq_left he, hv, he', one_mul, ite_eq_left he]
      · simp only [he, ite_false, zero_mul]
    · have he : z.val ≠ x.val := fun he => hz (he.symm ▸ x.property)
      have hv : v z.val = 0 := dite_eq_right hz
      rw [hv, mul_zero, ite_eq_right he]
  have hxG : x.val ∈ points := Finset.mem_union_right _ (hreal H x.property)
  let z₀ : G.Vertex := ⟨x.val,hxG⟩
  have hs : (∑ z : G.Vertex, if z.val = x.val then U x else 0) = U x := by
    rw [Finset.sum_eq_single z₀]
    · exact ite_eq_left rfl
    · intro z _ hz
      exact ite_eq_right (fun he => hz (Subtype.ext he))
    · simp
  have ht := sum_currentDivergence_mul G.tail G.head J (fun z => v z.val)
  change (∑ z : G.Vertex, G.divergence J z * v z.val) =
    ∑ e : G.Edge, J e * (v (G.tail e).val - v (G.head e).val) at ht
  rw [show (∑ z : G.Vertex, G.divergence J z * v z.val) =
    ∑ z : G.Vertex, if z.val = x.val then U x else 0 from Finset.sum_congr rfl fun z _ => htest z, hs] at ht
  have he := augmentedPositiveGrid_energy_le_comparison b H {a} real points hpout U
  rw [ht]
  exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ J (fun e => v (G.tail e).val - v (G.head e).val)).trans
    (mul_le_mul hE he (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))

namespace CutVolume.PhysicalCellMeans

/-- The actual retained elementary cell mean has a height-uniform
grounded dual norm. -/
theorem physicalSingleCell_mean_charge (b n h : ℕ) (hb : 3 ≤ b)
    (base : Site (n+3) → Prop) (root ghost : Site (n+3)) (axis : Fin (n+3))
    (hroot : physicalTileGood b base h root) (hface : axisStep root ghost axis)
    {B : ℕ} [NeZero B] {V : CutVolume (n+3)} {ω : Environment (n+3)} {mark : Site (n+3) → Bool}
    (X : PhysicalCellMeans V ω mark B (physicalTileFrontier b h base {root} h))
    (volume : ∀ z ∈ V.sites, ∃ x : Site (n+3), (tileParent b)^[h] x ∈ ({root} : Finset _) ∧
      z ∈ cellSites (scaledCellCorner X.origin B x) B)
    (K : ℝ) (hK : 0 < K)
    (shared : ∀ (i j : ↥(physicalTileFrontier b h base {root} h)) a,
      j.val = GridLink.head (i.val,(a,true)) → K ≤ (X.sharedPorts i j a).card)
    (outer : ∀ (i : ↥(physicalTileFrontier b h base {root} h)) (v : Port (n+3)),
      (tileParent b)^[h] (GridLink.head (i.val,v)) ∉ ({root} : Finset _) →
      K ≤ (V.completeFacePorts ω (X.inside i) v.1).card)
    (u : V.Interior ω X.core → ℝ) {C₀ : ℝ}
    (budget : V.FaceJumpBudget ω mark X.corners X.corners_inside u C₀) {slope : ℝ}
    (hslope : 0 < slope) (expand : X.Expands slope) :
    let real := physicalTileFrontier b h base {root} h
    let η := ((2*(n+3) : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1))
    let Q : ℝ := 8 * (X.maxMarks : ℝ) + 128 * ((n+3 : ℕ) : ℝ)^2 *
      X.maxMarks * (X.maxMarks + 1 : ℝ)^2 / slope^2
    η < 1 → ∀ i : real, (X.mean u i)^2 ≤
      (Real.sqrt ((b^(n+3) : ℕ) : ℝ)/(1-Real.sqrt η)+1)^2 *
        (((10 * Q + 20) / K) * C₀) := by
  intro real η Q hη i
  have htest := physicalSingleCellGround_test b n h hb base root ghost axis hroot hface i (X.mean u) hη
  have he := X.physicalProjection_comparison_charge b h {root} volume K hK shared outer u budget hslope expand
  exact htest.trans (mul_le_mul_of_nonneg_left he (sq_nonneg _))

/-- The same comparison using the full physical jump energy. -/
theorem physicalSingleCell_mean_bound (b n h : ℕ) (hb : 3 ≤ b)
    (base : Site (n+3) → Prop) (root ghost : Site (n+3)) (axis : Fin (n+3))
    (hroot : physicalTileGood b base h root) (hface : axisStep root ghost axis)
    {B : ℕ} [NeZero B] {V : CutVolume (n+3)} {ω : Environment (n+3)} {mark : Site (n+3) → Bool}
    (X : PhysicalCellMeans V ω mark B (physicalTileFrontier b h base {root} h))
    (volume : ∀ z ∈ V.sites, ∃ x : Site (n+3), (tileParent b)^[h] x ∈ ({root} : Finset _) ∧
      z ∈ cellSites (scaledCellCorner X.origin B x) B)
    (K : ℝ) (hK : 0 < K)
    (shared : ∀ (i j : ↥(physicalTileFrontier b h base {root} h)) a,
      j.val = GridLink.head (i.val,(a,true)) → K ≤ (X.sharedPorts i j a).card)
    (outer : ∀ (i : ↥(physicalTileFrontier b h base {root} h)) (v : Port (n+3)),
      (tileParent b)^[h] (GridLink.head (i.val,v)) ∉ ({root} : Finset _) →
      K ≤ (V.completeFacePorts ω (X.inside i) v.1).card)
    (O : V.Orientation ω X.core) (u : V.Interior ω X.core → ℝ) {slope : ℝ}
    (hslope : 0 < slope) (expand : X.Expands slope) :
    let real := physicalTileFrontier b h base {root} h
    let η := ((2*(n+3) : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1))
    let Q : ℝ := 8 * (X.maxMarks : ℝ) + 128 * ((n+3 : ℕ) : ℝ)^2 *
      X.maxMarks * (X.maxMarks + 1 : ℝ)^2 / slope^2
    η < 1 → ∀ i : real, (X.mean u i)^2 ≤
      (Real.sqrt ((b^(n+3) : ℕ) : ℝ)/(1-Real.sqrt η)+1)^2 *
        (((10 * Q + 20) / K) * (V.directed ω X.core O).energy u) := by
  exact physicalSingleCell_mean_charge b n h hb base root ghost axis hroot hface X volume K hK shared outer u (V.totalFaceJumpBudget ω mark X.corners X.corners_inside O u)
    hslope expand

end CutVolume.PhysicalCellMeans

end LorentzMirror.Moments
