import LorentzMirror.Moments.PhysicalSingleCellGround
import LorentzMirror.Escape.Retention.PhysicalRetainedGround
import LorentzMirror.Escape.Retention.HierarchyMass

namespace LorentzMirror.Retention

open scoped Classical BigOperators

set_option maxHeartbeats 1000000 in
/-- The actual equally split physical tile mass has squared norm
at most ((b^d-1)^{-j}) at depth (j). Its child count is the
number of genuinely retained children of the physical parent. -/
theorem physicalTileMass_sq_le {d b h : ℕ} (hb : 0 < b) (hr : 0 < b^d-1)
    (base : Site d → Prop) (root : Site d) (hroot : physicalTileGood b base h root) (j : ℕ) :
    let S := physicalTileFrontier b h base {root} j
    ∑ x : S, (physicalTileMass b h base root j x.val)^2 ≤ 1 / ((b^d-1 : ℕ) : ℝ)^j := by
  classical
  intro S
  let L (k : ℕ) := ↥(physicalTileFrontier b h base {root} k)
  let parent (k : ℕ) : L (k+1) → L k :=
    retainedTileParent hb (physicalTileFrontier b h base {root} k) (physicalChildTest b h base k)
  let start (p : L 0) : ℝ := if p.val = root then 1 else 0
  have hcount (k : ℕ) (p : L k) : b^d-1 ≤
      @Fintype.card {x // parent k x = p} (@Subtype.fintype (L (k+1))
        (fun x => parent k x = p) (fun x => Classical.propDecidable _) _) := by
    have hhole := physicalTileFrontier_oneBad hb base {root} (by simpa using hroot) k p.val p.property
    have he := Finset.card_filter_add_card_filter_not (s := physicalChildren b p.val)
      (p := physicalChildTest b h base k)
    rw [physicalChildren_card] at he
    have hf := retainedTileParent_fiber_card hb (physicalTileFrontier b h base {root} k)
      (physicalChildTest b h base k) p
    change _ = (goodChildren b p.val (physicalChildTest b h base k)).card at hf
    have hl : b^d-1 ≤ (goodChildren b p.val (physicalChildTest b h base k)).card := by
      change _ ≤ ((physicalChildren b p.val).filter (physicalChildTest b h base k)).card
      omega
    exact hl.trans_eq (hf.symm.trans (congrArg (@Fintype.card {x // parent k x = p}) (Subsingleton.elim _ _)))
  have hd (x : S) : descendantWeights (L := L) parent start j x =
      physicalTileMass b h base root j x.val :=
    descendantWeights_eq_physicalDescendantWeight hb base {root}
      (fun y => if y = root then 1 else 0) j x
  have hstart : ∑ p : L 0, (start p)^2 = 1 := by
    let p : L 0 := ⟨root,Finset.mem_singleton_self _⟩
    rw [Finset.sum_eq_single p]
    · simp [start,p]
    · intro x _ hx
      have he : x.val ≠ root := fun he => hx (Subtype.ext he)
      simp [start,he]
    · simp
  have hs := descendantWeights_sq_le parent start hr hcount j
  simpa only [hd,hstart] using hs


/-- The same squared-mass bound for any finite observation of the
physical bottom cells, using the literal zero mass off the frontier. -/
theorem physicalTileMass_sq_on_le {d b h : ℕ} (hb : 0 < b) (hr : 0 < b^d-1)
    (base : Site d → Prop) (r : Site d) (hroot : physicalTileGood b base h r)
    (cells : Finset (Site d)) :
    ∑ x : cells, (physicalTileMass b h base r h x.val)^2 ≤ 1 / ((b^d-1 : ℕ) : ℝ)^h := by
  classical
  let S := physicalTileFrontier b h base {r} h
  let w (x : Site d) := (physicalTileMass b h base r h x)^2
  have hz (x : Site d) (hx : x ∉ S) : w x = 0 := by
    unfold w physicalTileMass
    rw [physicalDescendantWeight_eq_zero_outside hb base {r} (fun y => if y = r then 1 else 0) (by
      intro y hy
      exact ite_eq_right (by simpa only [Finset.mem_singleton] using hy)) h x hx,zero_pow (by decide)]
  have hs : (∑ x ∈ cells ∩ S, w x) = ∑ x ∈ cells, w x := by
    apply Finset.sum_subset Finset.inter_subset_left
    intro x hx hn
    exact hz x (fun hs => hn (Finset.mem_inter.mpr ⟨hx,hs⟩))
  rw [← Finset.sum_subtype cells (fun _ => Iff.rfl) w,← hs]
  exact (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
    (fun _ _ _ => sq_nonneg _)).trans (by
      rw [Finset.sum_subtype S (fun _ => Iff.rfl) w]
      exact physicalTileMass_sq_le hb hr base r hroot h)

end LorentzMirror.Retention

namespace LorentzMirror.Moments

open LorentzMirror.Retention LorentzMirror.Retention.CurrentLevel
open scoped Classical BigOperators

set_option maxHeartbeats 1400000 in
/-- Test the actual distribution from a retained tile at height
`h` against the physical comparison network. Its tested squared
dual norm gains exactly the contraction to depth `h`. -/
theorem physicalRetainedGround_mass_test (b n h m : ℕ) (hb : 3 ≤ b)
    (base : Site (n+3) → Prop) (a ghost : Site (n+3)) (axis : Fin (n+3))
    (hroot : physicalTileGood b base (h+m) a) (hface : axisStep a ghost axis)
    (x : ↥(physicalTileFrontier b (h+m) base {a} m))
    (U : ↥(physicalTileFrontier b (h+m) base {a} (h+m)) → ℝ) :
    let H := h+m
    let real := physicalTileFrontier b H base {a} H
    let good := groundAugmentedGood b H ghost base
    let η := ((2*(n+3) : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1))
    let G := tileCurrentLevel (projectionGroundSites b H {a} real)
    let v := projectionZeroExtend U
    η < 1 →
    (∑ z : real, physicalTileMass b h good x.val h z.val * U z)^2 ≤
      (η^h*(Real.sqrt ((b^(n+3) : ℕ) : ℝ)/(1-Real.sqrt η)+1)^2) *
      ∑ e : G.Edge, (v (G.tail e).val - v (G.head e).val)^2 := by
  classical
  intro H real good η G v hη
  have hb₀ : 0 < b := by omega
  let root (r : ℕ) := (tileParent b)^[r] x.val
  have ha : root m = a := by
    exact Finset.mem_singleton.mp (frontier_ancestor (h := H) hb₀ base {a} 0 m (by simpa only [Nat.zero_add] using x.property))
  have hne : a ≠ ghost := by
    intro he
    have hh := hface.1
    rw [← he] at hh
    omega
  let roots : Finset (Site (n+3)) := {a,ghost}
  let top := physicalTileFrontier b H good roots H
  have hg (z : Site (n+3)) (hz : z ∈ roots) := groundAugmentedGood_roots hb₀ base a ghost hroot z hz
  have hroot_mono (k : ℕ) : physicalTileFrontier b H good {a} k ⊆ physicalTileFrontier b H good roots k := by
    induction k with
    | zero =>
      intro z hz
      change z ∈ {a} at hz
      change z ∈ roots
      simp [Finset.mem_singleton.mp hz,roots]
    | succ k ih =>
      intro z hz
      change z ∈ retainedTileChildren b (physicalTileFrontier b H good {a} k) _ at hz
      change z ∈ retainedTileChildren b (physicalTileFrontier b H good roots k) _
      obtain ⟨hp,ht⟩ := (mem_retainedTileChildren hb₀ _ _ _).mp hz
      exact (mem_retainedTileChildren hb₀ _ _ _).mpr ⟨ih hp,ht⟩
  have hreal (k : ℕ) : physicalTileFrontier b H base {a} k ⊆ physicalTileFrontier b H good roots k :=
    (physicalTileFrontier_mono_base hb₀ (fun _ hx => Or.inl hx) {a} k).trans (hroot_mono k)
  have hanc (r : ℕ) (hr : r ≤ m) : root r ∈ physicalTileFrontier b H good roots (m-r) := by
    apply hreal
    apply frontier_ancestor hb₀ base {a} (m-r) r
    rw [Nat.sub_add_cancel hr]
    exact x.property
  have hpar (r : ℕ) : tileParent b (root r) = root (r+1) := by
    simp only [root,Function.iterate_succ_apply']
  have hchild (r : ℕ) (hr : r < m) :
      root r ∈ goodChildren b (root (r+1)) (physicalTileGood b good (h+r)) := by
    apply Finset.mem_filter.mpr
    refine ⟨(mem_physicalChildren hb₀ _ _).mpr (hpar r),?_⟩
    have hg' := physicalTileFrontier_good hb₀ good roots hg (m-r) (show m-r ≤ h+m by omega)
      (root r) (hanc r hr.le)
    rwa [show H-(m-r) = h+r by dsimp [H]; omega] at hg'
  have hhole (r : ℕ) (hr : r < m) :
      ((physicalChildren b (root (r+1))).filter fun z => ¬physicalTileGood b good (h+r) z).card ≤ 1 := by
    let k := m-(r+1)
    have hk : k < H := by dsimp [k,H]; omega
    have ht : H-(k+1) = h+r := by dsimp [k,H]; omega
    have hs := physicalTileFrontier_oneBad hb₀ good roots hg k (root (r+1)) (hanc (r+1) (by omega))
    have hk' : k < h+m := hk
    have ht' : h+m-(k+1) = h+r := ht
    simpa only [physicalChildTest,hk',ht',true_implies] using hs
  let loc (r : ℕ) := physicalTileFrontier b (h+r) good
    (goodChildren b (root (r+1)) (physicalTileGood b good (h+r))) (h+r)
  let points := ((Finset.range m).biUnion loc) ∪ top
  have hpoints : points ⊆ top := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · obtain ⟨r,hr,hrz⟩ := Finset.mem_biUnion.mp hz
      have hr' := Finset.mem_range.mp hr
      have hp : goodChildren b (root (r+1)) (physicalTileGood b good (h+r)) ⊆
          physicalTileFrontier b H good roots (m-r) := by
        intro y hy
        obtain ⟨hy₁,hy₂⟩ := Finset.mem_filter.mp hy
        have he : m-r = m-(r+1)+1 := by omega
        rw [he]
        change y ∈ retainedTileChildren b (physicalTileFrontier b H good roots (m-(r+1))) _
        refine (mem_retainedTileChildren hb₀ _ _ _).mpr ⟨?_,?_⟩
        · rw [(mem_physicalChildren hb₀ _ _).mp hy₁]
          exact hanc _ (by omega)
        · intro _
          have he : H-(m-(r+1)+1) = h+r := by dsimp [H]; omega
          rwa [he]
      have hs := physicalTileFrontier_shift_mem hb₀ good roots _ (m-r) (show m-r ≤ h+m by omega) hp (h+r) z
      rw [show H-(m-r) = h+r by dsimp [H]; omega,show m-r+(h+r) = H by dsimp [H]; omega] at hs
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
  let Q := positiveTileLevel points
  have hflow := physicalRetainedCurrent_to_artificial b n h m hb base root ghost axis
    (by simpa only [ha] using hroot) (by simpa only [ha] using hface) hchild hhole hη
  have hsupp : ((Finset.range m).biUnion loc) ∪
      physicalTileFrontier b H good {root m,ghost} H = points := by simp [points,top,roots,ha]
  change ∃ flow : (positiveTileLevel (((Finset.range m).biUnion loc) ∪
      physicalTileFrontier b H good {root m,ghost} H)).Edge → ℝ, _ at hflow
  rw [hsupp] at hflow
  obtain ⟨flow,hdiv,henergy⟩ := hflow
  let mass (z : Site (n+3)) := physicalTileMass b h good x.val h z
  have hr : real ⊆ points := fun z hz => Finset.mem_union_right _ (hreal H hz)
  let emb : real ↪ Q.Vertex := ⟨fun z => ⟨z.val,hr z.property⟩,
    fun _ _ he => Subtype.ext (congrArg (fun z : Q.Vertex => z.val) he)⟩
  have hsum : (∑ z : Q.Vertex, Q.divergence flow z * v z.val) = ∑ z : real, mass z.val * U z := by
    classical
    have he (z : Q.Vertex) : Q.divergence flow z * v z.val =
      ∑ i : real, if emb i = z then mass i.val * U i else 0 := by
      by_cases hz : z.val ∈ real
      · let i : real := ⟨z.val,hz⟩
        have hi : emb i = z := Subtype.ext rfl
        rw [Finset.sum_eq_single i]
        · have hd := hdiv z
          change Q.divergence flow z = mass z.val - physicalTileMass b H good ghost H z.val at hd
          rw [ite_eq_left hi,hd,hghost _ hz,sub_zero]
          have hv : v z.val = U i := dite_eq_left hz
          rw [hv]
        · intro j _ hj
          rw [ite_eq_right (fun he => hj (emb.injective (he.trans hi.symm)))]
        · simp
      · have hn (i : real) : emb i ≠ z := fun h => hz ((congrArg Subtype.val h) ▸ i.property)
        have hv : v z.val = 0 := dite_eq_right hz
        rw [hv,mul_zero]
        simp only [hn,ite_false,Finset.sum_const_zero]
    simp_rw [he]
    rw [Finset.sum_comm]
    simp
  have ht := sum_currentDivergence_mul Q.tail Q.head flow (fun z => v z.val)
  change (∑ z : Q.Vertex, Q.divergence flow z * v z.val) =
    ∑ e : Q.Edge, flow e * (v (Q.tail e).val - v (Q.head e).val) at ht
  rw [hsum] at ht
  have he := augmentedPositiveGrid_energy_le_comparison b H {a} real points hpout U
  rw [ht]
  exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ flow
    (fun e => v (Q.tail e).val - v (Q.head e).val)).trans
      (mul_le_mul henergy he (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))

end LorentzMirror.Moments
