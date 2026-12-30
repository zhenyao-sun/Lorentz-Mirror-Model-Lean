import LorentzMirror.Moments.AugmentedGroundEnergy
import LorentzMirror.Escape.Retention.PhysicalGroundTile

namespace LorentzMirror.Moments

open LorentzMirror.Retention
open scoped Classical BigOperators

/-- The all-good ground copy changes no goodness test in a
physical subtree whose top ancestor differs from the copy. -/
theorem groundAugmentedGood_iff_of_other_ancestor {d b H : ℕ} (hb : 0 < b)
    (base : Site d → Prop) (ghost : Site d) (j : ℕ) (hj : j ≤ H) (x : Site d)
    (hx : (tileParent b)^[H-j] x ≠ ghost) :
    physicalTileGood b (groundAugmentedGood b H ghost base) j x ↔ physicalTileGood b base j x := by
  classical
  induction j generalizing x with
  | zero =>
    rw [Nat.sub_zero] at hx
    simp only [physicalTileGood, goodAt, groundAugmentedGood, hx, or_false]
  | succ j ih =>
    change ((physicalChildren b x).filter fun z =>
      ¬ physicalTileGood b (groundAugmentedGood b H ghost base) j z).card ≤ 1 ↔
      ((physicalChildren b x).filter fun z => ¬ physicalTileGood b base j z).card ≤ 1
    have hfilters : ((physicalChildren b x).filter fun z =>
        ¬ physicalTileGood b (groundAugmentedGood b H ghost base) j z) =
        ((physicalChildren b x).filter fun z => ¬ physicalTileGood b base j z) := by
      ext z
      simp only [Finset.mem_filter]
      by_cases hz : z ∈ physicalChildren b x
      · have hp := (mem_physicalChildren hb _ _).mp hz
        have hne : (tileParent b)^[H-j] z ≠ ghost := by
          rw [show H-j = (H-(j+1))+1 by omega, Function.iterate_succ_apply, hp]
          exact hx
        simp only [hz, true_and, ih (by omega) z hne]
      · simp [hz]
    rw [hfilters]

/-- At every depth the augmented physical frontier agrees with
the real frontier outside the artificial root's descendants. -/
theorem groundAugmentedFrontier_mem_real {d b H : ℕ} (hb : 0 < b)
    (base : Site d → Prop) (roots : Finset (Site d)) (ghost : Site d)
    (k : ℕ) (hk : k ≤ H) (x : Site d)
    (hx : x ∈ physicalTileFrontier b H (groundAugmentedGood b H ghost base) (insert ghost roots) k)
    (hne : (tileParent b)^[k] x ≠ ghost) :
    x ∈ physicalTileFrontier b H base roots k := by
  classical
  induction k generalizing x with
  | zero =>
    change x ∈ insert ghost roots at hx
    change x ≠ ghost at hne
    exact (Finset.mem_insert.mp hx).resolve_left hne
  | succ k ih =>
    change x ∈ retainedTileChildren b
      (physicalTileFrontier b H (groundAugmentedGood b H ghost base) (insert ghost roots) k)
      (physicalChildTest b H (groundAugmentedGood b H ghost base) k) at hx
    obtain ⟨hparent,hgood⟩ := (mem_retainedTileChildren hb _ _ _).mp hx
    rw [Function.iterate_succ_apply] at hne
    change x ∈ retainedTileChildren b (physicalTileFrontier b H base roots k)
      (physicalChildTest b H base k)
    refine (mem_retainedTileChildren hb _ _ _).mpr ⟨ih (by omega) _ hparent hne, ?_⟩
    intro hk'
    have he : (tileParent b)^[H-(H-(k+1))] x ≠ ghost := by
      rw [Nat.sub_sub_self hk, Function.iterate_succ_apply]
      exact hne
    exact (groundAugmentedGood_iff_of_other_ancestor hb base ghost (H-(k+1))
      (Nat.sub_le _ _) x he).mp (hgood hk')

/-- The actual top-child ground current can test the physical
potential using exactly the common comparison graph's drop energy.
The far interior edges of the artificial copy are discarded. -/
theorem physicalGroundTile_test (b n h : ℕ) (hb : 3 ≤ b)
    (base : Site (n+3) → Prop) (root ghost : Site (n+3)) (axis : Fin (n+3))
    (hroot : physicalTileGood b base h root) (hface : axisStep root ghost axis)
    (U : ↥(physicalTileFrontier b h base {root} h) → ℝ) :
    let real := physicalTileFrontier b h base {root} h
    let roots : Finset (Site (n+3)) := {root, ghost}
    let good := groundAugmentedGood b h ghost base
    let levels (j : ℕ) := positiveTileLevel (physicalTileFrontier b h good roots j)
    let p (j : ℕ) : (levels (j+1)).Vertex → (levels j).Vertex :=
      retainedTileParent (by omega) (physicalTileFrontier b h good roots j)
        (physicalChildTest b h good j)
    let η := ((2*(n+3) : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1))
    let mass := descendantWeights (L := fun j => (levels j).Vertex) p
      (fun x : ↥roots => (if root = x.val then 1 else 0) - (if ghost = x.val then 1 else 0)) h
    let v := projectionZeroExtend U
    let M := tileCurrentLevel (projectionGroundSites b h {root} real)
    (∑ x : (levels h).Vertex, mass x * v x.val)^2 ≤
      η^h * ∑ e : M.Edge, (v (M.tail e).val - v (M.head e).val)^2 := by
  classical
  intro real roots good levels p η mass v M
  let points := physicalTileFrontier b h good roots h
  let A := levels h
  have hne : root ≠ ghost := by
    intro he
    have ha := hface.1
    rw [← he] at ha
    omega
  have houtside : ∀ x ∈ points, x ∉ real → (tileParent b)^[h] x ∉ ({root} : Finset _) := by
    intro x hx hn hparent
    apply hn
    have hxroot : (tileParent b)^[h] x = root := Finset.mem_singleton.mp hparent
    have hs : ({root, ghost} : Finset (Site (n+3))) = {ghost, root} := Finset.pair_comm _ _
    change x ∈ physicalTileFrontier b h (groundAugmentedGood b h ghost base) {root, ghost} h at hx
    rw [hs] at hx
    exact groundAugmentedFrontier_mem_real (by omega) base {root} ghost h le_rfl x hx
      (by rw [hxroot]; exact hne)
  obtain ⟨J, hdiv, henergy⟩ := physicalGroundTile_current b n h hb base root ghost axis hroot hface
  have ht := sum_currentDivergence_mul A.tail A.head J (fun x => v x.val)
  change (∑ x : A.Vertex, A.divergence J x * v x.val) =
    ∑ e : A.Edge, J e * (v (A.tail e).val - v (A.head e).val) at ht
  have ht' : (∑ x : A.Vertex, mass x * v x.val) =
      ∑ e : A.Edge, J e * (v (A.tail e).val - v (A.head e).val) := by
    have he : A.divergence J = mass := hdiv
    rw [he] at ht
    exact ht
  have hd := augmentedPositiveGrid_energy_le_comparison b h {root} real points houtside U
  have hη : 0 ≤ η := by dsimp [η]; positivity
  rw [ht']
  calc
    _ ≤ A.energy J * ∑ e : A.Edge, (v (A.tail e).val - v (A.head e).val)^2 :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ J (fun e => v (A.tail e).val - v (A.head e).val)
    _ ≤ η^h * ∑ e : M.Edge, (v (M.tail e).val - v (M.head e).val)^2 :=
      mul_le_mul henergy hd (Finset.sum_nonneg fun _ _ => sq_nonneg _) (pow_nonneg hη _)

namespace CutVolume.PhysicalCellMeans

open LorentzMirror.Retention.CurrentLevel

/-- The refined top-root mean, tested by its actual exterior-copy
ground current, costs the hierarchy contraction times the physical
face comparison constant. -/
theorem physicalTopGround_mean_bound (b n h : ℕ) (hb : 3 ≤ b)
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
    let roots : Finset (Site (n+3)) := {root, ghost}
    let good := groundAugmentedGood b h ghost base
    let levels (j : ℕ) := positiveTileLevel (physicalTileFrontier b h good roots j)
    let p (j : ℕ) : (levels (j+1)).Vertex → (levels j).Vertex :=
      retainedTileParent (by omega) (physicalTileFrontier b h good roots j)
        (physicalChildTest b h good j)
    let η := ((2*(n+3) : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1))
    let mass := descendantWeights (L := fun j => (levels j).Vertex) p
      (fun x : ↥roots => (if root = x.val then 1 else 0) - (if ghost = x.val then 1 else 0)) h
    let v := projectionZeroExtend (X.mean u)
    let Q : ℝ := 8 * (X.maxMarks : ℝ) + 128 * ((n+3 : ℕ) : ℝ)^2 *
      X.maxMarks * (X.maxMarks + 1 : ℝ)^2 / slope^2
    (∑ x : (levels h).Vertex, mass x * v x.val)^2 ≤
      η^h * (((10 * Q + 20) / K) * (V.directed ω X.core O).energy u) := by
  intro roots good levels p η mass v Q
  have htail := physicalGroundTile_test b n h hb base root ghost axis hroot hface (X.mean u)
  have he := X.physicalProjection_comparison_energy b h {root} volume K hK shared outer O u hslope expand
  have hη : 0 ≤ η := by dsimp [η]; positivity
  exact htail.trans (mul_le_mul_of_nonneg_left he (pow_nonneg hη _))

end CutVolume.PhysicalCellMeans

end LorentzMirror.Moments
