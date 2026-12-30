import LorentzMirror.Escape.Retention.PhysicalTilePatch
import LorentzMirror.Escape.Retention.CutRetention

namespace LorentzMirror.Retention

open CurrentLevel
open scoped Classical

/-- Higher-level goodness applied to the actual physical child blocks. -/
noncomputable def physicalTileGood {d : ℕ} (b : ℕ) (base : Site d → Prop) :
    ℕ → Site d → Prop :=
  goodAt (L := fun _ => Site d) (fun _ => physicalChildren b) base

/-- Once the desired depth has been reached, retain all further
children. This lets finite-depth refinements share the same indices. -/
def physicalChildTest {d : ℕ} (b h : ℕ) (base : Site d → Prop) (k : ℕ) (x : Site d) : Prop :=
  k < h → physicalTileGood b base (h-(k+1)) x

/-- Physical tile indices from the top to the elementary cells, keeping
only children that pass their height's goodness test. -/
noncomputable def physicalTileFrontier {d : ℕ} (b h : ℕ) (base : Site d → Prop)
    (roots : Finset (Site d)) : ℕ → Finset (Site d)
  | 0 => roots
  | k+1 => retainedTileChildren b (physicalTileFrontier b h base roots k) (physicalChildTest b h base k)

theorem physicalTileFrontier_good {d b h : ℕ} (hb : 0 < b) (base : Site d → Prop)
    (roots : Finset (Site d)) (hroot : ∀ x ∈ roots, physicalTileGood b base h x)
    (k : ℕ) (hk : k ≤ h) :
    ∀ x ∈ physicalTileFrontier b h base roots k, physicalTileGood b base (h-k) x := by
  cases k with
  | zero => simpa [physicalTileFrontier] using hroot
  | succ k =>
    intro x hx
    have h := ((mem_retainedTileChildren hb _ _ x).mp hx).2
    exact h (by omega)

theorem physicalTileFrontier_oneBad {d b h : ℕ} (hb : 0 < b) (base : Site d → Prop)
    (roots : Finset (Site d)) (hroot : ∀ x ∈ roots, physicalTileGood b base h x)
    (k : ℕ) (x : Site d) (hx : x ∈ physicalTileFrontier b h base roots k) :
    ((physicalChildren b x).filter (fun y => ¬physicalChildTest b h base k y)).card ≤ 1 := by
  by_cases hk : k < h
  · have hgood := physicalTileFrontier_good hb base roots hroot k hk.le x hx
    have he : h-k = (h-(k+1))+1 := by omega
    rw [he] at hgood
    simpa [physicalChildTest,hk,physicalTileGood,goodAt] using hgood
  · simp [physicalChildTest,hk]

/-- Signed current refinement through the actual retained hierarchy.
At depth `k` divergence is split among the retained physical
descendants, and the energy contracts with exactly the physical
degree times the local two-parent cost. -/
theorem physicalTileHierarchy_current (b n h : ℕ) (hb : 3 ≤ b)
    (base : Site (n+3) → Prop) (roots : Finset (Site (n+3)))
    (hroot : ∀ x ∈ roots, physicalTileGood b base h x)
    (initial : (positiveTileLevel roots).Edge → ℝ) (k : ℕ) :
    let levels (j : ℕ) := positiveTileLevel (physicalTileFrontier b h base roots j)
    let p (j : ℕ) : (levels (j+1)).Vertex → (levels j).Vertex :=
      retainedTileParent (by omega) (physicalTileFrontier b h base roots j) (physicalChildTest b h base j)
    let η := ((2*(n+3) : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1))
    ∃ J : (levels k).Edge → ℝ,
      (levels k).divergence J = descendantWeights (L := fun j => (levels j).Vertex) p
        ((positiveTileLevel roots).divergence initial) k ∧
      (levels k).energy J ≤ η^k*((positiveTileLevel roots).energy initial) := by
  intro levels p η
  let R (j : ℕ) : Refinement (levels j) (levels (j+1)) (p j) (2*(n+3))
      ((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1)) :=
    physicalTileRefinementPositive b n hb (physicalTileFrontier b h base roots j)
      (physicalChildTest b h base j) (physicalTileFrontier_oneBad (by omega) base roots hroot j)
  refine ⟨Refinement.down R initial k,Refinement.divergence_down R initial k,?_⟩
  have hη : 0 ≤ η := by
    dsimp [η]
    positivity
  exact Refinement.energy_down η hη R (fun _ => le_rfl) initial k

end LorentzMirror.Retention

namespace LorentzMirror.Retention

open CurrentLevel
open scoped Classical BigOperators

/-- A physical top edge sends one unit from one root tile to its
neighbor. Its refined current simultaneously spreads each end to
all of that root's retained descendants, at energy at most `eta^k`. -/
theorem physicalTileHierarchy_unitEdge (b n h : ℕ) (hb : 3 ≤ b)
    (base : Site (n+3) → Prop) (roots : Finset (Site (n+3)))
    (hroot : ∀ x ∈ roots, physicalTileGood b base h x)
    (e : (positiveTileLevel roots).Edge) (k : ℕ) :
    let levels (j : ℕ) := positiveTileLevel (physicalTileFrontier b h base roots j)
    let p (j : ℕ) : (levels (j+1)).Vertex → (levels j).Vertex :=
      retainedTileParent (by omega) (physicalTileFrontier b h base roots j) (physicalChildTest b h base j)
    let η := ((2*(n+3) : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1))
    ∃ J : (levels k).Edge → ℝ,
      (levels k).divergence J = descendantWeights (L := fun j => (levels j).Vertex) p
        (fun x => (if (positiveTileLevel roots).tail e = x then 1 else 0) -
          (if (positiveTileLevel roots).head e = x then 1 else 0)) k ∧
      (levels k).energy J ≤ η^k := by
  intro levels p η
  let top := positiveTileLevel roots
  let flow : top.Edge → ℝ := fun f => if f = e then 1 else 0
  have hdiv : top.divergence flow =
      fun x => (if top.tail e = x then 1 else 0) - (if top.head e = x then 1 else 0) := by
    funext x
    unfold divergence currentDivergence flow
    simp_rw [← ite_and, and_comm (a := _ = x), ite_and]
    simp
  have hE : top.energy flow = 1 := by
    unfold energy flow
    simp [ite_pow]
  obtain ⟨J,hJ,henergy⟩ := physicalTileHierarchy_current b n h hb base roots hroot flow k
  change (levels k).energy J ≤ η^k * top.energy flow at henergy
  exact ⟨J,by rwa [hdiv] at hJ,by simpa only [hE,mul_one] using henergy⟩

end LorentzMirror.Retention
