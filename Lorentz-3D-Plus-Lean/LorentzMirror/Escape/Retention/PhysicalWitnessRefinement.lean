import LorentzMirror.Escape.Retention.PhysicalWitnessCurrent
import LorentzMirror.Escape.Retention.PhysicalTileHierarchy

namespace LorentzMirror.Retention

open CurrentLevel SimpleGraphCurrent
open scoped Classical BigOperators

private noncomputable def orientTileCurrent {d : ℕ} (s : Finset (Site d))
    (flow : (tileCurrentLevel s).Edge → ℝ) : (positiveTileLevel s).Edge → ℝ :=
  fun e => if physicalTileFlip s e then -flow e else flow e

private theorem orientTileCurrent_divergence {d : ℕ} (s : Finset (Site d))
    (flow : (tileCurrentLevel s).Edge → ℝ) :
    (positiveTileLevel s).divergence (orientTileCurrent s flow) =
      (tileCurrentLevel s).divergence flow := by
  funext x
  unfold divergence currentDivergence
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  change ((if (if physicalTileFlip s e then (tileCurrentLevel s).head e
      else (tileCurrentLevel s).tail e) = x then orientTileCurrent s flow e else 0) -
    (if (if physicalTileFlip s e then (tileCurrentLevel s).tail e
      else (tileCurrentLevel s).head e) = x then orientTileCurrent s flow e else 0)) = _
  cases h : physicalTileFlip s e
  · simp [h,orientTileCurrent]
  · by_cases ht : (tileCurrentLevel s).tail e = x <;>
      by_cases hh : (tileCurrentLevel s).head e = x <;> simp [h,ht,hh,orientTileCurrent] <;> split <;> simp_all

private theorem orientTileCurrent_energy {d : ℕ} (s : Finset (Site d))
    (flow : (tileCurrentLevel s).Edge → ℝ) :
    (positiveTileLevel s).energy (orientTileCurrent s flow) = (tileCurrentLevel s).energy flow := by
  unfold energy
  refine Finset.sum_congr rfl fun e _ => ?_
  cases h : physicalTileFlip s e <;> simp [orientTileCurrent,h]

set_option maxHeartbeats 1200000 in
/-- A physical witness endpoint sends its unit current to the
uniform good children of the good parent and then through their
actual good descendants. The entire current is present at the
chosen fine level, with the same divergence refinement on both ends. -/
theorem physicalWitnessPair_current_down (b n h : ℕ) (hb : 3 ≤ b)
    (base : Site (n+3) → Prop) (badParent goodParent root : Site (n+3))
    (w : PhysicalWitnessPair b badParent goodParent root (physicalTileGood b base h))
    (hroot : root ∈ goodChildren b goodParent (physicalTileGood b base h))
    (hhole : ((physicalChildren b goodParent).filter fun x => ¬physicalTileGood b base h x).card ≤ 1)
    (k : ℕ) :
    let good := physicalTileGood b base h
    let roots := goodChildren b badParent good ∪ goodChildren b goodParent good
    let levels (j : ℕ) := positiveTileLevel (physicalTileFrontier b h base roots j)
    let p (j : ℕ) : (levels (j+1)).Vertex → (levels j).Vertex :=
      retainedTileParent (by omega) (physicalTileFrontier b h base roots j)
        (physicalChildTest b h base j)
    let η := ((2*(n+3) : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1))
    ∃ J : (levels k).Edge → ℝ,
      (levels k).divergence J = descendantWeights (L := fun j => (levels j).Vertex) p
        (fun x : ↥roots => (if x.val = w.live then 1 else 0) -
          uniformOn ((goodChildren b goodParent good).attach.image
            (fun y => (⟨y.val,Finset.mem_union.mpr (Or.inr y.property)⟩ : ↥roots))) x) k ∧
      (levels k).energy J ≤ η^k*((2*b^(n+3) : ℕ) : ℝ) := by
  classical
  intro good roots levels p η
  have hr : ∀ x ∈ roots, good x := by
    intro x hx
    obtain h | h := Finset.mem_union.mp hx
    · exact (Finset.mem_filter.mp h).2
    · exact (Finset.mem_filter.mp h).2
  obtain ⟨J,hJ,hE⟩ := physicalWitnessPair_current b n hb badParent goodParent root good w hroot hhole
  let G := finiteTileGrid roots
  let initial : (tileCurrentLevel roots).Edge → ℝ := J
  let Q := orientTileCurrent roots initial
  have hfin : G.fintypeEdgeSet = (inferInstance : Fintype G.edgeSet) := Subsingleton.elim _ _
  rw [hfin] at hJ hE
  have hdiv : (positiveTileLevel roots).divergence Q =
      fun x : ↥roots => (if x.val = w.live then 1 else 0) -
        uniformOn ((goodChildren b goodParent good).attach.image
          (fun y => (⟨y.val,Finset.mem_union.mpr (Or.inr y.property)⟩ : ↥roots))) x := by
    refine (orientTileCurrent_divergence roots initial).trans ?_
    funext x
    exact hJ x
  have hbound : (positiveTileLevel roots).energy Q ≤ ((2*b^(n+3) : ℕ) : ℝ) := by
    exact (orientTileCurrent_energy roots initial).le.trans hE
  obtain ⟨K,hK,hKE⟩ := physicalTileHierarchy_current b n h hb base roots hr Q k
  refine ⟨K,?_,?_⟩
  · rw [hK,hdiv]
  · have hη : 0 ≤ η := by
      change 0 ≤ ((2*(n+3) : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1))
      positivity
    exact hKE.trans (mul_le_mul_of_nonneg_left hbound (pow_nonneg hη k))

/-- Route a retained child through the actual good sibling grid and
refine the resulting signed current to the selected fine depth. -/
theorem physicalGoodChildren_current_down (b n h : ℕ) (hb : 3 ≤ b)
    (base : Site (n+3) → Prop) (parent child : Site (n+3))
    (hchild : child ∈ goodChildren b parent (physicalTileGood b base h))
    (hhole : ((physicalChildren b parent).filter fun x => ¬physicalTileGood b base h x).card ≤ 1)
    (k : ℕ) :
    let roots := goodChildren b parent (physicalTileGood b base h)
    let levels (j : ℕ) := positiveTileLevel (physicalTileFrontier b h base roots j)
    let p (j : ℕ) : (levels (j+1)).Vertex → (levels j).Vertex :=
      retainedTileParent (by omega) (physicalTileFrontier b h base roots j) (physicalChildTest b h base j)
    let η := ((2*(n+3) : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1))
    ∃ J : (levels k).Edge → ℝ,
      (levels k).divergence J = descendantWeights (L := fun j => (levels j).Vertex) p
        (fun x : ↥roots => (if x.val = child then 1 else 0) - 1/(roots.card : ℝ)) k ∧
      (levels k).energy J ≤ η^k*((b^(n+3) : ℕ) : ℝ) := by
  classical
  intro roots levels p η
  have hr : ∀ x ∈ roots, physicalTileGood b base h x := fun _ hx => (Finset.mem_filter.mp hx).2
  obtain ⟨J,hJ,hE⟩ := physicalGoodChildren_current b n hb parent (physicalTileGood b base h)
    hhole ⟨child,hchild⟩
  let G := finiteTileGrid roots
  let Q := orientTileCurrent roots (show (tileCurrentLevel roots).Edge → ℝ from J)
  have hfin : G.fintypeEdgeSet = (inferInstance : Fintype G.edgeSet) := Subsingleton.elim _ _
  rw [hfin] at hE
  have hdiv : (positiveTileLevel roots).divergence Q =
      fun x : ↥roots => (if x.val = child then 1 else 0) - 1/(roots.card : ℝ) := by
    refine (orientTileCurrent_divergence roots J).trans ?_
    funext x
    have hx := hJ x
    rw [hfin] at hx
    have hX : (tileCurrentLevel roots).divergence J x = _ := hx
    refine hX.trans ?_
    rw [Fintype.card_coe]
    congr 1
    exact ite_congr (propext (Subtype.ext_iff.trans eq_comm)) (fun _ => rfl) (fun _ => rfl)
  obtain ⟨K,hK,hKE⟩ := physicalTileHierarchy_current b n h hb base roots hr Q k
  refine ⟨K,?_,?_⟩
  · rw [hK,hdiv]
  · have hη : 0 ≤ η := by dsimp [η]; positivity
    have hbound : (positiveTileLevel roots).energy Q ≤ ((b^(n+3) : ℕ) : ℝ) :=
      (orientTileCurrent_energy roots J).le.trans hE
    exact hKE.trans (mul_le_mul_of_nonneg_left hbound (pow_nonneg hη k))

end LorentzMirror.Retention
