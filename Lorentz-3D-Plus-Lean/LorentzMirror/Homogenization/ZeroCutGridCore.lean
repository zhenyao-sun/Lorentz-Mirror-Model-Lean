import LorentzMirror.Homogenization.GridCoreStability

open Filter
open scoped Classical

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d B b : ℕ} [NeZero B]

variable (lineCap trailCap incompleteCap expansion : ℝ)
  (mark : Site d → Bool) (ω : Environment d)

def zeroCutMarkedGridBase (q : Site d) : Prop :=
  MarkedCellGood B lineCap trailCap incompleteCap expansion mark
    (markedCellTriple B (gridCellCorner B q)) (gridCellCorner B q) (Nonreturning ω)

/-- The zero-cut core is computed using the infinite frozen paths
and the same complete-line and ancestor tests as the finite boxes. -/
def zeroCutMarkedGridCore (digits : Fin d → ℕ → Fin b) : Set (Site d) :=
  {x | mark x = true ∧
    (∀ j, goodAt (L := fun _ => Site d) (alignedTileChildren digits)
      (zeroCutMarkedGridBase (B := B) lineCap trailCap incompleteCap expansion mark ω) j
      (alignedAncestor digits (gridCellIndex B x) j)) ∧
    completeLineAtSite (B := B) (gridCellCorner B (gridCellIndex B x)) x (Nonreturning ω)}

private theorem zeroCutBase_implies_finite (digits : Fin d → ℕ → Fin b)
    (cut : PhysicalBond d → Bool) (n : ℕ) (q : Site d) :
    zeroCutMarkedGridBase (B := B) lineCap trailCap incompleteCap expansion mark ω q →
    finiteMarkedGridBase (B := B) lineCap trailCap incompleteCap expansion mark ω digits cut n
      (q + tileOrigin digits 0 n) := by
  unfold zeroCutMarkedGridBase finiteMarkedGridBase rootedCorner
  rw [add_sub_cancel_right]
  apply markedCellGood_mono lineCap trailCap incompleteCap expansion mark _
  · rw [Finset.inter_self]
    exact Finset.inter_subset_right
  · exact fun _ => active_of_nonreturning ω (keptBonds_finite _ _)

private theorem zeroCut_completeLine_congr (corner x : Site d) {a c : State d → Prop}
    (h : ∀ y ∈ CutVolume.cellSites corner B, ∀ p, a (y,p) ↔ c (y,p)) :
    completeLineAtSite (B := B) corner x a ↔ completeLineAtSite (B := B) corner x c := by
  constructor
  · rintro ⟨L,k,hx,ha⟩
    exact ⟨L,k,hx,fun j s => (h _ (L.site_mem_cell corner j) _).mp (ha j s)⟩
  · rintro ⟨L,k,hx,hc⟩
    exact ⟨L,k,hx,fun j s => (h _ (L.site_mem_cell corner j) _).mpr (hc j s)⟩

/-- The actual retained core stabilizes along exhausting aligned boxes
with locally vanishing cuts, including boxes cut only at the boundary. -/
theorem zeroCutMarkedGridCore_eventually (hb : 0 < b) (digits : Fin d → ℕ → Fin b)
    (cuts : ℕ → PhysicalBond d → Bool)
    (hex : ∀ x, ∀ᶠ n in atTop, x ∈ digitRootBox B digits n)
    (hcuts : ∀ a, ∀ᶠ n in atTop, cuts n a = false) (x : Site d) :
    ∀ᶠ n in atTop,
      x ∈ finiteMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion mark ω digits (cuts n) n ↔
      x ∈ zeroCutMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion mark ω digits := by
  let boxes := digitRootBox B digits
  let act n := Active ω (keptBonds (boxes n) (cutSet (cuts n)))
  let baseₙ n (q : Site d) :=
    finiteMarkedGridBase (B := B) lineCap trailCap incompleteCap expansion mark ω digits (cuts n) n
      (q + tileOrigin digits 0 n)
  let base := zeroCutMarkedGridBase (B := B) lineCap trailCap incompleteCap expansion mark ω
  have hCell (corner : Site d) : ∀ᶠ n in atTop, ∀ y ∈ CutVolume.cellSites corner B,
      ∀ p, act n (y,p) ↔ Nonreturning ω (y,p) :=
    (eventually_all_finite (CutVolume.cellSites corner B).finite_toSet).mpr fun y _ =>
      eventually_all.mpr fun p => eventually_boxActivity_iff_nonreturning ω (y,p) boxes cuts hex hcuts
  have hLocal (q : Site d) : ∀ᶠ n in atTop, baseₙ n q ↔ base q := by
    let corner := gridCellCorner B q
    have hTriple : ∀ᶠ n in atTop, markedCellTriple B corner ⊆ boxes n :=
      (eventually_all_finite (markedCellTriple B corner).finite_toSet).mpr fun y _ => hex y
    filter_upwards [hCell corner,hTriple] with n hact htriple
    have he := markedCellGood_congr lineCap trailCap incompleteCap expansion mark corner (box₂ := markedCellTriple B corner)
      (by rw [Finset.inter_eq_right.mpr htriple, Finset.inter_self]) hact
    simpa [baseₙ,base,finiteMarkedGridBase,zeroCutMarkedGridBase,rootedCorner,boxes,corner] using he
  let corner := gridCellCorner B (gridCellIndex B x)
  let anc (j : ℕ) := alignedAncestor digits (gridCellIndex B x) j
  let children := alignedTileChildren digits
  have hTests : ∀ᶠ n in atTop,
      (∀ j ≤ n, goodAt (L := fun _ => Site d) children (baseₙ n) j (anc j)) ↔
      ∀ j, goodAt (L := fun _ => Site d) children base j (anc j) := by
    by_cases ht : ∀ j, goodAt (L := fun _ => Site d) children base j (anc j)
    · exact Eventually.of_forall fun n => ⟨fun _ => ht,fun _ j _ =>
        goodAt_mono (L := fun _ => Site d) children
          (zeroCutBase_implies_finite lineCap trailCap incompleteCap expansion mark ω digits (cuts n) n)
          j (anc j) (ht j)⟩
    · push Not at ht
      obtain ⟨j,hj⟩ := ht
      have hs := goodAt_eventually_congr (L := fun _ => Site d) children baseₙ base hLocal j (anc j)
      filter_upwards [eventually_ge_atTop j,hs] with n hn hs
      exact ⟨fun hi => (hj (hs.mp (hi j hn))).elim,fun hi => (hj (hi j)).elim⟩
  filter_upwards [hex x,hTests,hCell corner] with n hn ht hl
  let V : CutVolume d := ⟨boxes n,cuts n⟩
  let baseFinite := finiteMarkedGridBase (B := B)
    lineCap trailCap incompleteCap expansion mark ω digits (cuts n) n
  let corners := rootedRetainedGridCorners (B := B) digits n baseFinite
  change x ∈ V.retainedCore ω mark corners _ ↔ _
  rw [mem_retainedCore_of_uniqueCell V ω mark corners _ corner x
    (rootedRetainedGridCorners_unique digits n baseFinite x),
    rootedRetainedGridCorners_iff hb digits n baseFinite x hn]
  change (mark x = true ∧ (∀ j ≤ n, goodAt (L := fun _ => Site d) children (baseₙ n) j (anc j)) ∧
    completeLineAtSite (B := B) corner x (act n)) ↔ _
  rw [ht,zeroCut_completeLine_congr corner x hl]
  rfl

end LorentzMirror.Homogenization
