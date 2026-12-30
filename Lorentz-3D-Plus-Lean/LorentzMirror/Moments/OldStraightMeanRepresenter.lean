import LorentzMirror.Moments.PhysicalSingleCellGround
import LorentzMirror.Moments.OldStraightFaceBudget
import LorentzMirror.Moments.OldPhysicalGrounding

namespace LorentzMirror.Moments.CutVolume.PhysicalCellMeans

open LorentzMirror.Retention MeasureTheory
open scoped BigOperators Classical unitInterval

/-- The old mean representer is chosen entirely from old data.
Its norm is uniform in the height of the top and it is supported
on the actual certified old straight labels. -/
theorem oldStraightMean_representers (b n h : ℕ) (hb : 3 ≤ b)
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
    (O : V.Orientation ω X.core) (uncut : ∀ e, V.cut e = false) {slope : ℝ}
    (hslope : 0 < slope) (expand : X.Expands slope) :
    let real := physicalTileFrontier b h base {root} h
    let η := ((2*(n+3) : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1))
    let Q : ℝ := 8 * (X.maxMarks : ℝ) + 128 * ((n+3 : ℕ) : ℝ)^2 *
      X.maxMarks * (X.maxMarks + 1 : ℝ)^2 / slope^2
    let radius := (Real.sqrt ((b^(n+3) : ℕ) : ℝ)/(1-Real.sqrt η)+1)^2 * ((10 * Q + 20) / K)
    let edge := oldStraightEdges O mark
    η < 1 → ∃ r : real → edge → ℝ,
      (∀ i, (∑ e, (r i e)^2) ≤ radius) ∧
      ∀ i u, X.mean u i = ∑ e : edge, r i e *
        (V.directed ω X.core O).gradient (DirectedNetwork.zeroExtend u) e.val := by
  classical
  intro real η Q radius edge hη
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have hc : 0 ≤ radius := mul_nonneg (sq_nonneg _) (div_nonneg (by positivity) hK.le)
  have hp (i : real) : ∃ r : edge → ℝ, (∑ e, (r e)^2) ≤ radius ∧
      ∀ u, X.mean u i = ∑ e : edge, r e *
        (V.directed ω X.core O).gradient (DirectedNetwork.zeroExtend u) e.val := by
    apply (V.directed ω X.core O).restricted_gradient_representer edge (X.meanLinear i) hc
    intro u
    have he := physicalSingleCell_mean_charge b n h hb base root ghost axis hroot hface
      X volume K hK shared outer u (V.oldStraightFaceBudget ω mark X.corners X.corners_inside O u uncut)
      hslope expand hη i
    change (X.mean u i)^2 ≤ radius * oldStraightEnergy mark O u
    change (X.mean u i)^2 ≤
      (Real.sqrt ((b^(n+3) : ℕ) : ℝ)/(1-Real.sqrt η)+1)^2 *
        (((10 * Q + 20) / K) * oldStraightEnergy mark O u) at he
    exact he.trans_eq (mul_assoc _ _ _).symm
  choose r hnorm heq using hp
  exact ⟨r,hnorm,heq⟩

/-- The fixed old representers pay the old-cell term of the grounding
transfer for every added cut configuration by
`oldPhysicalMeans_grounding_budget`. Their expected coefficient is
bounded in the actual independent lattice cut law. -/
theorem oldStraightGrounding_fixed_budget (b n h : ℕ) (hb : 3 ≤ b)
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
    (O : V.Orientation ω X.core) (uncut : ∀ e, V.cut e = false) {slope : ℝ}
    (hslope : 0 < slope) (expand : X.Expands slope)
    (line : ∀ i, X.Lines i) (many : ∀ i, 0 < X.markCount i (line i).val (line i).property) :
    let real := physicalTileFrontier b h base {root} h
    let η := ((2*(n+3) : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1))
    let Q : ℝ := 8 * (X.maxMarks : ℝ) + 128 * ((n+3 : ℕ) : ℝ)^2 *
      X.maxMarks * (X.maxMarks + 1 : ℝ)^2 / slope^2
    let radius := (Real.sqrt ((b^(n+3) : ℕ) : ℝ)/(1-Real.sqrt η)+1)^2 * ((10 * Q + 20) / K)
    let edge := oldStraightEdges O mark
    let pick := fun i => (⟨0, Nat.zero_lt_succ _⟩ : Fin (X.markCount i (line i).val (line i).property + 1))
    let bond := fun i => markedLineGroundBond (corner := X.corner i) (line i).val (X.point (line i) (pick i))
    let K₀ : ℝ := 16 * (X.maxMarks : ℝ) + 8 + 128 * ((n+3 : ℕ) : ℝ)^2 * X.maxMarks *
        (X.maxMarks + 1 : ℝ)^2 / slope^2
    η < 1 → ∃ r : real → edge → ℝ,
      (∀ i, (∑ e, (r i e)^2) ≤ radius) ∧
      (∀ i u, X.mean u i = ∑ e : edge, r i e *
        (V.directed ω X.core O).gradient (DirectedNetwork.zeroExtend u) e.val) ∧
      ∀ (rate : I) (_hr : 0 < (rate : ℝ)) (mass : real → ℝ),
        (∫ cuts, groundingBudget rate mass r (fun i => cuts (bond i)) K₀
            ∂latticeCutLaw (n+3) rate) ≤
          (8 * radius + 2 * K₀) * (∑ i, (mass i)^2) / rate := by
  classical
  intro real η Q radius edge pick bond K₀ hη
  obtain ⟨r, hr, hrep⟩ := X.oldStraightMean_representers b n h hb base root ghost axis hroot hface
    volume K hK shared outer O uncut hslope expand hη
  have hR : 0 ≤ radius := mul_nonneg (sq_nonneg _) (div_nonneg (by positivity) hK.le)
  obtain ⟨_, hbudget⟩ := X.actualCellGrounding_firstMark_budget line many (E := edge)
  refine ⟨r, hr, hrep, ?_⟩
  intro rate hrate mass
  simpa only [max_eq_left hR] using hbudget rate hrate mass r K₀ radius hr

end LorentzMirror.Moments.CutVolume.PhysicalCellMeans
