import LorentzMirror.Affine.UnsignedProjectedTrace
import LorentzMirror.Moments.PhysicalHeatCovariance
import LorentzMirror.Moments.FullBoxCellGeometry

open MeasureTheory ProbabilityTheory
open scoped Classical BigOperators

namespace LorentzMirror.Affine.Raw

open Moments Retention DirectedNetwork
open _root_.LorentzMirror.Moments.CutVolume

noncomputable section

/-- The projection at a physical mark uses the complete-line mean of
its retained elementary cell. -/
def markedCellProjection {d B : ℕ} [NeZero B]
    {V : CutVolume d} {ω : Environment d} {mark : Site d → Bool} {real : Finset (Site d)}
    (X : PhysicalCellMeans V ω mark B real) (cell : V.Interior ω X.core → real) :
    (V.Interior ω X.core → ℝ) →ₗ[ℝ] (V.Interior ω X.core → ℝ) where
  toFun u x := X.mean u (cell x)
  map_add' u v := by
    funext x
    simp [PhysicalCellMeans.mean, Finset.sum_add_distrib, add_div]
  map_smul' a u := by
    funext x
    simp [PhysicalCellMeans.mean, ← Finset.mul_sum, div_eq_mul_inv, mul_assoc]

/-- Retain the actual cell membership in the projection estimate. It
identifies the very same projection for routing and for the signed trace. -/
theorem markedCellProjection_deviation {d B : ℕ} [NeZero B]
    {V : CutVolume d} {ω : Environment d} {mark : Site d → Bool} {real : Finset (Site d)}
    (X : PhysicalCellMeans V ω mark B real) (O : V.Orientation ω X.core)
    {slope : ℝ} (hslope : 0 < slope) (expand : X.Expands slope) :
    ∃ cell : V.Interior ω X.core → real,
      (∀ x, x.val.val ∈ cellSites (X.corner (cell x)) B) ∧
      ∀ u, (∑ x, (u x - markedCellProjection X cell u x)^2) ≤
        (8 * (X.maxMarks : ℝ) * (X.maxMarks+1) +
          128 * (d : ℝ)^2 * X.maxMarks * (X.maxMarks+1)^3 / slope^2) *
          (V.directed ω X.core O).energy u := by
  have hcover (x : Site d) (hx : x ∈ X.corners) (l : CellLine d B)
      (hl : V.CompleteLine ω (X.corners_inside x hx) l) :
      ∃ (i : real) (j : X.Lines i), X.corner i = x ∧ j.val = l := by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨⟨z,hz⟩,⟨l,hl⟩,rfl,rfl⟩
  obtain ⟨cell,loc,hcell⟩ := V.selectCoreMarks_sum_le ω mark X.corner X.corners X.corner_mem
    X.corners_inside (fun i (L : X.Lines i) => L.val) (fun _ j => j.property) hcover
    (fun i L => X.markCount i L.val L.property) (fun i L => X.marks i L.val L.property)
  refine ⟨cell,loc,fun u => (hcell u (X.mean u)).trans ?_⟩
  exact V.actualCellMarkDeviations_energy ω mark X.corner X.corner_injective X.corners X.corner_mem
    X.corners_inside X.corners_disjoint (fun i (L : X.Lines i) => L.val)
    (fun _ _ _ => Subtype.ext) (fun _ L => L.property)
    X.blank (fun i L => X.markCount i L.val L.property) (fun i L => X.marks i L.val L.property)
    X.maxMarks (fun i L => X.count_le i L.val L.property) O u hslope expand

/-- Dimensionless geometric factor in the actual grounded cell mean. -/
def projectedCellFactor (n b : ℕ) : ℝ :=
  let η := ((2*(n+3) : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1))
  (Real.sqrt ((b^(n+3) : ℕ) : ℝ)/(1-Real.sqrt η)+1)^2

/-- The (7) constants used by the physical covariance and cell mean. -/
def projectedCellCosts (d L : ℕ) (slope : ℝ) : ℝ × ℝ :=
  (8 * (L : ℝ) * (L+1) + 128 * (d : ℝ)^2 * L * (L+1)^3 / slope^2,
   8 * (L : ℝ) + 128 * (d : ℝ)^2 * L * (L+1)^2 / slope^2)

/-- A single physical cell projection on an actual positive-mass
unsigned atom gives both its route-compatible deviation estimate and
the first projected affine term. The fixed reference graph is used
only for the unsigned-fibre trace. -/
theorem physical_markedCell_projectedTrace
    (b n h : ℕ) (hb : 3 ≤ b)
    (base : Site (n+3) → Prop) (root ghost : Site (n+3)) (axis : Fin (n+3))
    (hroot : physicalTileGood b base h root) (hface : axisStep root ghost axis)
    {B : ℕ} [NeZero B] {V : CutVolume (n+3)} (a : VolumeFairProfile V)
    {mark : Site (n+3) → Bool}
    (X : PhysicalCellMeans V (profileEnvironment V.sites a.1) mark B
      (physicalTileFrontier b h base {root} h))
    (volume : ∀ z ∈ V.sites, ∃ x : Site (n+3), (tileParent b)^[h] x ∈ ({root} : Finset _) ∧
      z ∈ cellSites (scaledCellCorner X.origin B x) B)
    (K : ℝ) (hK : 0 < K)
    (shared : ∀ (i j : ↥(physicalTileFrontier b h base {root} h)) a,
      j.val = GridLink.head (i.val,(a,true)) → K ≤ (X.sharedPorts i j a).card)
    (outer : ∀ (i : ↥(physicalTileFrontier b h base {root} h)) (v : Port (n+3)),
      (tileParent b)^[h] (GridLink.head (i.val,v)) ∉ ({root} : Finset _) →
      K ≤ (V.completeFacePorts (profileEnvironment V.sites a.1) (X.inside i) v.1).card)
    (O : V.Orientation (profileEnvironment V.sites a.1) X.core)
    {slope : ℝ} (hslope : 0 < slope) (expand : X.Expands slope)
    (p : ℝ) (hcore : ∀ x : V.sites, x.val ∈ X.core → fairProfileFlags V a x = true)
    (hpos : fairProfileLaw V.sites V.cuts p (unsignedFibre V X.core a) ≠ 0)
    (coordinate : Fin (n+3)) :
    let ω := profileEnvironment V.sites a.1
    let μ := cond (fairProfileLaw V.sites V.cuts p) (unsignedFibre V X.core a : Set (VolumeFairProfile V))
    let G := V.directed ω X.core O
    let η := ((2*(n+3) : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1))
    let A := (projectedCellCosts (n+3) X.maxMarks slope).1
    let Q := (projectedCellCosts (n+3) X.maxMarks slope).2
    let H := projectedCellFactor n b * ((10*Q+20)/K)
    let C := 2 * (1 + 4 * ((2*(n+3) : ℕ) : ℝ) * A)
    η < 1 → 16 * projectedCellFactor n b * (10*Q+20) ≤ K →
    ∃ cell : V.Interior ω X.core → physicalTileFrontier b h base {root} h,
      (∀ x, x.val.val ∈ cellSites (X.corner (cell x)) B) ∧
      let P := markedCellProjection X cell
      (∀ t, ∑ x, (t x - P t x)^2 ≤ A * G.energy t) ∧
      (∀ t x, (P t x)^2 ≤ H * G.energy t) ∧
      (∀ w : V.Arrow ω X.core O → ℝ,
        (∫ u, (∑ e, w e * unsignedReferenceSign V X.core a O u e)^2 ∂μ) ≤ C * ∑ e, (w e)^2) ∧
      (∫ u, dualEnergy G (V.reachesGround ω X.core O)
        (unsignedProjectedCharge V X.core a O P p coordinate u) ∂μ) ≤
          C * H * ∑ e, (p * V.displacement ω X.core O coordinate e)^2 := by
  intro ω μ G η A Q H C hη hbudget
  obtain ⟨cell,loc,dev⟩ := markedCellProjection_deviation X O hslope expand
  let P := markedCellProjection X cell
  have hmean (t : V.Interior ω X.core → ℝ) (x : V.Interior ω X.core) :
      (P t x)^2 ≤ H * G.energy t := by
    have hm := X.physicalSingleCell_mean_bound b n h hb base root ghost axis hroot hface
      volume K hK shared outer O t hslope expand hη (cell x)
    simpa only [P, markedCellProjection, LinearMap.coe_mk, AddHom.coe_mk,
      G, H, Q, ω, projectedCellFactor, projectedCellCosts, mul_assoc] using hm
  have hcov := covariance_on_actual_unsigned_fibre b n h hb base root ghost axis hroot hface a X
    volume K hK shared outer O hslope expand p hcore hpos hη hbudget
  have hC : 0 ≤ C := by dsimp [C,A,projectedCellCosts]; positivity
  have hH : 0 ≤ H := by dsimp [H,Q,projectedCellCosts,projectedCellFactor]; positivity
  exact ⟨cell,loc,dev,hmean,hcov,
    unsigned_projected_trace_le V X.core a O P p coordinate C H hC hH hmean hcov⟩

end
end LorentzMirror.Affine.Raw
