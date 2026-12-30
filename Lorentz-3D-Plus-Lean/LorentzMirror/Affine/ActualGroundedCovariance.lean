import LorentzMirror.Moments.PhysicalSingleCellGround
import LorentzMirror.Moments.CoreMarkSelection
import LorentzMirror.Affine.UnsignedCovariance
import LorentzMirror.Affine.PhysicalIncidence

open MeasureTheory
open scoped Classical BigOperators

namespace LorentzMirror.Affine

open Moments DirectedNetwork Retention
open _root_.LorentzMirror.Moments.CutVolume

section PhysicalProjection

variable {d B : ℕ} [NeZero B] {V : CutVolume d} {ω : Environment d} {mark : Site d → Bool}
    {real : Finset (Site d)} (X : CutVolume.PhysicalCellMeans V ω mark B real)

private noncomputable def projectedMean (cell : V.Interior ω X.core → real) :
    (V.Interior ω X.core → ℝ) →ₗ[ℝ] (V.Interior ω X.core → ℝ) where
  toFun u x := X.mean u (cell x)
  map_add' u t := by
    funext x
    simp [Moments.CutVolume.PhysicalCellMeans.mean, Finset.sum_add_distrib, add_div]
  map_smul' q t := by
    funext x
    simp [Moments.CutVolume.PhysicalCellMeans.mean, ← Finset.mul_sum, div_eq_mul_inv, mul_assoc]

/-- Select the actual cell for each interior mark once, independently
of the potential. Charge all deviations to the same physical energy. -/
theorem physicalProjection_deviation (O : V.Orientation ω X.core) {slope : ℝ}
    (hslope : 0 < slope) (expand : X.Expands slope) :
    ∃ cell : V.Interior ω X.core → real,
      ∀ u, (∑ x, (u x - X.mean u (cell x))^2) ≤
        (8 * (X.maxMarks : ℝ) * (X.maxMarks+1) +
          128 * (d : ℝ)^2 * X.maxMarks * (X.maxMarks+1)^3 / slope^2) *
          (V.directed ω X.core O).energy u := by
  have hcover (x : Site d) (hx : x ∈ X.corners) (l : CellLine d B)
      (hl : V.CompleteLine ω (X.corners_inside x hx) l) :
      ∃ (i : real) (j : X.Lines i), X.corner i = x ∧ j.val = l := by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    let i : real := ⟨z,hz⟩
    exact ⟨i,⟨l,hl⟩,rfl,rfl⟩
  obtain ⟨cell,_,hcell⟩ := V.selectCoreMarks_sum_le ω mark X.corner X.corners X.corner_mem
    X.corners_inside (fun i (L : X.Lines i) => L.val) (fun _ j => j.property) hcover
    (fun i L => X.markCount i L.val L.property) (fun i L => X.marks i L.val L.property)
  refine ⟨cell,fun u => ?_⟩
  have h := hcell u (X.mean u)
  refine h.trans ?_
  have he := V.actualCellMarkDeviations_energy ω mark X.corner X.corner_injective X.corners X.corner_mem
    X.corners_inside X.corners_disjoint (fun i (L : X.Lines i) => L.val)
    (fun _ _ _ => Subtype.ext) (fun _ L => L.property)
    X.blank (fun i L => X.markCount i L.val L.property) (fun i L => X.marks i L.val L.property)
    X.maxMarks (fun i L => X.count_le i L.val L.property) O u hslope expand
  exact he

end PhysicalProjection

/-- The checked ancestor current supplies the small Gram diagonal
for the actual marked complete-line projection. The sole probabilistic
input is the oriented-report split averaged on the unsigned data. -/
theorem covariance_of_actual_grounded_cell_tests
    (b n h : ℕ) (hb : 3 ≤ b)
    (base : Site (n+3) → Prop) (root ghost : Site (n+3)) (axis : Fin (n+3))
    (hroot : physicalTileGood b base h root) (hface : axisStep root ghost axis)
    {B : ℕ} [NeZero B] {V : CutVolume (n+3)} {ω : Environment (n+3)} {mark : Site (n+3) → Bool}
    (X : CutVolume.PhysicalCellMeans V ω mark B (physicalTileFrontier b h base {root} h))
    (volume : ∀ z ∈ V.sites, ∃ x : Site (n+3), (tileParent b)^[h] x ∈ ({root} : Finset _) ∧
      z ∈ cellSites (scaledCellCorner X.origin B x) B)
    (K : ℝ) (hK : 0 < K)
    (shared : ∀ (i j : ↥(physicalTileFrontier b h base {root} h)) a,
      j.val = GridLink.head (i.val,(a,true)) → K ≤ (X.sharedPorts i j a).card)
    (outer : ∀ (i : ↥(physicalTileFrontier b h base {root} h)) (v : Port (n+3)),
      (tileParent b)^[h] (GridLink.head (i.val,v)) ∉ ({root} : Finset _) →
      K ≤ (V.completeFacePorts ω (X.inside i) v.1).card)
    (O : V.Orientation ω X.core) {slope : ℝ} (hslope : 0 < slope) (expand : X.Expands slope)
    {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (sign : Ω → V.Arrow ω X.core O → ℝ)
    (hsign : ∀ a e, (sign a e)^2 = 1) :
    let G := V.directed ω X.core O
    let r (w : V.Arrow ω X.core O → ℝ) (a : Ω) :=
      loadedCharge (incidenceCharge G LinearMap.id) (fun e => w e * sign a e)
    let η := ((2*(n+3) : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1))
    let A : ℝ := 8 * (X.maxMarks : ℝ) * (X.maxMarks+1) +
      128 * ((n+3 : ℕ) : ℝ)^2 * X.maxMarks * (X.maxMarks+1)^3 / slope^2
    let Q : ℝ := 8 * (X.maxMarks : ℝ) +
      128 * ((n+3 : ℕ) : ℝ)^2 * X.maxMarks * (X.maxMarks+1 : ℝ)^2 / slope^2
    let H : ℝ := (Real.sqrt ((b^(n+3) : ℕ) : ℝ)/(1-Real.sqrt η)+1)^2 * ((10 * Q + 20) / K)
    η < 1 → 8 * H ≤ 1/2 →
    (∀ w, (∫ a, (∑ e, w e * sign a e)^2 ∂μ) ≤
      (∑ e, (w e)^2) + ∫ a, dualEnergy G (V.reachesGround ω X.core O) (r w a) ∂μ) →
    ∀ w : V.Arrow ω X.core O → ℝ,
      (∫ a, (∑ e, w e * sign a e)^2 ∂μ) ≤
        2 * (1 + 4 * ((2*(n+3) : ℕ) : ℝ) * A) * ∑ e, (w e)^2 := by
  intro G r η A Q H hη hH hsplit
  obtain ⟨cell,hcell⟩ := physicalProjection_deviation X O hslope expand
  let P := projectedMean X cell
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hH0 : 0 ≤ H := by dsimp [H,Q]; positivity
  have hmean (t : V.Interior ω X.core → ℝ) (x : V.Interior ω X.core) :
      (P t x)^2 ≤ H * G.energy t := by
    have h := X.physicalSingleCell_mean_bound b n h hb base root ghost axis hroot hface
      volume K hK shared outer O t hslope expand hη (cell x)
    change (X.mean t (cell x))^2 ≤ _
    simpa only [H,Q,G,η,mul_assoc] using h
  exact unsigned_covariance_of_projected_split G μ (V.reachesGround ω X.core O) sign hsign
    P A ((2*(n+3) : ℕ) : ℝ) H hA (Nat.cast_nonneg _) hH0 hH
    (Affine.CutVolume.totalDegree_le_ports V ω X.core O) hcell hmean hsplit

end LorentzMirror.Affine
