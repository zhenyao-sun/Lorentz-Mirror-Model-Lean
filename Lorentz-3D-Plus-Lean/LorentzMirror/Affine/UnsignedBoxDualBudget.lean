import LorentzMirror.Affine.UnsignedBoxRoute
import LorentzMirror.Affine.FullBoxFaceObservation

open MeasureTheory ProbabilityTheory
open scoped Classical BigOperators ENNReal

namespace LorentzMirror.Affine.Raw

open Moments Retention DirectedNetwork
open _root_.LorentzMirror.Moments.CutVolume
open _root_.LorentzMirror.Affine.CutVolume

noncomputable section

/-- The full four-term inequality on a positive, good-top physical
unsigned report. One actual cell projection supplies the deviation,
the conditional trace, and the routed centered-face term. -/
theorem unsigned_physical_box_dual_budget
    {n B b top : ℕ} [NeZero B]
    (hb : 3 ≤ b) (base : Site (n+3) → Prop) (hgood : physicalTileGood b base top 0)
    (ghost : Site (n+3)) (normal : Fin (n+3)) (hghost : axisStep 0 ghost normal)
    {V : Moments.CutVolume (n+3)} (a : VolumeFairProfile V) {mark : Site (n+3) → Bool}
    (X : V.PhysicalCellMeans (profileEnvironment V.sites a.1) mark B
      (physicalTileFrontier b top base {0} top))
    (hbox : V.sites = cellSites X.origin (B*b^top))
    (volume : ∀ z ∈ V.sites, ∃ x : Site (n+3), (tileParent b)^[top] x ∈ ({0} : Finset (Site (n+3))) ∧
      z ∈ cellSites (scaledCellCorner X.origin B x) B)
    (minPorts : ℝ) (hPorts : 0 < minPorts)
    (shared : ∀ (i j : ↥(physicalTileFrontier b top base ({0} : Finset _) top)) a,
      j.val = GridLink.head (i.val,(a,true)) → minPorts ≤ (X.sharedPorts i j a).card)
    (outer : ∀ (i : ↥(physicalTileFrontier b top base ({0} : Finset _) top)) (v : Port (n+3)),
      (tileParent b)^[top] (GridLink.head (i.val,v)) ∉ ({0} : Finset _) →
      minPorts ≤ (V.completeFacePorts (profileEnvironment V.sites a.1) (X.inside i) v.1).card)
    (O₀ : V.Orientation (profileEnvironment V.sites a.1) X.core)
    {h : ℝ} (hh : 0 < h) (expand : X.Expands h)
    (p : ℝ) (axis : Fin (n+3)) (depth : ℕ) (mean : Fin (n+3) → ℝ)
    (hcore : ∀ x : V.sites, x.val ∈ X.core → fairProfileFlags V a x = true)
    (hpos : fairProfileLaw V.sites V.cuts p (unsignedFibre V X.core a) ≠ 0)
    (hη : ((2*(n+3) : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1)) < 1)
    (hbudget : 16*projectedCellFactor n b*(10*(projectedCellCosts (n+3) X.maxMarks h).2+20) ≤ minPorts) :
    let ω₀ := profileEnvironment V.sites a.1
    let U := unsignedFibre V X.core a
    let ν := cond (fairProfileLaw V.sites V.cuts p) (U : Set (VolumeFairProfile V))
    let G := V.directed ω₀ X.core O₀
    let η (u : VolumeFairProfile V) := profileEnvironment V.sites u.1
    let s (u : VolumeFairProfile V) := V.pathSignsOfHalfSigns (η u) u.2
    let O (u : VolumeFairProfile V) := V.orientationFromSigns (η u) X.core (s u)
    let N (u : VolumeFairProfile V) := V.directed (η u) X.core (O u)
    let k (u : VolumeFairProfile V) := increment V (η u) X.core (s u) axis p
    let r (u : VolumeFairProfile V) := remaining (N u) (k u) depth
    let w (u : VolumeFairProfile V) := (N u).fluxWeight (k u) (trial (N u) (k u) depth)
    let A := (projectedCellCosts (n+3) X.maxMarks h).1
    let Q := (projectedCellCosts (n+3) X.maxMarks h).2
    let D := (2*(n+3) : ℕ)
    let C := 2*(1+4*D*A)
    let M := projectedCellFactor n b*((10*Q+20)/minPorts)
    let W (j : BoxFaceIndex (n+3) (b^top)) := fullBoxFaceWeight (by omega : 0 < b)
      (hb.trans (by simpa using Nat.pow_le_pow_right (by omega : 0 < b) (by omega : 1 ≤ n+3))) base j
    let F (u : VolumeFairProfile V) :=
      (16*(n+3 : ℝ)*((10*Q+20)/minPorts)) *
        ∑ j, W j *
          (actualGridFlux V (η u) X.core (O u) X.origin B (w u) (boxFaceIndex (n+3) (b^top) j) -
            (B : ℝ)^(n+2)*mean j.1.1)^2
    (∫ u, dualEnergy (N u) (V.reachesGround (η u) X.core (O u)) (r u) ∂ν) ≤
      4 * (A * (∫ u, ∑ x, (r u x)^2 ∂ν) +
        C * M * (∑ e : V.Arrow ω₀ X.core O₀, (p * V.displacement ω₀ X.core O₀ axis e)^2) +
        (2 + 2 * D * A) * (∫ u, ∑ e ∈ (N u).boundaryEdges, (w u e)^2 ∂ν) +
        ∫ u, F u ∂ν) := by
  intro ω₀ U ν G η s O N k r w A Q D C M W F
  letI : NeZero (b^top) := ⟨(Nat.pow_pos (by omega : 0 < b)).ne'⟩
  have hall (x : Site (n+3)) (hx : x ∈ ({0} : Finset (Site (n+3)))) :
      physicalTileGood b base top x := (Finset.mem_singleton.mp hx).symm ▸ hgood
  obtain ⟨cell,hmem,hdev,hmean,hcov,_⟩ := physical_markedCell_projectedTrace b n top hb base 0 ghost normal
    hgood hghost a X volume minPorts hPorts shared outer O₀ hh expand p hcore hpos axis hη hbudget
  have hA : 0 ≤ A := by dsimp [A,projectedCellCosts]; positivity
  have hM : 0 ≤ M := by dsimp [M,Q,projectedCellCosts,projectedCellFactor]; positivity
  have hC : 0 ≤ C := by dsimp [C,D]; positivity
  have hF (u) : 0 ≤ F u := by dsimp [F,W,fullBoxFaceWeight,Q,projectedCellCosts]; positivity
  refine unsigned_physical_trial_dual_budget V X.core a O₀ (markedCellProjection X cell) p axis depth
    A C M hA hC hM hdev hmean hcov F hF ?_
  intro u hu H t
  have hR := markedCellProjection_route_le hb base {0} hall (fullBox_cellIndex_iff b top (by omega))
    X hbox volume minPorts hPorts shared outer H cell hmem O₀ (O u) hh expand (w u) mean t
  change (∑ e ∈ (N u).regularEdges, w u e *
      (zeroExtend (markedCellProjection X cell (t ∘ H.interiorEquiv) ∘ H.interiorEquiv.symm) ((N u).tail e) -
        zeroExtend (markedCellProjection X cell (t ∘ H.interiorEquiv) ∘ H.interiorEquiv.symm) ((N u).head e)))^2 ≤
    F u * (N u).energy t
  dsimp only at hR
  refine hR.trans_eq ?_
  apply congrArg (· * (N u).energy t)
  dsimp only [F,Q,projectedCellCosts]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have hEq := fullBoxFaceWeight_eq_level (by omega : 0 < b)
    (hb.trans (by simpa using Nat.pow_le_pow_right (by omega : 0 < b) (by omega : 1 ≤ n+3)))
    base hall j
  simp only [boxFaceLinkEquiv_val]
  exact congrArg (· * _) hEq.symm

end
end LorentzMirror.Affine.Raw
