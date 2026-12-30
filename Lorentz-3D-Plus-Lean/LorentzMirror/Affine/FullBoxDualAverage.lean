import LorentzMirror.Affine.FullBoxUnsignedDual
import LorentzMirror.Affine.OriginalFibreIntegral
import LorentzMirror.Affine.SourceProjectedTrace

open MeasureTheory ProbabilityTheory Set
open scoped Classical BigOperators ENNReal unitInterval

namespace LorentzMirror.Affine.Raw

open Moments Retention DirectedNetwork Homogenization
open _root_.LorentzMirror.Moments.CutVolume
open _root_.LorentzMirror.Affine.CutVolume

noncomputable section

variable {d : ℕ}

def signedDualPayoff (V : Moments.CutVolume d) (core : Finset (Site d))
    (a : VolumeFairProfile V) (p : ℝ) (axis : Fin d) (depth : ℕ) : ℝ :=
  let ω := profileEnvironment V.sites a.1
  let s := V.pathSignsOfHalfSigns ω a.2
  let O := V.orientationFromSigns ω core s
  dualEnergy (V.directed ω core O) (V.reachesGround ω core O)
    (remaining (V.directed ω core O) (increment V ω core s axis p) depth)

def signedResidualSquare (V : Moments.CutVolume d) (core : Finset (Site d))
    (a : VolumeFairProfile V) (p : ℝ) (axis : Fin d) (depth : ℕ) : ℝ :=
  let ω := profileEnvironment V.sites a.1
  let s := V.pathSignsOfHalfSigns ω a.2
  ∑ x, (remaining (V.directed ω core (V.orientationFromSigns ω core s)) (increment V ω core s axis p) depth x)^2

def signedBoundaryFluxSquare (V : Moments.CutVolume d) (core : Finset (Site d))
    (a : VolumeFairProfile V) (p : ℝ) (axis : Fin d) (depth : ℕ) : ℝ :=
  let ω := profileEnvironment V.sites a.1
  let s := V.pathSignsOfHalfSigns ω a.2
  let G := V.directed ω core (V.orientationFromSigns ω core s)
  let k := increment V ω core s axis p
  ∑ e ∈ G.boundaryEdges, (G.fluxWeight k (trial G k depth) e)^2

def signedFaceFluxSquare {B b top : ℕ} (V : Moments.CutVolume d) (core : Finset (Site d))
    (a : VolumeFairProfile V) (anchor : Site d) (base : Site d → Prop)
    (hb : 0 < b) (hbPow : 3 ≤ b^d) (p : ℝ) (axis : Fin d) (depth : ℕ) (mean : Fin d → ℝ) : ℝ :=
  let ω := profileEnvironment V.sites a.1
  let s := V.pathSignsOfHalfSigns ω a.2
  let O := V.orientationFromSigns ω core s
  let G := V.directed ω core O
  let k := increment V ω core s axis p
  let w := G.fluxWeight k (trial G k depth)
  ∑ j : BoxFaceIndex d (b^top), fullBoxFaceWeight hb hbPow base j *
    (actualGridFlux V ω core O anchor B w (boxFaceIndex d (b^top) j) - (B : ℝ)^(d-1)*mean j.1.1)^2

private theorem unsignedFibre_flags_active (V : Moments.CutVolume d)
    (core : Finset (Site d)) {a u : VolumeFairProfile V}
    (hu : u ∈ unsignedFibre V core a) :
    fairProfileFlags V u = fairProfileFlags V a ∧ observedActiveBits V u = observedActiveBits V a := by
  have hr := (Finset.mem_filter.mp hu).2.2
  exact ⟨congrArg Prod.fst hr,
    (activeBits_eq_iff V u a).mpr (congrArg (fun z => z.2.2) hr)⟩

set_option maxHeartbeats 1100000 in
/-- The unconditional four-term bound at each physical cut table.
The signed averages use the original fair-profile measure. -/
theorem fullBox_signed_dual_average
    (n B b top : ℕ) [NeZero B] (hb : 3 ≤ b)
    (anchor : Site (n+3)) (p : ℝ) (L slice M : ℕ) (slope : ℝ)
    (hSlice : slice < B) (hs : 2*((n+3 : ℕ) : ℝ) < slope)
    (axis : Fin (n+3)) (depth : ℕ) (mean : Fin (n+3) → ℝ)
    (cut : CutSample (cellSites anchor (B*b^top))) :
    let sites := cellSites anchor (B*b^top)
    let V := sampleVolume sites cut
    let select := fullBoxMomentCoreRule (B := B) (b := b) (top := top) anchor (by omega : 0 < b) L slice M slope cut
    let core (a : VolumeFairProfile V) := selectedTraceCore V select a
    let base (a : VolumeFairProfile V) := sampledCellBase sites anchor B L slice M slope true (a.1,cut)
    let face := B^(n+2) - 2*(slice*B^(n+1))
    let η₀ := ((2*(n+3) : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1))
    let A := (projectedCellCosts (n+3) L slope).1
    let Q := (projectedCellCosts (n+3) L slope).2
    let D := (2*(n+3) : ℕ)
    let R := 16*(n+3 : ℝ)*((10*Q+20)/face)
    let μ := fairProfileLaw V.sites V.cuts p
    η₀ < 1 → 0 < face → 16*projectedCellFactor n b*(10*Q+20) ≤ face →
    (∫ a, signedDualPayoff V (core a) a p axis depth ∂μ) ≤
      4 * (A*(∫ a, signedResidualSquare V (core a) a p axis depth ∂μ) +
        sourceTraceMultiplier n B b L slice slope * (∫ a, traceReferenceSquare V select p axis a ∂μ) +
        (2+2*D*A)*(∫ a, signedBoundaryFluxSquare V (core a) a p axis depth ∂μ) +
        R*(∫ a, signedFaceFluxSquare (B := B) (top := top) V (core a) a anchor (base a)
          (by omega : 0 < b) (hb.trans (by simpa using Nat.pow_le_pow_right (by omega : 0 < b) (by omega : 1 ≤ n+3))) p axis depth mean ∂μ)) := by
  intro sites V select core base face η₀ A Q D R μ hη hface hbudget
  have hb₀ : 0 < b := by omega
  have hbPow : 3 ≤ b^(n+3) := hb.trans (by simpa using Nat.pow_le_pow_right hb₀ (by omega : 1 ≤ n+3))
  let dual (a : VolumeFairProfile V) := signedDualPayoff V (core a) a p axis depth
  let res (a : VolumeFairProfile V) := signedResidualSquare V (core a) a p axis depth
  let bdry (a : VolumeFairProfile V) := signedBoundaryFluxSquare V (core a) a p axis depth
  let flux (a : VolumeFairProfile V) :=
    signedFaceFluxSquare (B := B) (top := top) V (core a) a anchor (base a) hb₀ hbPow p axis depth mean
  let ref (a : VolumeFairProfile V) := traceReferenceSquare V select p axis a
  let fibre (a : VolumeFairProfile V) := cond μ (unsignedFibre V (core a) a : Set (VolumeFairProfile V))
  let C := sourceTraceMultiplier n B b L slice slope
  let rhs (a : VolumeFairProfile V) :=
    4*(A*(∫ u, res u ∂fibre a)+C*ref a+(2+2*D*A)*(∫ u, bdry u ∂fibre a)+R*(∫ u, flux u ∂fibre a))
  have hA : 0 ≤ A := by dsimp [A,projectedCellCosts]; positivity
  have hC : 0 ≤ C := by dsimp [C,sourceTraceMultiplier,projectedCellCosts,projectedCellFactor]; positivity
  have hR : 0 ≤ R := by dsimp [R,Q,projectedCellCosts]; positivity
  have hpoint : ∀ᵐ a ∂μ, (∫ u, dual u ∂fibre a) ≤ rhs a := by
    filter_upwards [V.validMarkedProfile_ae p] with a ha
    by_cases hp : μ (unsignedFibre V (core a) a) = 0
    · have href : 0 ≤ ref a := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have he : fibre a = 0 := cond_eq_zero_of_meas_eq_zero hp
      simp only [rhs,he,integral_zero_measure,mul_zero,zero_add,add_zero]
      positivity
    · have hAtom := fullBox_unsigned_dual_atom n B b top hb anchor p L slice M slope hSlice hs axis depth mean
        cut a ha hη (by simpa [face] using hface) (by simpa [face,Q] using hbudget) hp
        (V.orientationFromSigns (profileEnvironment V.sites a.1) (core a)
          (V.pathSignsOfHalfSigns (profileEnvironment V.sites a.1) a.2))
      let S : Set (VolumeFairProfile V) := unsignedFibre V (core a) a
      have same (u : VolumeFairProfile V) (hu : u ∈ S) : core u = core a ∧ base u = base a := by
        obtain ⟨hf,hact⟩ := unsignedFibre_flags_active V (core a) hu
        constructor
        · change select (fairProfileFlags V u) (observedActiveBits V u) = _
          rw [hf,hact]
        · change sampledCellBase sites anchor B L slice M slope true (u.1,cut) = _
          rw [← fullBoxReportBase_eq sites cut anchor L slice M slope u,
            show base a = _ from (fullBoxReportBase_eq sites cut anchor L slice M slope a).symm]
          change fullBoxReportBase V anchor L slice M slope (fairProfileFlags V u) (observedActiveBits V u) =
            fullBoxReportBase V anchor L slice M slope (fairProfileFlags V a) (observedActiveBits V a)
          rw [hf,hact]
      have hS : ∀ᵐ u ∂fibre a, u ∈ S := ae_cond_mem S.toFinite.measurableSet
      have hd : (∫ u, dual u ∂fibre a) = ∫ u, signedDualPayoff V (core a) u p axis depth ∂fibre a := by
        apply integral_congr_ae
        filter_upwards [hS] with u hu
        unfold dual
        rw [(same u hu).1]
      have he₁ : (∫ u, res u ∂fibre a) = ∫ u, signedResidualSquare V (core a) u p axis depth ∂fibre a := by
        apply integral_congr_ae
        filter_upwards [hS] with u hu
        unfold res
        rw [(same u hu).1]
      have he₂ : (∫ u, bdry u ∂fibre a) = ∫ u, signedBoundaryFluxSquare V (core a) u p axis depth ∂fibre a := by
        apply integral_congr_ae
        filter_upwards [hS] with u hu
        unfold bdry
        rw [(same u hu).1]
      have he₃ : (∫ u, flux u ∂fibre a) =
          ∫ u, signedFaceFluxSquare (B := B) (top := top) V (core a) u anchor (base a) hb₀ hbPow p axis depth mean ∂fibre a := by
        apply integral_congr_ae
        filter_upwards [hS] with u hu
        unfold flux
        rw [(same u hu).1,(same u hu).2]
      unfold rhs
      rw [hd,he₁,he₂,he₃]
      dsimp only [BoxDualFibreBound] at hAtom
      simp only [integral_const_mul] at hAtom
      convert hAtom using 1
      all_goals rfl
  have hAvg := integral_mono_ae (μ := μ) Integrable.of_finite Integrable.of_finite hpoint
  have hRes : Integrable (fun a => ∫ u, res u ∂fibre a) μ := Integrable.of_finite
  have hBdry : Integrable (fun a => ∫ u, bdry u ∂fibre a) μ := Integrable.of_finite
  have hFlux : Integrable (fun a => ∫ u, flux u ∂fibre a) μ := Integrable.of_finite
  have hRef : Integrable ref μ := Integrable.of_finite
  unfold rhs at hAvg
  have h1 : Integrable (fun a => A * ∫ u, res u ∂fibre a) μ := hRes.const_mul A
  have h2 : Integrable (fun a => C*ref a) μ := hRef.const_mul C
  have h3 : Integrable (fun a => (2+2*D*A)*∫ u, bdry u ∂fibre a) μ := hBdry.const_mul _
  have h4 : Integrable (fun a => R*∫ u, flux u ∂fibre a) μ := hFlux.const_mul R
  have h12 : Integrable (fun a => A*(∫ u, res u ∂fibre a)+C*ref a) μ := h1.add h2
  have h123 : Integrable (fun a => A*(∫ u, res u ∂fibre a)+C*ref a+
    (2+2*D*A)*(∫ u, bdry u ∂fibre a)) μ := h12.add h3
  rw [integral_const_mul,integral_add h123 h4,integral_add h12 h3,integral_add h1 h2] at hAvg
  simp only [integral_const_mul] at hAvg
  rw [integral_actual_unsignedFibre V select p dual,integral_actual_unsignedFibre V select p res,
    integral_actual_unsignedFibre V select p bdry,integral_actual_unsignedFibre V select p flux] at hAvg
  exact hAvg

end
end LorentzMirror.Affine.Raw
