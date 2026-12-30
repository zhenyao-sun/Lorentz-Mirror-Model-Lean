import LorentzMirror.Affine.UnsignedBoxDualBudget
import LorentzMirror.Affine.FullBoxProjectedTrace

open MeasureTheory ProbabilityTheory
open scoped Classical BigOperators ENNReal unitInterval

namespace LorentzMirror.Affine.Raw

open Moments Retention DirectedNetwork Homogenization
open _root_.LorentzMirror.Moments.CutVolume
open _root_.LorentzMirror.Affine.CutVolume

noncomputable section

private theorem fullBoxEmptyInterior_dual {d : ℕ} (V : Moments.CutVolume d) (ω : Environment d)
    (core : Finset (Site d)) (hc : core = ∅) (O : V.Orientation ω core)
    (r : V.Interior ω core → ℝ) :
    dualEnergy (V.directed ω core O) (V.reachesGround ω core O) r = 0 := by
  have hempty : IsEmpty (V.Interior ω core) :=
    ⟨fun x => by simpa [hc] using interior_site_mem_core x⟩
  let G := V.directed ω core O
  have hz (u : V.Interior ω core → ℝ) (i : V.Interior ω core ⊕ V.Terminal) :
      zeroExtend u i = 0 := by
    cases i with
    | inl a => exact hempty.false a |>.elim
    | inr => rfl
  unfold dualEnergy energy energyPair gradient
  simp only [hz,sub_self,mul_zero,Finset.sum_const_zero]

/-- The exact four-term bound on a finite physical report. -/
def BoxDualFibreBound {n B b top : ℕ} [NeZero B] (hb₀ : 0 < b) (hbPow : 3 ≤ b^(n+3))
    (V : Moments.CutVolume (n+3)) (a : VolumeFairProfile V)
    (core : Finset (Site (n+3))) (base : Site (n+3) → Prop) (anchor : Site (n+3))
    (p : ℝ) (axis : Fin (n+3)) (depth : ℕ) (mean : Fin (n+3) → ℝ)
    (A Q H C : ℝ) (face : ℕ) : Prop :=
    let ω₀ := profileEnvironment V.sites a.1
    let D := (2*(n+3) : ℕ)
    ∀ R : V.Orientation ω₀ core,
    let ν := cond (fairProfileLaw V.sites V.cuts p) (unsignedFibre V core a : Set (VolumeFairProfile V))
    let η (u : VolumeFairProfile V) := profileEnvironment V.sites u.1
    let s (u : VolumeFairProfile V) := V.pathSignsOfHalfSigns (η u) u.2
    let O (u : VolumeFairProfile V) := V.orientationFromSigns (η u) core (s u)
    let G (u : VolumeFairProfile V) := V.directed (η u) core (O u)
    let k (u : VolumeFairProfile V) := increment V (η u) core (s u) axis p
    let r (u : VolumeFairProfile V) := remaining (G u) (k u) depth
    let w (u : VolumeFairProfile V) := (G u).fluxWeight (k u) (trial (G u) (k u) depth)
    let W (j : BoxFaceIndex (n+3) (b^top)) := fullBoxFaceWeight hb₀ hbPow base j
    let F (u : VolumeFairProfile V) := (16*(n+3 : ℝ)*((10*Q+20)/face)) *
      ∑ j, W j *
        (actualGridFlux V (η u) core (O u) anchor B (w u) (boxFaceIndex (n+3) (b^top) j) -
          (B : ℝ)^(n+2)*mean j.1.1)^2
    (∫ u, dualEnergy (G u) (V.reachesGround (η u) core (O u)) (r u) ∂ν) ≤
      4 * (A*(∫ u, ∑ x, (r u x)^2 ∂ν) +
        C*H*(∑ e : V.Arrow ω₀ core R, (p * V.displacement ω₀ core R axis e)^2) +
        (2+2*D*A)*(∫ u, ∑ e ∈ (G u).boundaryEdges, (w u e)^2 ∂ν) +
        ∫ u, F u ∂ν)

set_option maxHeartbeats 1200000 in
/-- Four-term estimate on the actual full-box core of a genuine
positive unsigned report. The bad-top core contributes zero dual
energy. Every weight is the post-cut hierarchy weight of the report. -/
theorem fullBox_unsigned_dual_atom
    (n B b top : ℕ) [NeZero B] (hb : 3 ≤ b)
    (anchor : Site (n+3)) (p : ℝ) (L slice M : ℕ) (slope : ℝ)
    (hSlice : slice < B) (hs : 2*((n+3 : ℕ) : ℝ) < slope)
    (axis : Fin (n+3)) (depth : ℕ) (mean : Fin (n+3) → ℝ)
    (cut : CutSample (cellSites anchor (B*b^top)))
    (a : VolumeFairProfile (sampleVolume (cellSites anchor (B*b^top)) cut))
    (ha : RealizedBlank (sampleVolume (cellSites anchor (B*b^top)) cut) a) :
    let V := sampleVolume (cellSites anchor (B*b^top)) cut
    let core := fullBoxMomentCoreRule (B := B) (b := b) (top := top) anchor (by omega : 0 < b) L slice M slope cut
      (fairProfileFlags V a) (observedActiveBits V a)
    let ω₀ := profileEnvironment V.sites a.1
    let base := sampledCellBase V.sites anchor B L slice M slope true (a.1,cut)
    let face := B^((n+3)-1) - 2*(slice*B^((n+3)-2))
    let η₀ := ((2*(n+3) : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1))
    let A := (projectedCellCosts (n+3) L slope).1
    let Q := (projectedCellCosts (n+3) L slope).2
    let H := projectedCellFactor n b*((10*Q+20)/face)
    let D := (2*(n+3) : ℕ)
    let C := 2*(1+4*D*A)
    η₀ < 1 → 0 < face → 16*projectedCellFactor n b*(10*Q+20) ≤ face →
    fairProfileLaw V.sites V.cuts p (unsignedFibre V core a) ≠ 0 →
    BoxDualFibreBound (B := B) (top := top) (by omega : 0 < b)
      (hb.trans (by simpa using Nat.pow_le_pow_right (by omega : 0 < b) (by omega : 1 ≤ n+3)))
      V a core base anchor p axis depth mean A Q H C face := by
  intro V core ω₀ base face η₀ A Q H D C hη₀ hface hbudget hpos
  have hb₀ : 0 < b := by omega
  have hbPow : 3 ≤ b^(n+3) := hb.trans (by simpa using Nat.pow_le_pow_right hb₀ (by omega : 1 ≤ n+3))
  let goal (core : Finset (Site (n+3))) :=
    BoxDualFibreBound (B := B) (top := top) hb₀ hbPow V a core base anchor p axis depth mean A Q H C face
  change goal core
  by_cases hroot : physicalTileGood b base top 0
  · let transverse := transverseAxis (by omega : 2 ≤ n+3)
    have hne := transverseAxis_ne (by omega : 2 ≤ n+3)
    let X := momentCellMeans (ω := ω₀) (mark := sampleMark a.1) anchor hb₀ L slice M slope
      hSlice transverse hne hs (physicalProfile_blank_straight V a ha) hroot
    have hc : X.core = core := by
      symm
      refine (fullBoxMomentCoreRule_observed anchor hb₀ L slice M slope cut a).trans ?_
      unfold PhysicalCellMeans.core
      congr 1
      exact (momentCellMeans_corners anchor hb₀ L slice M slope hSlice transverse hne hs
        (physicalProfile_blank_straight V a ha) hroot).symm
    have hLoc : X.HasFaceLoss (slice * B^((n+3)-2)) :=
      momentCellMeans_hasFaceLoss anchor hb₀ L slice M slope hSlice transverse hne hs
        (physicalProfile_blank_straight V a ha) hroot
    have hExp : X.Expands slope :=
      momentCellMeans_expands anchor hb₀ L slice M slope hSlice transverse hne hs
        (physicalProfile_blank_straight V a ha) hroot
    have hcore : ∀ x : V.sites, x.val ∈ core → fairProfileFlags V a x = true :=
      fun x hx => fullBoxMomentCoreRule_isMarked anchor hb₀ L slice M slope cut _ _ x hx
    have hp' : fairProfileLaw V.sites V.cuts p (unsignedFibre V X.core a) ≠ 0 := by rwa [hc]
    have hcore' (x : V.sites) (hx : x.val ∈ X.core) := hcore x (hc ▸ hx)
    let ghost : Site (n+3) := fun j => if j = axis then 1 else 0
    have hghost : axisStep 0 ghost axis := by
      refine ⟨by simp [ghost],fun j hj => ?_⟩
      simp [ghost,hj]
    have hgoal : goal X.core := by
      intro R
      exact unsigned_physical_box_dual_budget hb base hroot ghost axis hghost a X rfl
        (fun _ hz => fullBox_cell_cover anchor _ hz) face (by exact_mod_cast hface)
        (fun i j a _ => by exact_mod_cast X.sharedPorts_of_faceLoss hLoc i j a)
        (fun i v _ => by exact_mod_cast X.outerPorts_of_faceLoss hLoc i v.1)
        R (by linarith) hExp p axis depth mean hcore' hp' hη₀ hbudget
    exact Eq.mp (congrArg goal hc) hgoal
  · have hc : core = ∅ := fullBoxMomentCoreRule_badTop anchor hb₀ L slice M slope cut a hroot
    intro R ν η s O G k r w W F
    have hz (u : VolumeFairProfile V) : dualEnergy (G u) (V.reachesGround (η u) core (O u)) (r u) = 0 :=
      fullBoxEmptyInterior_dual V (η u) core hc (O u) (r u)
    simp_rw [hz,integral_zero]
    have h₁ : 0 ≤ (∫ u, ∑ x, (r u x)^2 ∂ν) := integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h₂ : 0 ≤ (∫ u, ∑ e ∈ (G u).boundaryEdges, (w u e)^2 ∂ν) :=
      integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h₃ : 0 ≤ ∫ u, F u ∂ν := integral_nonneg fun u => by dsimp [F,W,Q,fullBoxFaceWeight,projectedCellCosts]; positivity
    dsimp only [A,H,C,Q,projectedCellCosts,projectedCellFactor]
    positivity

end
end LorentzMirror.Affine.Raw
