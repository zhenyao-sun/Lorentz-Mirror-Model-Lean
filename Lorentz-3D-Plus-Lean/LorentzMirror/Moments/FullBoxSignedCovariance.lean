import LorentzMirror.Moments.FullBoxCellGeometry
import LorentzMirror.Moments.ReportCovarianceAverage

namespace LorentzMirror.Moments

open CutVolume LorentzMirror.Retention LorentzMirror.Homogenization
  LorentzMirror.Affine.Raw MeasureTheory ProbabilityTheory DirectedNetwork
open scoped Classical BigOperators Matrix ENNReal unitInterval

private theorem energy_eq_zero_of_empty {J T E : Type*} [Fintype E] [IsEmpty J]
    (G : DirectedNetwork J T E) (u : J → ℝ) : G.energy u = 0 := by
  have h : zeroExtend (T := T) u = fun _ => 0 := by
    funext x
    cases x with
    | inl i => exact isEmptyElim i
    | inr t => rfl
  simp [energy,energyPair,h,gradient]

/-- The normalized signed covariance on the exact full-box reports.
Only the numerical single-cell coercivity and branching inequalities
are required; this estimate does not use a probability of bad geometry. -/
theorem normalizedFullBox_signed_covariance
    (n B b top : ℕ) [NeZero B] (hb : 3 ≤ b)
    (anchor : Site (n+3)) (p : ℝ) (rate : I)
    (L K M : ℕ) (slope : ℝ) (hK : K < B) (hs : 2 * ((n+3 : ℕ) : ℝ) < slope)
    (transverse : Fin (n+3) → Fin (n+3)) (hne : ∀ i, transverse i ≠ i)
    (i : Fin (n+3)) {t : ℝ} (ht : 0 < t) :
    let Kface := B^((n+3)-1) - 2 * (K * B^((n+3)-2))
    let η := ((2*(n+3) : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1))
    let A : ℝ := 8 * (L : ℝ) * (L+1) +
      128 * ((n+3 : ℕ) : ℝ)^2 * L * (L+1)^3 / slope^2
    let Q : ℝ := 8 * (L : ℝ) +
      128 * ((n+3 : ℕ) : ℝ)^2 * L * (L+1)^2 / slope^2
    let C : ℝ := (Real.sqrt ((b^(n+3) : ℕ) : ℝ)/(1-Real.sqrt η)+1)^2
    let variance := 2 * (1 + 4 * ((2*(n+3) : ℕ) : ℝ) * A)
    η < 1 → 0 < Kface → 16 * C * (10 * Q + 20) ≤ Kface →
    let sites := cellSites anchor (B*b^top)
    let select := fullBoxMomentCoreRule (B := B) (top := top) anchor (by omega : 0 < b) L K M slope
    (∑ z : PositiveMomentReport sites p select, z.normalizedMass rate *
      ∑ e, |z.heatGradient i t e|^2) ≤
    t⁻¹ * ∑ z : PositiveMomentReport sites p select, z.normalizedMass rate *
      ∑ x, z.graph.incidenceVariance variance (z.displacement i) x * z.graph.groundedHeat t x x := by
  intro face η A Q C variance hη hface hbudget sites select
  apply PositiveMomentReport.normalized_heatCovariance_of_fibres sites p rate select i ht
  intro cut a V ha core S hpos
  let ω := profileEnvironment sites a.1
  let mark := sampleMark a.1
  let base := sampledCellBase sites anchor B L K M slope true (a.1,cut)
  by_cases hroot : physicalTileGood b base top 0
  · let X := CutVolume.momentCellMeans (ω := ω) (mark := mark) anchor (by omega : 0 < b) L K M slope
      hK transverse hne hs (physicalProfile_blank_straight V a ha) hroot
    have hc : X.core = core := by
      symm
      refine (fullBoxMomentCoreRule_observed anchor (by omega : 0 < b) L K M slope cut a).trans ?_
      unfold PhysicalCellMeans.core
      congr 1
      exact (CutVolume.momentCellMeans_corners anchor (by omega : 0 < b) L K M slope
        hK transverse hne hs (physicalProfile_blank_straight V a ha) hroot).symm
    have hexpand : X.Expands slope := CutVolume.momentCellMeans_expands anchor (by omega : 0 < b)
      L K M slope hK transverse hne hs (physicalProfile_blank_straight V a ha) hroot
    have hloss : X.HasFaceLoss (K * B^((n+3)-2)) := CutVolume.momentCellMeans_hasFaceLoss anchor (by omega : 0 < b)
      L K M slope hK transverse hne hs (physicalProfile_blank_straight V a ha) hroot
    have hv : ∀ z ∈ V.sites, ∃ x : Site (n+3), (tileParent b)^[top] x ∈ ({0} : Finset _) ∧
        z ∈ cellSites (scaledCellCorner X.origin B x) B := fun z hz => fullBox_cell_cover anchor z hz
    let sg := V.pathSignsOfHalfSigns ω a.2
    let O := V.orientationFromSigns ω X.core sg
    let ghost : Site (n+3) := fun j => if j = i then 1 else 0
    have hghost : axisStep 0 ghost i := by
      refine ⟨by simp [ghost],fun j hj => ?_⟩
      simp [ghost,hj]
    have hmark : ∀ x : V.sites, x.val ∈ X.core → fairProfileFlags V a x = true := by
      intro x hx
      rw [hc] at hx
      exact fullBoxMomentCoreRule_isMarked anchor (by omega : 0 < b) L K M slope cut _ _ x hx
    have hp' : fairProfileLaw V.sites V.cuts p (unsignedFibre V X.core a) ≠ 0 := by rwa [hc]
    have hslopePos : 0 < slope := (by positivity : 0 ≤ 2 * ((n+3 : ℕ) : ℝ)).trans_lt hs
    have hxL : X.maxMarks = L := rfl
    have hf := physical_unsignedFibre_actualHeatCurrent b n top hb base 0 ghost i hroot hghost a X hv
      (face : ℝ) (by exact_mod_cast hface)
      (fun u v axis _ => by exact_mod_cast X.sharedPorts_of_faceLoss hloss u v axis)
      (fun u v _ => by exact_mod_cast X.outerPorts_of_faceLoss hloss u v.1)
      O hslopePos hexpand p hmark hp' i ht hη (by simpa only [hxL] using hbudget)
    let P (k : Finset (Site (n+3))) : Prop :=
      (∫ u, physicalFairHeatEnergy V k i t u ∂cond (fairProfileLaw V.sites V.cuts p)
         (unsignedFibre V k a : Set _)) ≤
        let G := V.directed ω k (V.orientationFromSigns ω k sg)
        t⁻¹ * ∑ x, G.incidenceVariance variance (V.displacement ω k
          (V.orientationFromSigns ω k sg) i) x * G.groundedHeat t x x
    change P core
    rw [← hc]
    exact hf
  · have hc : core = ∅ := fullBoxMomentCoreRule_badTop anchor (by omega : 0 < b) L K M slope cut a hroot
    have noInterior (ω' : Environment (n+3)) : IsEmpty (V.Interior ω' core) := by
      constructor
      intro x
      have hx := interior_site_mem_core x
      simpa [hc] using hx
    have hzero (u : VolumeFairProfile V) : physicalFairHeatEnergy V core i t u = 0 := by
      unfold physicalFairHeatEnergy
      dsimp only
      haveI := noInterior (profileEnvironment V.sites u.1)
      exact energy_eq_zero_of_empty _ _
    simp_rw [hzero]
    rw [integral_zero]
    have hg : V.fairProfileVarianceTrace (select cut) i t variance a = 0 := by
      unfold fairProfileVarianceTrace
      dsimp only
      change (∑ x : V.Interior ω core, _) = 0
      haveI := noInterior ω
      exact Fintype.sum_empty _
    rw [hg,mul_zero]

end LorentzMirror.Moments
