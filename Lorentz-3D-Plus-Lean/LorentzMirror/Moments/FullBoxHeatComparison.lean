import LorentzMirror.Moments.FullBoxCellGeometry
import LorentzMirror.Moments.ProjectedHeatAssembly

namespace LorentzMirror.Moments

open CutVolume LorentzMirror.Retention LorentzMirror.Homogenization DirectedNetwork
open scoped Classical BigOperators Matrix

variable {d b top : ℕ}

theorem boxSpectralLinks_tail_ancestor (hb : 0 < b)
    (f : PhysicalCellMeans.boxSpectralLinks (0 : Site d) (b^top)) :
    (tileParent b)^[top] f.val.1 ∈ ({0} : Finset (Site d)) := by
  apply (spectralCells_parent_iff b top hb 0 _).mpr
  simpa only [Pi.zero_apply,zero_mul,Pi.zero_def] using (Finset.mem_product.mp f.property).1

/-- The precise physical link weight of the full comparison grid. On an
exterior link only its real endpoint contributes a depth. -/
noncomputable def fullBoxSpectralWeight (hb : 0 < b) (hs : 3 ≤ b^d) (base : Site d → Prop)
    (f : PhysicalCellMeans.boxSpectralLinks (0 : Site d) (b^top)) : ℝ :=
  let x : FullBottom b top ({0} : Finset (Site d)) := ⟨f.val.1,boxSpectralLinks_tail_ancestor hb f⟩
  let left := sampledProjectionDepth hb hs base x
  let depth := if hy : (tileParent b)^[top] f.val.head ∈ ({0} : Finset (Site d)) then
    max left (sampledProjectionDepth hb hs base ⟨f.val.head,hy⟩)
    else left
  (b : ℝ)^((2*d+1)*depth)

/-- Deterministic coercivity constant in the physical low-mode count. -/
noncomputable def fullBoxCoercivity (d B L Kface : ℕ) (slope : ℝ) : ℝ :=
  let Q : ℝ := 8 * (L : ℝ) + 128 * (d : ℝ)^2 * L * (L+1)^2 / slope^2
  let cmp := 16 * (d : ℝ) * ((10 * Q + 20) / Kface)
  let err := 2 * (8 * (L : ℝ) * (L+1) + 128 * (d : ℝ)^2 * L * (L+1)^3 / slope^2)
  err + (2 * (B : ℝ)^d) * (2 * (d : ℝ)) * cmp

theorem fullBoxCoercivity_pos {d B L Kface : ℕ} (hd : 0 < d) (hB : 0 < B)
    (hK : 0 < Kface) (slope : ℝ) : 0 < fullBoxCoercivity d B L Kface slope := by
  unfold fullBoxCoercivity
  dsimp only
  positivity

/-- Low-mode count of the actual graph of the full-box report, with the
actual pre-deletion comparison links and the specified projection weights. -/
theorem fullBoxReport_lowCount (n B b top R : ℕ) [NeZero B] (hb : 3 ≤ b) (hR : 0 < R)
    (anchor : Site (n+3)) (L K M : ℕ) (slope : ℝ) (hK : K < B)
    (hslope : 2 * ((n+3 : ℕ) : ℝ) < slope)
    (transverse : Fin (n+3) → Fin (n+3)) (hne : ∀ i, transverse i ≠ i)
    (cut : CutSample (cellSites anchor (B*b^top))) :
    let hb₀ : 0 < b := by omega
    let hbranch : 3 ≤ b^(n+3) := hb.trans (by
      simpa using Nat.pow_le_pow_right hb₀ (show 1 ≤ n+3 by omega))
    let Kface := B^((n+3)-1) - 2*(K*B^((n+3)-2))
    let sites := cellSites anchor (B*b^top)
    let V := sampleVolume sites cut
    ∀ (a : FairProfile V.sites V.cuts), validMarkedProfile V a →
      let ω := profileEnvironment sites a.1
      let base := sampledCellBase sites anchor B L K M slope true (a.1,cut)
      let core := fullBoxMomentCoreRule anchor hb₀ L K M slope cut
        (fun x => (a.1 x).1) (observedActiveBits V a)
      let O := V.orientationFromSigns ω core (V.pathSignsOfHalfSigns ω a.2)
      ∀ α > (0 : ℝ), 0 < Kface →
        fullBoxCoercivity (n+3) B L Kface slope * (R : ℝ) ^ (9/4 : ℝ) * α < 1 →
        (lowCount (V.directed ω core O).groundedEigenvalues α : ℝ) ≤
          2 * ((Finset.univ.filter fun f : PhysicalCellMeans.boxSpectralLinks
            (0 : Site (n+3)) (b^top) => (R : ℝ)^(1/4 : ℝ) <
              fullBoxSpectralWeight hb₀ hbranch base f).card : ℝ) +
          ((b^top : ℕ) : ℝ)^(n+3) * (b : ℝ)^(n+3) / (R : ℝ)^3 := by
  intro hb₀ hbranch face sites V a ha ω base core O α hα hface hsmall
  by_cases hroot : physicalTileGood b base top 0
  · let X := V.momentCellMeans (ω := ω) (mark := sampleMark a.1) anchor hb₀ L K M slope
      hK transverse hne hslope (physicalProfile_blank_straight V a ha) hroot
    have hc : X.core = core := by
      symm
      refine (fullBoxMomentCoreRule_observed anchor hb₀ L K M slope cut a).trans ?_
      unfold PhysicalCellMeans.core
      congr 1
      exact (V.momentCellMeans_corners anchor hb₀ L K M slope
        hK transverse hne hslope (physicalProfile_blank_straight V a ha) hroot).symm
    let O' := V.orientationFromSigns ω X.core (V.pathSignsOfHalfSigns ω a.2)
    have hexpand : X.Expands slope := V.momentCellMeans_expands anchor hb₀
      L K M slope hK transverse hne hslope (physicalProfile_blank_straight V a ha) hroot
    have hloss : X.HasFaceLoss (K * B^((n+3)-2)) := V.momentCellMeans_hasFaceLoss anchor hb₀
      L K M slope hK transverse hne hslope (physicalProfile_blank_straight V a ha) hroot
    have hv : ∀ z ∈ V.sites, ∃ x : Site (n+3), (tileParent b)^[top] x ∈ ({0} : Finset _) ∧
        z ∈ cellSites (scaledCellCorner X.origin B x) B := fun z hz => fullBox_cell_cover anchor z hz
    have hchart (x : Site (n+3)) :
        (tileParent b)^[top] x ∈ ({0} : Finset _) ↔ x ∈ spectralCells 0 (b^top) := by
      have he := spectralCells_parent_iff b top hb₀ (0 : Site (n+3)) x
      simpa only [Pi.zero_apply,zero_mul,Pi.zero_def] using he
    have htop (x : Site (n+3)) (hx : x ∈ ({0} : Finset _)) : physicalTileGood b base top x :=
      (Finset.mem_singleton.mp hx).symm ▸ hroot
    have hslopePos : 0 < slope := (by positivity : 0 ≤ 2 * ((n+3 : ℕ) : ℝ)).trans_lt hslope
    have hxL : X.maxMarks = L := rfl
    have hl := PhysicalCellMeans.physicalProjectedBoxLowCount b n top R hb hR base {0} htop 0 hchart X hv
      (face : ℝ) (by exact_mod_cast hface)
      (fun u v axis _ => by exact_mod_cast X.sharedPorts_of_faceLoss hloss u v axis)
      (fun u v _ => by exact_mod_cast X.outerPorts_of_faceLoss hloss u v.1)
      O' hslopePos hexpand hα (by simpa only [fullBoxCoercivity,hxL,Nat.cast_add,Nat.cast_ofNat] using hsmall)
    let count (core' : Finset (Site (n+3))) : ℝ :=
      (lowCount (V.directed ω core'
        (V.orientationFromSigns ω core' (V.pathSignsOfHalfSigns ω a.2))).groundedEigenvalues α : ℝ)
    change count core ≤ _
    rw [← hc]
    change count X.core ≤ _ at hl
    have hp (x : FullBottom b top ({0} : Finset (Site (n+3)))) :
        sampledProjectionDepth hb₀ hbranch base x =
          (retainedProjection hb₀ hbranch base {0} htop x).level := by
      rw [sampledProjectionDepth,dite_eq_left htop]
    simp only [fullBoxSpectralWeight,hp]
    convert hl using 2 <;> rfl
  · have hc : core = ∅ := fullBoxMomentCoreRule_badTop anchor hb₀ L K M slope cut a hroot
    haveI : IsEmpty (V.Interior ω core) := ⟨fun x => by
      have hx := interior_site_mem_core x
      simpa [hc] using hx⟩
    simp [lowCount]
    positivity

end LorentzMirror.Moments
