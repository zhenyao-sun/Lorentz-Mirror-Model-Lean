import LorentzMirror.Affine.KineticRetainedPair
import LorentzMirror.Affine.RetainedPairLocality
import LorentzMirror.Affine.FullBoxReportCore
import LorentzMirror.Moments.FullBoxCellGeometry

open MeasureTheory ProbabilityTheory Set
open scoped Classical BigOperators ENNReal unitInterval

namespace LorentzMirror.Affine.Raw

open Moments Retention ClippedProbeScale Homogenization
open _root_.LorentzMirror.Moments.CutVolume
open _root_.LorentzMirror.Moments.CutVolume.RouteSection

noncomputable section

private theorem selectedSamePathPairs_empty_core {d : ℕ} (V : CutVolume d)
    (ω : Environment d) (region : Finset (Site d)) :
    (selectedSamePathPairs V ω ∅ region).card = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro xy hxy
  have hj := xy.1.property
  obtain ⟨a,ha,_⟩ := (Finset.mem_filter.mp hj).2
  have hl : V.tail ω ∅ xy.1 = .inl a.1 := by simp [CutVolume.tail,ha,CutVolume.endpoint]
  simpa using interior_site_mem_core
    (⟨a.1,⟨xy.1,hl⟩⟩ : V.Interior ω ∅)

/-- The active predicate used in the fair compression is the same
mask that the physical full-box decoder records as Boolean ports. -/
noncomputable def fullBoxPairCoreRule {d B b top : ℕ} [NeZero B] (anchor : Site d)
    (hb : 0 < b) (L K M : ℕ) (h : ℝ) (cuts : CutSample (cellSites anchor (B*b^top))) :
    RetainedCoreRule (sampleVolume (cellSites anchor (B*b^top)) cuts) := by
  classical
  exact fun f a => Affine.fullBoxReportCore (B := B) (b := b) (top := top) anchor hb L K M h cuts
    f (fun x v => decide (a (x.val,v)))

set_option maxHeartbeats 1200000 in
set_option quotPrecheck false in
/-- The kinetic pair estimate on a specified face of the physical
post-cut full box, integrated over its actual unsigned reports. Empty
cores contribute zero; no probability of good retention is needed. -/
theorem fullBox_integral_kineticPairs {n b top : ℕ}
    (anchor center : Site (n+3)) (p : ℝ) [NeZero (box p)]
    (hp : 0 < p) (hp1 : p ≤ 1) (hH : 1 ≤ logDensity p)
    (a : Fin (n+3)) (hb : 3 ≤ b)
    (L sliceCap M K : ℕ) (c : ℝ) (hc : 0 < c)
    (hK : sliceCap < box p) (hs : 2 * ((n+3 : ℕ) : ℝ) < c*(p*(box p : ℝ)))
    (hmarks : (L : ℝ) ≤ 2*(p*(box p : ℝ)))
    (hsmall : 4*(sliceCap*(box p)^(n+1)) ≤ (box p)^(n+2))
    (hη : ((2*(n+3) : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1)) < 1)
    (transverse : Fin (n+3) → Fin (n+3)) (hne : ∀ i, transverse i ≠ i)
    (root : FacePort a (box p) → Site (n+3))
    (hroot : ∀ r, root r ∈ cellSites (scaledCellCorner anchor (box p) center) (box p))
    (cuts : CutSample (cellSites anchor (box p*b^top))) :
    let d := n+3
    let V := sampleVolume (cellSites anchor (box p*b^top)) cuts
    let keep : RetainedCoreRule V := fullBoxPairCoreRule (B := box p) (b := b) (top := top) anchor (by omega : 0 < b)
      L sliceCap M (c*(p*(box p : ℝ))) cuts
    let region := faceInspectionRegion root ((K+1)*(box p/4)+1)
    let η := ((2*d : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1))
    let G := (Real.sqrt ((b^d : ℕ) : ℝ)/(1-Real.sqrt η)+1)^2
    let cA := 8+128*(d : ℝ)^2/c^2
    let cM := 2*G*(10*cA+20)
    let ℓ := kineticFaceFactor d K
    (∫ u, profilePairCount V keep region u ∂fairProfileLaw V.sites V.cuts p) /
        (Fintype.card (FacePort a (box p)) : ℝ)^2 ≤
      (16*ℓ+64*(2*d : ℕ)*cA*ℓ+32*cM*ℓ^2)*(3*(p*(box p : ℝ)))^5*p^2 := by
  intro d V keep region η G cA cM ℓ
  let B := box p
  let slope := c*(p*(B : ℝ))
  let rhs := (16*ℓ+64*(2*d : ℕ)*cA*ℓ+32*cM*ℓ^2)*(3*(p*(B : ℝ)))^5*p^2
  let den : ℝ := (Fintype.card (FacePort a B) : ℝ)^2
  have hden : 0 < den := by
    dsimp only [den]
    rw [card_facePort]
    exact pow_pos (by exact_mod_cast (Nat.pow_pos (NeZero.pos B) : 0 < B^(d-1))) 2
  let μ := fairProfileLaw V.sites V.cuts p
  let : IsProbabilityMeasure μ := ⟨by
    have hh := congrArg (fun ν : Measure (MarkedProfile V.sites d) => ν Set.univ)
      (fairProfileLaw_map_fst V.sites V.cuts p)
    rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.univ, Set.preimage_univ] at hh
    exact hh.trans measure_univ⟩
  let S := (Finset.univ : Finset (RetainedBoxSample V)).filter (validMarkedProfile V)
  have hS : ∀ᵐ u ∂μ, u ∈ (S : Set _) :=
    (V.validMarkedProfile_ae p).mono fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩
  have hM : μ (S : Set _) = 1 := by
    exact (measure_congr (ae_eq_univ.mpr hS : (S : Set _) =ᵐ[μ] Set.univ)).trans measure_univ
  have hrhs : 0 ≤ rhs := by
    dsimp [rhs,cM,cA,G,ℓ,kineticFaceFactor]
    positivity
  apply (div_le_iff₀ hden).mpr
  change (∫ u, profilePairCount V keep region u ∂μ) ≤ rhs * den
  rw [← setIntegral_univ, ← setIntegral_congr_set (ae_eq_univ.mpr hS), ← mul_one (rhs*den),
    ← ENNReal.toReal_one, ← hM]
  apply integral_goodRetainedPairReports_le V keep region p S (rhs*den) (by positivity)
  · intro u hu x hx
    have hu' := (Finset.mem_filter.mp hu).2
    simpa [profileEnvironment,x.property] using hu' x hx
  · intro u hu v hv _
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    intro x hx
    simpa [profileEnvironment,x.property] using hv x hx
  · intro u hu W
    let ω := profileEnvironment V.sites u.1
    let mark := sampleMark u.1
    let base := momentCellBase V ω mark anchor B L sliceCap M slope
    let f := retainedProfileFlags V u
    let s := V.pathSignsOfHalfSigns ω u.2
    let core := retainedProfileCore V keep u
    have hu' := (Finset.mem_filter.mp hu).2
    have hblank := physicalProfile_blank_straight V u hu'
    have hk : core = Affine.fullBoxReportCore (B := B) (b := b) (top := top) anchor
        (by omega : 0 < b) L sliceCap M slope cuts f (observedActiveBits V u) := rfl
    by_cases hgood : physicalTileGood b base top 0
    · let X := CutVolume.momentCellMeans (ω := ω) (mark := mark) anchor (by omega : 0 < b)
        L sliceCap M slope hK transverse hne hs hblank hgood
      have hcore : core = X.core := by
        rw [hk]
        change Affine.fullBoxReportCore (B := B) (b := b) (top := top) anchor
          (by omega : 0 < b) L sliceCap M slope cuts (fun x => (u.1 x).1) (observedActiveBits V u) = _
        rw [Affine.fullBoxReportCore_eq (B := B) (b := b) (top := top) anchor
          (by omega : 0 < b) L sliceCap M slope cuts u]
        unfold PhysicalCellMeans.core
        congr 1
        exact (CutVolume.momentCellMeans_corners anchor (by omega : 0 < b) L sliceCap M slope
          hK transverse hne hs hblank hgood).symm
      have hv (z : Site d) (hz : z ∈ V.sites) :
          ∃ x : Site d, (tileParent b)^[top] x ∈ ({0} : Finset _) ∧
            z ∈ cellSites (scaledCellCorner X.origin B x) B := fullBox_cell_cover anchor z hz
      let ghost : Site d := fun j => if j = a then 1 else 0
      have hghost : axisStep 0 ghost a :=
        ⟨by simp [ghost], fun j hj => by simp [ghost,hj]⟩
      have hf (x : V.sites) : f x = mark x.val := by simp [f,retainedProfileFlags,mark,sampleMark]
      have hslice (i : physicalTileFrontier b top base {0} top) (axis tangent : Fin d)
          (hne : axis ≠ tangent) (line : CellLine d B) (hl : line.axis = tangent) :
          (Finset.univ.filter (fun k : Fin B =>
            ¬ V.CompleteLine ω (X.inside i)
              (CellLine.atOffset axis (Function.update line.base tangent k)))).card ≤ sliceCap := by
        have hlocal : MomentCellGood V ω mark (X.corner i) (X.inside i) L sliceCap M slope :=
          CutVolume.momentCellMeans_localTest anchor (by omega : 0 < b)
          L sliceCap M slope hK transverse (by assumption) hs hblank hgood i
        have hh := hlocal.slices line axis (fun h => hne (h.trans hl))
        simpa [actualCompleteLines,hl] using hh
      have hexpand := CutVolume.momentCellMeans_expands anchor (by omega : 0 < b)
        L sliceCap M slope hK transverse hne hs hblank hgood
      have hrootX (r : FacePort a B) : root r ∈ cellSites (scaledCellCorner X.origin B center) B := hroot r
      have hbound := kineticRetained_pair_budget (n := n) p b top base 0 ghost center a X s f hf
        hp hp1 hH hb hgood hghost hv sliceCap hslice hsmall c hc hexpand hmarks hη K root hrootX
      have hchange : retainedProfileBox V u = V.exposureBoxOrientation ω s := profileBox_is_exposure V u
      let pay (box : BoxOrientation V.sites V.cuts) (retained : Finset (Site d)) : Prop :=
        let known := V.exposureKnown ω retained
        ∀ W : Nonempty (box.ActiveCompletions f known),
          let C := box.physicalCompression f known W
          fairProfileLaw V.sites V.cuts p (Finset.univ.map (box.compressedFairProfile f known W)) ≠ 0 →
          (∑ z : C.graph.AcyclicAssignments × box.InactiveCompletions f known,
            (box.fairJointAtom f known W p z).toReal *
              ((selectedSamePathPairs V
                (profileEnvironment V.sites (box.compressedFairProfile f known W z).1)
                retained region).card : ℝ)) ≤ rhs * den
      have hpay : pay (retainedProfileBox V u) core := by
        rw [hchange,hcore]
        dsimp only [pay]
        intro W' hpos
        exact (div_le_iff₀ hden).mp (hbound hpos)
      intro box flags known C hpos
      let count (z : C.graph.AcyclicAssignments × box.InactiveCompletions flags known) : ℝ :=
        (selectedSamePathPairs V
          (profileEnvironment V.sites (box.compressedFairProfile flags known W z).1) core region).card
      have he : (fun z => profilePairCount V keep region (box.compressedFairProfile flags known W z)) =
          count := funext (profilePairCount_eq_reportCore V keep region u W)
      have hlim : (∑ z, (box.fairJointAtom flags known W p z).toReal * count z) ≤ rhs*den :=
        hpay W hpos
      exact (congrArg (fun g => ∑ z, (box.fairJointAtom flags known W p z).toReal * g z) he).le.trans hlim
    · have hcore : core = ∅ := by
        rw [hk]
        exact fullBoxMomentCoreRule_badTop anchor (by omega : 0 < b) L sliceCap M slope cuts u hgood
      intro box f known C hpos
      apply le_trans _ (mul_nonneg hrhs hden.le)
      apply le_of_eq
      apply Finset.sum_eq_zero
      intro z hz
      rw [profilePairCount_eq_reportCore V keep region u W]
      let ζ := profileEnvironment V.sites ((retainedProfileBox V u).compressedFairProfile
        (retainedProfileFlags V u) (V.exposureKnown ω core) W z).1
      have hzero : (selectedSamePathPairs V ζ core region).card = 0 := by
        rw [hcore, selectedSamePathPairs_empty_core]
      change _ * ((selectedSamePathPairs V ζ core region).card : ℝ) = 0
      rw [hzero,Nat.cast_zero,mul_zero]

end
end LorentzMirror.Affine.Raw
