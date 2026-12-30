import LorentzMirror.Affine.FullBoxOriginalKineticPair
import LorentzMirror.Homogenization.SignedErgodicity.PhysicalAncestorPair

open MeasureTheory ProbabilityTheory
open scoped Classical BigOperators ENNReal

namespace LorentzMirror.Affine.Raw

open Moments Retention Homogenization
open _root_.LorentzMirror.Moments.CutVolume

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

set_option maxHeartbeats 1600000 in
set_option quotPrecheck false in
/-- Original finite-box same-trajectory count on an arbitrary spatial
region, bounded after averaging over the physical marks and the fair
posterior. The ancestor depth is independent of the full box height. -/
theorem fullBox_integral_ancestorPairs {n B b top : ℕ} [NeZero B]
    (anchor : Site (n+3)) (p slope : ℝ)
    (a : Fin (n+3)) (hb : 3 ≤ b) (L sliceCap M level : ℕ)
    (hlevel : level ≤ top) (hK : sliceCap < B) (hs : 2*((n+3 : ℕ) : ℝ) < slope)
    (hP : 0 < B^((n+3)-1)-2*(sliceCap*B^((n+3)-2)))
    (hη : ((2*(n+3) : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1)) < 1)
    (transverse : Fin (n+3) → Fin (n+3)) (hne : ∀ i, transverse i ≠ i)
    (region cells : Finset (Site (n+3)))
    (hcover : ∀ i x, x ∈ region → x ∈ cellSites (scaledCellCorner anchor B i) B → i ∈ cells)
    (cuts : CutSample (cellSites anchor (B*b^top))) :
    let d := n+3
    let P := B^(d-1)-2*(sliceCap*B^(d-2))
    let V := sampleVolume (cellSites anchor (B*b^top)) cuts
    let keep : RetainedCoreRule V := fullBoxPairCoreRule (B := B) (b := b) (top := top) anchor
      (by omega : 0 < b) L sliceCap M slope cuts
    let D : ℝ := (4*d : ℕ)
    let η := ((2*d : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1))
    let A := 8*(L : ℝ)*(L+1)+128*(d : ℝ)^2*L*(L+1)^3/slope^2
    let F := 8*(L : ℝ)+128*(d : ℝ)^2*L*(L+1)^2/slope^2
    let Q := η^level*(Real.sqrt ((b^d : ℕ) : ℝ)/(1-Real.sqrt η)+1)^2*((10*F+20)/(P : ℝ))
    let Z := D*(B : ℝ)^d*((b : ℝ)^d)^level*(cells.image ((tileParent b)^[level])).card
    (∫ u, profilePairCount V keep region u ∂fairProfileLaw V.sites V.cuts p) ≤
      4*(2*D*region.card+4*(2*D^2*region.card*A+2*Z^2*Q)) := by
  intro d P V keep D η A F Q Z
  have hb₀ : 0 < b := by omega
  let rhs := 4*(2*D*region.card+4*(2*D^2*region.card*A+2*Z^2*Q))
  change _ ≤ rhs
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
    dsimp [rhs,D,A,Z,F,Q,η]
    positivity
  change (∫ u, profilePairCount V keep region u ∂μ) ≤ rhs
  rw [← setIntegral_univ, ← setIntegral_congr_set (ae_eq_univ.mpr hS), ← mul_one (rhs),
    ← ENNReal.toReal_one, ← hM]
  apply integral_goodRetainedPairReports_le V keep region p S (rhs) (by positivity)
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
      have hface : X.HasFaceLoss (sliceCap*B^(d-2)) :=
        CutVolume.momentCellMeans_hasFaceLoss anchor hb₀ L sliceCap M slope
          hK transverse hne hs hblank hgood
      have hexpand := CutVolume.momentCellMeans_expands anchor hb₀ L sliceCap M slope
        hK transverse hne hs hblank hgood
      have hpositive : 0 < (P : ℝ) := by exact_mod_cast hP
      have hbound := physicalAncestor_pair_budget b top base 0 ghost a X s f hf
        level hlevel hb hgood hghost hv (P : ℝ) hpositive
        (fun i j k _ => by exact_mod_cast X.sharedPorts_of_faceLoss hface i j k)
        (fun i v _ => by exact_mod_cast X.outerPorts_of_faceLoss hface i v.1)
        slope (lt_of_le_of_lt (by positivity) hs) hexpand hη region cells
        (fun i x hx hm => hcover i.val x hx hm) p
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
                retained region).card : ℝ)) ≤ rhs
      have hpay : pay (retainedProfileBox V u) core := by
        rw [hchange,hcore]
        dsimp only [pay]
        intro W' hpos
        exact hbound hpos
      intro box flags known C hpos
      let count (z : C.graph.AcyclicAssignments × box.InactiveCompletions flags known) : ℝ :=
        (selectedSamePathPairs V
          (profileEnvironment V.sites (box.compressedFairProfile flags known W z).1) core region).card
      have he : (fun z => profilePairCount V keep region (box.compressedFairProfile flags known W z)) =
          count := funext (profilePairCount_eq_reportCore V keep region u W)
      have hlim : (∑ z, (box.fairJointAtom flags known W p z).toReal * count z) ≤ rhs :=
        hpay W hpos
      exact (congrArg (fun g => ∑ z, (box.fairJointAtom flags known W p z).toReal * g z) he).le.trans hlim
    · have hcore : core = ∅ := by
        rw [hk]
        exact fullBoxMomentCoreRule_badTop anchor (by omega : 0 < b) L sliceCap M slope cuts u hgood
      intro box f known C hpos
      apply le_trans _ hrhs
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
