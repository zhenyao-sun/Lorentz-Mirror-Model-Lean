import LorentzMirror.Escape.Retention.OriginalWitnessReportLocality
import LorentzMirror.Escape.Retention.ActualRootLocalWitnessTests
import LorentzMirror.Escape.Retention.SelectedFirstEntryDefect
import LorentzMirror.Escape.Retention.ActualWitnessNumericalScale
import LorentzMirror.Escape.Retention.HighestBadFairSlice
import LorentzMirror.Escape.Retention.OriginalWitnessFairAveraging
import LorentzMirror.Escape.RootLate.FixedObservationExhaustion

namespace LorentzMirror.Retention.ClippedProbeScale

open Filter MeasureTheory ProbabilityTheory LorentzMirror.Escape.RootLate
open LorentzMirror.Moments LorentzMirror.Moments.CutVolume ClippedUnionExterior
open LorentzMirror.Escape.Coefficient
open scoped Classical ENNReal BigOperators Topology ProbabilityTheory

local instance (p : ℝ) : NeZero (box p) := ⟨by obtain ⟨j,hj⟩ := odd_box p; omega⟩

/-- The physical highest-bad event in an arbitrary original finite
root observation, with the literal source scale cell tests. -/
noncomputable def fullBoxHighestBad (n b h m : ℕ) (p c : ℝ) (origin x root : Site (n+3)) :
    Set (MarkedEnvironment (n+3)) :=
  let width := box p
  let outer := rootTileSites b (h+m) width origin root
  let V : CutVolume (n+3) := ⟨outer,fun _ => false⟩
  {η | let base := sourceWitnessCellGood p c V origin η
       ¬physicalTileGood b base h x ∧
       ∀ r, 0 < r → r ≤ m → physicalTileGood b base (h+r) ((tileParent b)^[r] x)}

/-- The uniform original-law witness bound, including the case
that the original top tile itself is bad. -/
def SourceFullBoxWitnessBound (n b : ℕ) (c : ℝ) (power : ℕ := 2) : Prop :=
  ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ (h m : ℕ) (origin x root : Site (n+3)),
    (tileParent b)^[m] x = root →
    LorentzMirror.Escape.Coefficient.markedEnvironmentLaw (n+3) p (fullBoxHighestBad n b h m p c origin x root) ≤
      (ENNReal.ofReal (p^power))^(2^h)

set_option maxHeartbeats 800000 in
theorem fullBoxWitnessBound_of_strongGap (n b : ℕ) (hb : 3 ≤ b)
    (hgap : 2*(((2*(n+3) : ℕ) : ℝ)*((12+30*((n:ℝ)+6))/(b:ℝ)^(n+1))) < 1)
    (power : ℕ := 2) :
    ∃ c : ℝ, 0 < c ∧ SourceFullBoxWitnessBound n b c power := by
  classical
  obtain ⟨c,hc,hcertMass⟩ := measure_originalWitnessCertificates_eventually n b (power+1) hb
  obtain ⟨κ,hκ,hscale⟩ := actualWitnessNumericalScale_eventually n b hc
  refine ⟨c,hc,?_⟩
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1/2 by norm_num),hcertMass κ hκ,hscale,
      fullLine_spacing_cutoffs_eventually]
    with p hp hmcert hscale hspace h m origin x root hroot
  let width := box p
  let side := width*b^(h+m)
  let lo := scaledCellCorner origin side root
  let outer := cellSites lo side
  let V : CutVolume (n+3) := ⟨outer,fun _ => false⟩
  have hvol : V.sites = rootTileSites b (h+m) width origin root :=
    (rootTileSites_eq_cellSites (by omega) (NeZero.pos width) (h+m) origin root).symm
  let M := leastOddLineMarkCap p
  let loss := leastOddFaceLoss n p
  let expansion := c*(p*(width:ℝ))
  let good (η : MarkedEnvironment (n+3)) := sourceWitnessCellGood p c V origin η
  let bad : Set (MarkedEnvironment (n+3)) := {η | ¬physicalTileGood b (good η) h x ∧
    ∀ r, 0 < r → r ≤ m → physicalTileGood b (good η) (h+r) ((tileParent b)^[r] x)}
  let reports := rootInactiveReport outer '' bad
  let certificate := originalWitnessCertificates p c κ b h x lo origin side
  let event : Set (MarkedProfile outer (n+3)) := extendMarkedProfile outer ⁻¹' certificate
  let ν := LorentzMirror.Escape.Coefficient.markedEnvironmentLaw (n+3) p
  have hbad : fullBoxHighestBad n b h m p c origin x root = bad := by
    have he : rootTileSites b (h+m) width origin root = outer := hvol.symm
    simp only [fullBoxHighestBad,bad,good,he,V,width]
  have hevent : outer.restrict ⁻¹' event ⊆ certificate := by
    intro η hη
    apply originalWitnessCertificates_transfer
      (η := extendMarkedProfile outer (outer.restrict η)) (ξ := η) ?_ ?_ hη
    · intro y hy
      exact dite_eq_left hy
    · intro y hy
      by_cases hy' : y ∈ outer
      · simpa [extendMarkedProfile,hy',Finset.restrict] using hy
      · simp [extendMarkedProfile,hy'] at hy
  obtain ⟨hM,hloss,hcoef,hfaces,hnum⟩ := hscale
  let s := 2^h
  have hs : 0 < s := by positivity
  obtain ⟨k,hpaths,hshort⟩ := hnum s hs
  have hreport : ν (rootInactiveReport outer ⁻¹' reports) ≤ 2*ν (outer.restrict ⁻¹' event) := by
    apply originalWitnessMass_le_twice_of_fairSlices outer p reports event (fun _ => ∅)
    intro u hW J hu Z hpos
    let B := actualFairOrientation u
    let table := readFairReveal outer (fun _ => ∅) u
    let flags := table.1.1
    let known := knownFromFairReveal outer table
    let A := Classical.choice hW
    let η := extendMarkedProfile outer (B.physicalProfile flags known (A,J))
    have hη : rootInactiveReport outer η = table.1 := inactiveOnlyFairCompletion_rootReport outer u A J
    obtain ⟨ξ,hξ,hξr⟩ := hu
    have hbase : good η = good ξ := funext fun y => propext
      (sourceWitnessCellGood_congr_report (fun _ => rfl) origin y (hη.trans hξr.symm))
    have hηbad : ¬physicalTileGood b (good η) h x := by rw [hbase]; exact hξ.1
    have hηgood (r : ℕ) (hr : 0 < r) (hrm : r ≤ m) :
        physicalTileGood b (good η) (h+r) ((tileParent b)^[r] x) := by rw [hbase]; exact hξ.2 r hr hrm
    have hω : matchingField η = B.extendField (B.complete A.val J.val) :=
      extendMarkedProfile_matching outer _
    have hflag (i : ↥outer) : flags i = (η i.val).1 := by
      change flags i = (extendMarkedProfile outer _ i.val).1
      rw [extendMarkedProfile,dite_eq_left i.property]
      rfl
    have hknown : ∀ i v, v ∈ B.portMask i → known i v = none :=
      inactiveOnlyFairReveal_known_active_none outer u
    have hblank : ∀ y, (η y).1 = false → matchingField η y = Matching.straight (n+3) :=
      trimmedPhysicalCompletion_blank B flags known A J
    obtain ⟨w,hwcard,hwbad,hhalf⟩ :=
      highestBad_fairSlice_half B (fun _ => rfl) flags known hW A J η hω hflag hblank hknown
        origin x root b h m M loss hb hvol hroot expansion (c/2) (1/2) hM (by positivity)
        (by norm_num) hcoef hfaces hgap (good η)
        (fun y => sourceWitnessCellGood_implies_rootCellGood p c V origin η y hp.1.le hloss)
        hηbad hηgood p hpos
    have commonReport (P : B.ActiveCompletions flags known) :
        rootInactiveReport outer (extendMarkedProfile outer (B.physicalProfile flags known (P,J))) =
          rootInactiveReport outer η :=
      (inactiveOnlyFairCompletion_rootReport outer u P J).trans hη.symm
    have commonFlags (P : B.ActiveCompletions flags known) (y : Site (n+3)) :
        (extendMarkedProfile outer (B.physicalProfile flags known (P,J)) y).1 = (η y).1 :=
      trimmedFlags_eq_of_rootReport_eq (commonReport P)
        (fun z hz => by simp [extendMarkedProfile,hz])
        (fun z hz => by simp [η,extendMarkedProfile,hz]) y
    obtain ⟨S,hS,plane,tag,hloc⟩ | ⟨S,hS,plane,hsize,hdis,hsites,hquiet⟩ :=
      actualWitnessEligibleSelection p c b h x lo origin side η w hwcard hwbad
    · refine B.inactiveSlice_half_of_failedContactAssignments flags known hW origin width p J hpos
        ∅ (Sigma.fst ⁻¹' event) ?_ ?_
      · simp
      · intro Q _
        let P := (B.physicalContactAssignments flags known hW origin width).symm Q
        let ζ := extendMarkedProfile outer (B.physicalProfile flags known (P,J))
        change extendMarkedProfile outer (B.contactFairProfile flags known hW origin width (Q,J)).1 ∈ certificate
        rw [originalContactFairProfile_first]
        apply mem_originalWitnessCertificates_of_local w S hS plane tag
        exact (LocalWitnessFamily_congr_report (fun _ => rfl) (commonReport P).symm
          (fun y => (commonFlags P y).symm)).mp hloc
    · have hSpos : S.Nonempty := by
        have ha : 0 < localWitnessFraction (n+3)*((2^h:ℕ):ℝ) := by unfold localWitnessFraction; positivity
        exact Finset.card_pos.mp (Nat.cast_pos.mp (ha.trans_le hsize))
      have hSsize : S.card ≤ s := (Finset.card_le_card hS).trans hwcard.le
      let lower (j : S) := clippedTripleLower lo origin width j.val
      let widths (j : S) := clippedTripleWidth lo origin side width j.val
      let positive (_ : S) (_ : Fin (n+3)) := true
      let inside := clippedUnionPhysicalInterior (width := widths) lower positive
      have hins : inside ⊆ (outer : Set _) := triple_union_subset_ambient lo origin side width Subtype.val
      have hcover (y : Site (n+3)) (hy : y ∈ S) :
          (↑(cellSites (scaledCellCorner origin width y) width) : Set _) ⊆ inside := by
        intro z hz
        obtain ⟨v,hv⟩ := triple_central_cell_subset lo origin side width Subtype.val hsites ⟨y,hy⟩ hz
        exact ⟨⟨⟨y,hy⟩,v⟩,hv⟩
      have hdis' : Pairwise fun i j : S => Disjoint (clippedTripleCell outer origin width i.val)
          (clippedTripleCell outer origin width j.val) :=
        fun i j hij => (hdis hij).mono Finset.inter_subset_left Finset.inter_subset_left
      have hs' := hshort (S.card:ℝ) hsize
      simp only [s,Nat.cast_pow,Nat.cast_ofNat] at hs'
      apply hhalf S hS hSpos inside hins hcover k hs' (Sigma.fst ⁻¹' event)
      intro Q P hentry
      obtain ⟨source,first,hfirst⟩ := hentry
      let ζ := extendMarkedProfile outer (B.physicalProfile flags known (P,J))
      have hslice (j : S) :
          quietWitnessSlice p V origin j.val (hsites j) ζ (plane j) :=
        (quietWitnessSlice_congr_report (fun _ => rfl) (commonReport P).symm
          (fun y => (commonFlags P y).symm)).mp (hquiet j)
      have hζ : matchingField ζ = B.extendField (B.complete P.val J.val) :=
        extendMarkedProfile_matching outer _
      have hreal : B.Realizes (matchingField ζ) P.val := hζ.symm ▸ B.complete_realizes P.val J.val
      have hpaths' : 2*κ*(s:ℝ)*(width:ℝ)^(n+2)/(p*(width:ℝ)) ≤ Fintype.card (Fin (k+1)) := by
        simpa only [Fintype.card_fin] using hpaths
      have hbound := selectedFirstEntries_mem_defectWitnessFamily p κ lo origin side s S plane hp.1 hκ
        hs hSsize ζ (trimmedPhysicalCompletion_blank B flags known P J) hspace.1 hspace.2.2.2 hpaths'
      obtain ⟨T,hT,τ,hdef⟩ := hbound hsites hdis' (fun j => (hslice j).1) (fun j => (hslice j).2)
        B P.val hreal source first hfirst
      change extendMarkedProfile outer (B.contactFairProfile flags known hW origin width (Q,J)).1 ∈ certificate
      rw [originalContactFairProfile_first]
      exact mem_originalWitnessCertificates_of_defect w T (hT.trans hS) τ hdef
  rw [hbad]
  have hcMass : ν certificate ≤ ENNReal.ofReal (p^((power+1)*s)) := hmcert h x lo origin side
  have he : 2*ENNReal.ofReal (p^((power+1)*s)) ≤ (ENNReal.ofReal (p^power))^s := by
    have hbase : 0 ≤ p^power := pow_nonneg hp.1.le _
    have h₂ : (2:ℝ≥0∞) = ENNReal.ofReal (2:ℝ) := by norm_num
    rw [← ENNReal.ofReal_pow hbase,← pow_mul,h₂,← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
    apply ENNReal.ofReal_le_ofReal
    rw [show (power+1)*s = power*s+s by ring,pow_add]
    have hp' : p^s ≤ 1/2 := (pow_le_pow_of_le_one hp.1.le (by linarith [hp.2]) (show 1 ≤ s from hs)).trans
      (by simpa using hp.2.le)
    have hp'' := mul_le_mul_of_nonneg_left hp'
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (pow_nonneg hp.1.le (power*s)))
    nlinarith only [hp'']
  calc
    ν bad ≤ ν (rootInactiveReport outer ⁻¹' reports) :=
      measure_mono fun η hη => ⟨η,hη,rfl⟩
    _ ≤ 2*ν (outer.restrict ⁻¹' event) := hreport
    _ ≤ 2*ENNReal.ofReal (p^((power+1)*s)) := by
      gcongr
      exact (measure_mono hevent).trans hcMass
    _ ≤ (ENNReal.ofReal (p^power))^s := he

/-- A common odd branching choice meets the geometric witness
contraction and the two deterministic full-box moment thresholds. -/
theorem exists_odd_sourceFullBoxWitnessBound (n : ℕ) (power : ℕ := 2) :
    ∃ b : ℕ, Odd b ∧ 16*(3^(n+3)+2) ≤ b ∧
      4*(n+3)*(12+30*(n+6)) < b ∧
      ∃ c : ℝ, 0 < c ∧ SourceFullBoxWitnessBound n b c power := by
  let m := 16*(3^(n+3)+2)+4*(n+3)*(12+30*(n+6))
  let b := 2*m+3
  have hb : 3 ≤ b := by dsimp [b]; omega
  have hsmall : 16*(3^(n+3)+2) ≤ b := by dsimp [m,b]; omega
  have hlarge : 4*(n+3)*(12+30*(n+6)) < b := by dsimp [m,b]; omega
  have hbr : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hp' : (b:ℝ)^1 ≤ (b:ℝ)^(n+1) := pow_le_pow_right₀ hbr (by omega)
  have hp : (b:ℝ) ≤ (b:ℝ)^(n+1) := by simpa only [pow_one] using hp'
  have hgap : 2*(((2*(n+3) : ℕ) : ℝ)*((12+30*((n:ℝ)+6))/(b:ℝ)^(n+1))) < 1 := by
    have hpos : 0 < (b:ℝ)^(n+1) := by positivity
    have hh : (4:ℝ)*(n+3)*(12+30*(n+6)) < b := by exact_mod_cast hlarge
    have hg : (4:ℝ)*(n+3)*(12+30*(n+6))/(b:ℝ)^(n+1) < 1 :=
      (div_lt_iff₀ hpos).mpr (by simpa only [one_mul] using hh.trans_le hp)
    convert hg using 1 <;> push_cast <;> ring
  exact ⟨b,⟨m+1,by dsimp [b]; omega⟩,hsmall,hlarge,fullBoxWitnessBound_of_strongGap n b hb hgap power⟩

end LorentzMirror.Retention.ClippedProbeScale
