import LorentzMirror.Escape.Retention.FullBoxWitnessBound
import LorentzMirror.Escape.Retention.SourceWitnessTestsGeometry
import LorentzMirror.Moments.FullBoxWitnessTransfer

namespace LorentzMirror.Retention.ClippedProbeScale

open LorentzMirror.Moments LorentzMirror.Moments.CutVolume LorentzMirror.Moments.CutVolume.RouteSection
open LorentzMirror.Escape.RootLate LorentzMirror.Escape.Coefficient
open Filter MeasureTheory
open scoped Classical Topology ENNReal

noncomputable def sourceTrailMarkQuota (d : ℕ) (p : ℝ) : ℕ :=
  ⌊trailEncounterConstant d*p*(box p:ℝ)⌋₊

/-- On the original finite marked profile the source's checked
retention test is exactly the uncut moment-cell test with the
separate physical trail cap. -/
theorem sourceWitnessCellGood_iff_uncutCellBase (n : ℕ) (p c : ℝ) [NeZero (box p)]
    (sites : Finset (Site (n+3))) (anchor : Site (n+3))
    (z : MarkedSample sites) (x : Site (n+3)) (hp : 0 ≤ p) :
    sourceWitnessCellGood p c ⟨sites,fun _ => false⟩ anchor (extendMarkedProfile sites z) x ↔
      uncutCellBase sites anchor (box p) (lineMarkQuota p) (expansionSliceQuota p)
        (sourceTrailMarkQuota (n+3) p) (c*p*(box p:ℝ)) z x := by
  classical
  let B := box p
  let V : CutVolume (n+3) := ⟨sites,fun _ => false⟩
  let η := extendMarkedProfile sites z
  have hmark : sampleMark z = fun y => (η y).1 := by
    funext y
    by_cases hy : y ∈ sites <;> simp [η,sampleMark,extendMarkedProfile,hy]
  have hω : extendSample sites (fun i => (z i).2) = matchingField η := by
    funext y
    by_cases hy : y ∈ sites <;> simp [η,extendSample,matchingField,extendMarkedProfile,hy]
  have hcorner : tileLower anchor (B:ℤ) x = witnessCellCorner anchor B x := by
    funext i
    simp [tileLower,witnessCellCorner,mul_comm]
  have htests := sourceWitnessCellGood_iff_cellTests (n := n) p c V anchor η x hp
  dsimp only at htests
  rw [htests]
  change (∃ hc : cellSites (witnessCellCorner anchor B x) B ⊆ V.sites, _) ↔ _
  unfold uncutCellBase momentCellBase
  rw [hcorner,hmark,hω]
  apply exists_congr
  intro hc
  have ht (m : ℕ) (trail : LinkedBondTrail (n+3) m) :
        trail.markedTimes η m =
        (Finset.univ.filter fun j : Fin m => (η (trail.state j.succ).1).1 = true) := by
    ext j
    simp [LinkedBondTrail.markedTimes,j.isLt]
  have htriple (q : Site (n+3)) :
      InClippedTriple sites (witnessCellCorner anchor B x) q B ↔
        q ∈ clippedTripleCell sites anchor B x :=
    (mem_witnessClippedTriple_iff sites anchor x q B).symm
  constructor
  · rintro ⟨hline,htrail,hslice,hexpand⟩
    refine ⟨hline,?_,hslice,?_⟩
    · intro m hm trail hinside hstraight
      rw [← ht m trail]
      exact htrail m hm trail (fun t => (htriple _).mp (hinside t)) hstraight
    · intro U S hU hS hhalf
      rw [← witnessMarkedContacts_eq_completeContactBoundary p V _ hc η U S]
      exact hexpand U S hU hS hhalf
  · intro h
    refine ⟨h.lineCap,?_,h.slices,?_⟩
    · intro m hm trail hinside hstraight
      rw [ht m trail]
      exact h.trailCap m hm trail (fun t => (htriple _).mpr (hinside t)) hstraight
    · intro U S hU hS hhalf
      rw [witnessMarkedContacts_eq_completeContactBoundary p V _ hc η U S]
      exact h.expand U S hU hS hhalf

/-- The original-law source witness bound supplies the exact
full-box moment input on finite iid marked profiles. -/
theorem SourceFullBoxWitnessBound.momentInput {n b power : ℕ} {c : ℝ} (hb : 0 < b)
    (w : SourceFullBoxWitnessBound n b c power) :
    ∀ᶠ p : ℝ in 𝓝[>] 0,
      ∀ (anchor : Site (n+3)) (top : ℕ), ∀ [NeZero (box p)],
        LorentzMirror.Moments.FullBoxWitnessBound anchor (box p) b top p (lineMarkQuota p)
          (expansionSliceQuota p) (sourceTrailMarkQuota (n+3) p) (c*p*(box p:ℝ)) (ENNReal.ofReal (p^power)) := by
  filter_upwards [self_mem_nhdsWithin,w] with p hp hw anchor top inst
  change 0 < p at hp
  intro j x hj hx i hi
  let h := j+i
  let m := top-h
  let y := (tileParent b)^[i] x
  have hi' := (Finset.mem_Icc.mp hi).2
  have ht : h+m = top := by dsimp [h,m]; omega
  have hroot : (tileParent b)^[m] y = 0 := by
    unfold y
    rw [← Function.iterate_add_apply,show m+i = top-j by dsimp [m,h]; omega]
    exact hx
  let sites := cellSites anchor (box p*b^top)
  have hsv : rootTileSites b (h+m) (box p) anchor 0 = sites := by
    rw [ht,rootTileSites_eq_cellSites hb (NeZero.pos (box p)) top]
    have hcorner : scaledCellCorner anchor (box p*b^top) (0 : Site (n+3)) = anchor := by
      funext r
      change anchor r + (box p*b^top:ℕ)*0 = anchor r
      ring
    rw [hcorner]
  let μ := LorentzMirror.Escape.Coefficient.markedEnvironmentLaw (n+3) p
  let E := highestBadOnChain (b := b) (top := top)
    (uncutCellBase sites anchor (box p) (lineMarkQuota p) (expansionSliceQuota p)
      (sourceTrailMarkQuota (n+3) p) (c*p*(box p:ℝ))) j x i
  have hmap : μ.map sites.restrict = markedBoxLaw sites p := markedEnvironmentLaw_map_profile p sites
  change markedBoxLaw sites p E ≤ _
  rw [← hmap,Measure.map_apply sites.measurable_restrict MeasurableSet.of_discrete]
  refine (measure_mono ?_).trans (hw h m anchor y 0 hroot)
  intro η hη
  let ζ := extendMarkedProfile sites (sites.restrict η)
  let V : CutVolume (n+3) := ⟨sites,fun _ => false⟩
  have hr : rootInactiveReport sites ζ = rootInactiveReport sites η :=
    rootInactiveReport_congr_box (fun v hv => show ζ v = η v from dite_eq_left hv)
  have hbase : uncutCellBase sites anchor (box p) (lineMarkQuota p) (expansionSliceQuota p)
       (sourceTrailMarkQuota (n+3) p) (c*p*(box p:ℝ)) (sites.restrict η) =
      sourceWitnessCellGood p c V anchor η := by
    funext v
    apply propext
    exact (sourceWitnessCellGood_iff_uncutCellBase n p c sites anchor (sites.restrict η) v hp.le).symm.trans
      (sourceWitnessCellGood_congr_report (V := V) (fun _ => rfl) anchor v hr)
  have he : ¬physicalTileGood b (sourceWitnessCellGood p c V anchor η) (j+i) y ∧
      ∀ r ∈ Finset.Icc 0 (top-j), i < r →
        physicalTileGood b (sourceWitnessCellGood p c V anchor η) (j+r) ((tileParent b)^[r] x) := by
    have hh : sites.restrict η ∈ E := hη
    simp only [E,highestBadOnChain,Set.mem_setOf_eq,hbase] at hh
    simpa only [y] using hh
  simp only [fullBoxHighestBad,hsv,Set.mem_setOf_eq]
  refine ⟨he.1,?_⟩
  intro r hr hrm
  have hun := he.2 (r+i) (Finset.mem_Icc.mpr ⟨by omega,by dsimp [m,h] at hrm; omega⟩) (by omega)
  change physicalTileGood b (sourceWitnessCellGood p c V anchor η) (h+r) ((tileParent b)^[r] y)
  rw [show h+r = j+(r+i) by dsimp [h]; omega,← Function.iterate_add_apply]
  exact hun

/-- The finite-profile moment input with its source constants
chosen uniformly in the observation anchor and top scale. -/
theorem exists_odd_momentFullBoxWitnessBound (n : ℕ) (power : ℕ := 2) :
    ∃ b : ℕ, Odd b ∧ 16*(3^(n+3)+2) ≤ b ∧ 4*(n+3)*(12+30*(n+6)) < b ∧
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ p : ℝ in 𝓝[>] 0,
      ∀ (anchor : Site (n+3)) (top : ℕ), ∀ [NeZero (box p)],
        LorentzMirror.Moments.FullBoxWitnessBound anchor (box p) b top p (lineMarkQuota p)
          (expansionSliceQuota p) (sourceTrailMarkQuota (n+3) p) (c*p*(box p:ℝ)) (ENNReal.ofReal (p^power)) := by
  obtain ⟨b,hodd,hsize,hgap,c,hc,hw⟩ := exists_odd_sourceFullBoxWitnessBound n power
  have hb : 0 < b := (show 0 < 16*(3^(n+3)+2) by positivity).trans_le hsize
  exact ⟨b,hodd,hsize,hgap,c,hc,hw.momentInput hb⟩

end LorentzMirror.Retention.ClippedProbeScale
