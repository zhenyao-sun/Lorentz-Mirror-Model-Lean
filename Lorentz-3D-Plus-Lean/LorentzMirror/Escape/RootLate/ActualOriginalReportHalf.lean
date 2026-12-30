import LorentzMirror.Escape.RootLate.ActualCentreWitness
import LorentzMirror.Escape.RootLate.ActualRootCompletion
import LorentzMirror.Escape.RootLate.ActualRootCellTests

namespace LorentzMirror.Escape.RootLate

open LorentzMirror.Retention LorentzMirror.Moments LorentzMirror.Moments.CutVolume
open LorentzMirror.Escape.Coefficient
open MeasureTheory ProbabilityTheory
open scoped Classical BigOperators ENNReal

private theorem rootReport_fair_mass {d : ℕ} (outer : Finset (Site d)) (p : ℝ)
    (r : RootInactiveReport outer) :
    fairProfileLaw outer ∅ p
      ((fun u : FairProfile outer ∅ => rootInactiveReport outer (extendMarkedProfile outer u.1)) ⁻¹' {r}) =
      Coefficient.markedEnvironmentLaw d p (rootInactiveReport outer ⁻¹' {r}) := by
  let X : Set (MarkedProfile outer d) :=
    (fun w => rootInactiveReport outer (extendMarkedProfile outer w)) ⁻¹' {r}
  have hX : MeasurableSet X := MeasurableSet.of_discrete
  let read := fun η : MarkedEnvironment d => outer.restrict η
  let signs := (Sigma.fst : FairProfile outer ∅ → MarkedProfile outer d)
  have hs : Measurable signs := Measurable.of_discrete
  have hm : Measurable read := Finset.measurable_restrict _
  have hmap : (Coefficient.markedEnvironmentLaw d p).map read = (fairProfileLaw outer ∅ p).map signs := by
    rw [fairProfileLaw_map_fst]
    exact markedEnvironmentLaw_map_profile p outer
  have hr : rootInactiveReport outer ⁻¹' {r} = read ⁻¹' X := by
    ext η
    change (rootInactiveReport outer η = r ↔ rootInactiveReport outer (extendMarkedProfile outer (read η)) = r)
    rw [rootInactiveReport_congr_box (fun z hz =>
      show extendMarkedProfile outer (read η) z = η z from dite_eq_left hz)]
  change (fairProfileLaw outer ∅ p) (signs ⁻¹' X) = _
  rw [hr, ← Measure.map_apply hs hX, ← Measure.map_apply hm hX, hmap]

/-- A cap proportional to the kinetic elementary width gives the
uniform numerical budget needed by the original-report comparison. -/
theorem centreFace_budget_of_markCap (n b width : ℕ) (M α β p cap : ℝ)
    (hβ : 0 < β) (hcap : M ≤ cap*(p*width)) :
    let gap := ((2*(n+3) : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1))
    let S := (Real.sqrt ((b^(n+3) : ℕ) : ℝ)/(1-Real.sqrt gap)+1)^2
    let C := (4 * max S 1) * (8*(100+1280*((n+3 : ℕ):ℝ)^2/α^2)/β)
    C * (M/(width:ℝ)^(n+2)) ≤ (C*cap)*(p*width)/(width:ℝ)^(n+2) := by
  intro gap S C
  have hC : 0 ≤ C := by
    dsimp only [C]
    exact mul_nonneg (mul_nonneg (by norm_num) ((zero_le_one : (0:ℝ) ≤ 1).trans (le_max_right _ _)))
      (by positivity)
  rw [← mul_div_assoc, mul_assoc C cap]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcap hC) (by positivity)

set_option maxHeartbeats 350000 in
/-- Uniform half-mass on the original report of a retained centre
cell satisfying the literal base-cell tests. The estimate averages
over all fair orientations and all positive inactive slices. -/
theorem centreTile_originalReport_half {n width : ℕ} [NeZero width]
    (b H : ℕ) (hb : 3 ≤ b) (hH : 0 < H)
    (origin : Site (n+3)) (Q : LongRootBox (n+3) width)
    (hcentre : Q.low = scaledCellCorner origin width (fun _ => (b : ℤ)^H/2))
    (hbox : Q.keep = (↑(rootTileSites b H width origin 0) : Set (Site (n+3))))
    (η : MarkedEnvironment (n+3)) (M loss : ℕ) (h α β p κ D : ℝ)
    (hM : 1 ≤ M) (hα : 0 < α) (hβ : 0 < β) (hh : α*(M : ℝ) ≤ h)
    (hw : β*(width : ℝ)^(n+2) ≤ (width^(n+2)-2*loss : ℕ))
    (hp : 0 < p) (hκ : 0 < κ) (hκD : 8*(Fintype.card (Port (n+3)):ℝ)*κ*D ≤ 1) :
    let outer := rootTileSites b H width origin 0
    let V : CutVolume (n+3) := ⟨outer, fun _ => false⟩
    let base := rootCellGood (width := width) V origin η M loss h
    let r := rootInactiveReport outer η
    let μ := Coefficient.markedEnvironmentLaw (n+3) p
    let outside := outer \ gridRegion Q.low Q.sign width
    let gap := ((2*(n+3) : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1))
    let S := (Real.sqrt ((b^(n+3) : ℕ) : ℝ)/(1-Real.sqrt gap)+1)^2
    let L := (4 * max S 1) * ((8*(100+1280*((n+3 : ℕ):ℝ)^2/α^2)/β) * ((M:ℝ)/(width:ℝ)^(n+2)))
    gap < 1 → L ≤ D*(p*width)/(width:ℝ)^(n+2) →
    physicalTileGood b base H 0 →
    (∀ j < H, physicalTileGood b base j ((tileParent b)^[j] (fun _ => (b : ℤ)^H/2))) →
    μ (rootInactiveReport outer ⁻¹' {r}) ≠ 0 →
    (1/2 : ℝ≥0∞) ≤ μ[
      (fun f => outside.restrict (matchingField f)) ⁻¹' (goodRootExteriorReports Q outer p κ : Set _) |
      rootInactiveReport outer ⁻¹' {r}] := by
  intro outer V base r μ outside gap S L hgap hscale hroot hchain hpos
  apply goodExterior_cond_half_of_actualFairSlices Q outer p κ r (fun _ => ∅)
  · rw [rootReport_fair_mass]
    exact hpos
  · intro u hW J hr slice hslice
    let B := actualFairOrientation u
    let table := readFairReveal outer (fun _ => ∅) u
    let flags := table.1.1
    let known := knownFromFairReveal outer table
    let A := Classical.choice hW
    let z := B.physicalProfile flags known (A,J)
    let ξ := extendMarkedProfile outer z
    let mark := fun y => (ξ y).1
    let ω := B.extendField (B.complete A.val J.val)
    have hω : matchingField ξ = ω := (extendMarkedProfile_matching outer z).trans rfl
    have htest : rootInactiveReport outer ξ = r :=
      (inactiveOnlyFairCompletion_rootReport outer u A J).trans hr
    have hcongr : base = rootCellGood (width := width) V origin ξ M loss h :=
      rootCellGood_congr_report V origin M loss h (fun _ => rfl) htest.symm
    let T := physicalTileFrontier b H base {0} H
    have hgood (x : T) : rootCellGood (width := width) V origin ξ M loss h x.val := by
      rw [← hcongr]
      have hg := physicalTileFrontier_good (by omega) base {0}
        (fun y hy => Finset.mem_singleton.mp hy ▸ hroot) H le_rfl x.val x.property
      simpa only [Nat.sub_self, physicalTileGood, goodAt] using hg
    let inside (i : T) : cellSites (scaledCellCorner origin width i.val) width ⊆ V.sites :=
      (hgood i).choose
    have ht (i : T) := (hgood i).choose_spec
    let sample : MarkedSample V.sites := V.sites.restrict ξ
    have hflags (i : ↥V.sites) : flags i = mark i.val := by
      change flags i = (extendMarkedProfile outer z i.val).1
      rw [extendMarkedProfile, dite_eq_left i.property]
      rfl
    have hblank (y : Site (n+3)) (hy : mark y = false) : ω y = Matching.straight (n+3) := by
      by_cases hy' : y ∈ outer
      · change (B.extendField (B.complete A.val J.val)) y = _
        rw [BoxOrientation.extendField, dite_eq_left hy']
        exact (B.physicalProfile_respectsMarks flags known (A,J) ⟨y,hy'⟩).2
          ((hflags ⟨y,hy'⟩).trans hy)
      · simp [ω, BoxOrientation.extendField, hy']
    have hcap (i : T) (a : CellLine (n+3) width) :
        (lineMarks (c := scaledCellCorner origin width i.val) a mark).card ≤ M := (ht i).2.1 a
    have hcount (i : T) : 2 ≤ (V.actualCompleteLines _ (inside i) ω).card := by
      rw [← hω]
      exact (ht i).1
    have hraw (i : T) (U : Finset (CellLine (n+3) width)) :
        U ⊆ V.actualCompleteLines _ (inside i) ω →
        2 * U.card ≤ (V.actualCompleteLines _ (inside i) ω).card →
        h * (U.card : ℝ) ≤ (V.markedCompleteContactBoundary _ (inside i) ω U sample).card := by
      rw [← hω]
      exact (ht i).2.2.2 U
    have hh' : 0 < h := (mul_pos hα (by exact_mod_cast (show 0 < M by omega))).trans_le hh
    have zmark (v : ↥V.sites) : (sample v).1 = mark v.val := rfl
    let X : PhysicalCellMeans V ω mark width T := PhysicalCellMeans.ofMarkedCuts origin inside sample zmark
      h hh' M hcount hcap hraw hblank
    have hLoss : X.HasFaceLoss loss := by
      intro i a
      change (Finset.univ \ V.completeFacePorts ω (inside i) a).card ≤ loss
      rw [← hω]
      exact (ht i).2.2.1 a
    have hm : (X.maxMarks : ℝ)+1 ≤ M := by
      change ((M-1 : ℕ) : ℝ)+1 ≤ M
      have he : M-1+1 = M := Nat.sub_add_cancel hM
      exact_mod_cast he.le
    have hExpand : X.Expands h := by
      apply X.expands_of_markedCompleteBoundary sample zmark
      exact hraw
    have hKnown : ∀ i v, v ∈ B.portMask i → known i v = none :=
      inactiveOnlyFairReveal_known_active_none outer u
    have hVol : V.sites = rootTileSites b H width X.origin 0 := rfl
    have hCentre : Q.low = scaledCellCorner X.origin width (fun _ => (b : ℤ)^H/2) :=
      hcentre
    have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
    let result := @PhysicalCellMeans.centreTile_goodExterior_half n width ‹NeZero width›
      b H hb hH base hroot hchain V B (fun _ => rfl) mark flags known hW A J X hflags
      hKnown hVol loss hLoss M h α β hM' hm hα hβ hh hw hExpand
      p κ D hp hκ Q hbox hCentre hslice hκD hgap hscale
    exact result

end LorentzMirror.Escape.RootLate
