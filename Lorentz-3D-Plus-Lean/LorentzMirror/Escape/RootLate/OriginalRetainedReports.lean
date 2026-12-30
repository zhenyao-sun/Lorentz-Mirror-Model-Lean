import LorentzMirror.Escape.RootLate.ActualRootCellTests
import LorentzMirror.Escape.RootLate.ActualRootTile

namespace LorentzMirror.Escape.RootLate

open LorentzMirror.Retention LorentzMirror.Escape.Coefficient
open LorentzMirror.Moments LorentzMirror.Moments.CutVolume
open scoped Classical

variable {d width : ℕ} [NeZero width]

/-- The exact retained observation test uses the physical base tests
in the original uncut box and the centre's genuine ancestor chain. -/
def retainedCentreAtLevel (outer : Finset (Site d)) (origin : Site d)
    (b j above M loss : ℕ) (h : ℝ) (η : MarkedEnvironment d) : Prop :=
  let V : CutVolume d := ⟨outer, fun _ => false⟩
  let base := rootCellGood (width := width) V origin η M loss h
  physicalTileGood b base (j+above) 0 ∧
    (fun _ : Fin d => (b : ℤ)^above/2) ∈ physicalTileFrontier b (j+above) base {0} above

/-- Finite list of retained original reports, with no matching or
orientation information added to the report. -/
noncomputable def retainedCentreReports (outer : Finset (Site d)) (origin : Site d)
    (b j above M loss : ℕ) (h : ℝ) : Finset (RootInactiveReport outer) :=
  Finset.univ.filter fun r => ∃ η : MarkedEnvironment d,
    rootInactiveReport outer η = r ∧
      retainedCentreAtLevel (width := width) outer origin b j above M loss h η

theorem retainedCentreAtLevel_congr_report (outer : Finset (Site d)) (origin : Site d)
    (b j above M loss : ℕ) (h : ℝ) {η ξ : MarkedEnvironment d}
    (hr : rootInactiveReport outer η = rootInactiveReport outer ξ) :
    retainedCentreAtLevel (width := width) outer origin b j above M loss h η ↔
      retainedCentreAtLevel (width := width) outer origin b j above M loss h ξ := by
  simp only [retainedCentreAtLevel]
  rw [rootCellGood_congr_report (width := width) (V := ⟨outer, fun _ => false⟩)
    origin M loss h (fun _ => rfl) hr]

theorem mem_retainedCentreReports_iff (outer : Finset (Site d)) (origin : Site d)
    (b j above M loss : ℕ) (h : ℝ) (η : MarkedEnvironment d) :
    rootInactiveReport outer η ∈ retainedCentreReports (width := width) outer origin b j above M loss h ↔
      retainedCentreAtLevel (width := width) outer origin b j above M loss h η := by
  constructor
  · intro hmem
    obtain ⟨ξ, he, hx⟩ := (Finset.mem_filter.mp hmem).2
    exact (retainedCentreAtLevel_congr_report outer origin b j above M loss h he).mp hx
  · intro hη
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,η,rfl,hη⟩

theorem retainedCentreAtLevel_zero_chain (outer : Finset (Site d)) (origin : Site d)
    (b above M loss : ℕ) (hb : 0 < b) (h : ℝ) (η : MarkedEnvironment d)
    (hret : retainedCentreAtLevel (width := width) outer origin b 0 above M loss h η) :
    let base := rootCellGood (width := width) (⟨outer, fun _ => false⟩ : CutVolume d) origin η M loss h
    ∀ j < above, physicalTileGood b base j
      ((tileParent b)^[j] (fun _ : Fin d => (b : ℤ)^above/2)) := by
  intro base j hj
  have ht : physicalTileGood b base above 0 := by simpa only [Nat.zero_add] using hret.1
  have hx := frontier_ancestor (h := above) hb base {0} (above-j) j
    (by simpa only [Nat.sub_add_cancel hj.le, Nat.zero_add] using hret.2)
  have hg := physicalTileFrontier_good hb base {0}
    (fun q hq => Finset.mem_singleton.mp hq ▸ ht)
    (above-j) (Nat.sub_le _ _) _ hx
  rwa [Nat.sub_sub_self hj.le] at hg

/-- The physical marked cuts of the retained elementary cells supply
the mean comparison with its actual mark cap and face losses. -/
theorem exists_physicalMeans_of_rootTests (V : CutVolume d) (origin : Site d)
    {real : Finset (Site d)} (η : MarkedEnvironment d) (M loss : ℕ) (h : ℝ)
    (hM : 1 ≤ M) (hh : 0 < h)
    (htest : ∀ x ∈ real, rootCellGood (width := width) V origin η M loss h x)
    (hblank : ∀ z, (η z).1 = false → matchingField η z = Matching.straight d) :
    ∃ X : PhysicalCellMeans V (matchingField η) (fun z => (η z).1) width real,
      X.origin = origin ∧ (X.maxMarks : ℝ)+1 ≤ M ∧ X.HasFaceLoss loss ∧ X.Expands h := by
  let inside (i : real) : cellSites (scaledCellCorner origin width i.val) width ⊆ V.sites :=
    (htest i.val i.property).choose
  have ht (i : real) := (htest i.val i.property).choose_spec
  let sample : MarkedSample V.sites := V.sites.restrict η
  let X : PhysicalCellMeans V (matchingField η) (fun z => (η z).1) width real :=
    PhysicalCellMeans.ofMarkedCuts origin inside sample (fun _ => rfl) h hh M
      (fun i => (ht i).1) (fun i => (ht i).2.1) (fun i => (ht i).2.2.2) hblank
  refine ⟨X, rfl, ?_, fun i => (ht i).2.2.1, ?_⟩
  · change ((M-1 : ℕ) : ℝ)+1 ≤ M
    exact_mod_cast (Nat.sub_add_cancel hM).le
  · exact X.expands_of_markedCompleteBoundary sample (fun _ => rfl) h (fun i => (ht i).2.2.2)

/-- A strict face-loss bound leaves at least two distinct complete
lines, by taking one port from each of two different axes. The
singleton marked-cut use therefore requires no extra probability
estimate for the line count. -/
theorem rootCellGood_of_faceTests (V : CutVolume d) (origin : Site d)
    (hd : 2 ≤ d) (η : MarkedEnvironment d) (M loss : ℕ) (h : ℝ) (x : Site d)
    (hc : cellSites (scaledCellCorner origin width x) width ⊆ V.sites)
    (hsmall : loss < width^(d-1))
    (cap : ∀ L : CellLine d width,
      (lineMarks (c := scaledCellCorner origin width x) L (fun y => (η y).1)).card ≤ M)
    (faces : ∀ a, (Finset.univ \ V.completeFacePorts (matchingField η) hc a).card ≤ loss)
    (expand : ∀ S : Finset (CellLine d width),
      S ⊆ V.actualCompleteLines _ hc (matchingField η) →
      2*S.card ≤ (V.actualCompleteLines _ hc (matchingField η)).card →
      h*(S.card : ℝ) ≤ (V.markedCompleteContactBoundary _ hc (matchingField η) S
        (V.sites.restrict η)).card) :
    rootCellGood (width := width) V origin η M loss h x := by
  refine ⟨hc, ?_, cap, faces, expand⟩
  have existsPort (a : Fin d) : (V.completeFacePorts (matchingField η) hc a).Nonempty := by
    apply Finset.card_pos.mp
    have he := Finset.card_sdiff_add_card_eq_card
      (Finset.subset_univ (V.completeFacePorts (matchingField η) hc a))
    rw [Finset.card_univ, card_facePort] at he
    have := faces a
    omega
  let a : Fin d := ⟨0, by omega⟩
  let b : Fin d := ⟨1, by omega⟩
  obtain ⟨L,hL⟩ := existsPort a
  obtain ⟨K,hK⟩ := existsPort b
  have hne : L.val ≠ K.val := by
    intro he
    have hh : a = b := L.property.symm.trans ((congrArg CellLine.axis he).trans K.property)
    have hv := congrArg (fun i : Fin d => i.val) hh
    exact (by decide : (0 : ℕ) ≠ 1) hv
  have hsub : ({L.val,K.val} : Finset (CellLine d width)) ⊆
      V.actualCompleteLines _ hc (matchingField η) := by
    intro l hl
    rcases Finset.mem_insert.mp hl with rfl | hl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (V.mem_completeFacePorts _ hc a L).mp hL⟩
    · rw [Finset.mem_singleton.mp hl]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (V.mem_completeFacePorts _ hc b K).mp hK⟩
  simpa only [Finset.card_pair hne] using Finset.card_le_card hsub

end LorentzMirror.Escape.RootLate
