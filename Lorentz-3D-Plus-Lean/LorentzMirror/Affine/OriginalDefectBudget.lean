import LorentzMirror.Affine.KineticDefectCount
import LorentzMirror.Affine.FaceFailureAverage
import LorentzMirror.Moments.MarkedSampling

open MeasureTheory
open scoped Classical BigOperators ENNReal unitInterval

namespace LorentzMirror.Affine.Raw

open Moments CutVolume Retention

noncomputable section

variable {d B : ℕ} [NeZero B] {sites : Finset (Site d)}

def finiteMarkField (w : MarkedSample sites) (x : Site d) : Bool :=
  if h : x ∈ sites then (w ⟨x,h⟩).1 else false

variable (corners : MarkedSample sites × CutSample sites → Finset (Site d))
  (hcell : ∀ z c, c ∈ corners z → CutVolume.cellSites c B ⊆ (sampleVolume sites z.2).sites)

def physicalCellDefects (c : Site d) (z : MarkedSample sites × CutSample sites) : ℝ :=
  ((retainedDefects (V := sampleVolume sites z.2) (profileEnvironment sites z.1)
    (finiteMarkField z.1) (corners z) (hcell z) c).card : ℝ)

def cellMarkCount (c : Site d) (z : MarkedSample sites × CutSample sites) : ℝ :=
  (((CutVolume.cellSites c B).filter (fun x => finiteMarkField z.1 x = true)).card : ℝ)

/-- Good means that the physical cell is retained and both of its
actual local tests hold. The complement is a subset of the original
finite marked-and-cut sample space. -/
def cellDefectGood (c : Site d) (sliceCap markCap : ℕ) :
    Set (MarkedSample sites × CutSample sites) :=
  {z | ∃ hc : c ∈ corners z,
    (∀ axis tangent : Fin d, axis ≠ tangent →
      ∀ L : CellLine d B, L.axis = tangent →
      (Finset.univ.filter (fun k : Fin B =>
        ¬ (sampleVolume sites z.2).CompleteLine (profileEnvironment sites z.1) (hcell z c hc)
          (CellLine.atOffset axis (Function.update L.base tangent k)))).card ≤ sliceCap) ∧
    (∀ L : CellLine d B, (markedLineSites (finiteMarkField z.1) L c).card ≤ markCap)}

theorem physicalCellDefects_le_markCount (c : Site d) (z : MarkedSample sites × CutSample sites) :
    physicalCellDefects corners hcell c z ≤ cellMarkCount (B := B) c z := by
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hx,hm,_⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨hx,hm⟩

theorem physicalCellDefects_le_of_good (c : Site d) (sliceCap markCap : ℕ)
    (haxis : Nonempty (Fin d)) [Nontrivial (Fin d)] (z : MarkedSample sites × CutSample sites)
    (hz : z ∈ cellDefectGood corners hcell c sliceCap markCap) :
    physicalCellDefects corners hcell c z ≤ (d * (sliceCap * B^(d-2)) * markCap : ℕ) := by
  obtain ⟨hc,hs,hm⟩ := hz
  unfold physicalCellDefects
  exact_mod_cast retained_defect_card_of_slices (V := sampleVolume sites z.2)
    (ω := profileEnvironment sites z.1) (finiteMarkField z.1) (corners z) (hcell z)
    hc haxis sliceCap markCap hs hm

/-- Integrate the actual absent-core and inactive-port count. On the
bad complement the contribution is the original marked-site count,
including when the entire cell is absent from the retained hierarchy. -/
theorem originalLaw_cellDefects_le (c : Site d) (sliceCap markCap : ℕ)
    (haxis : Nonempty (Fin d)) [Nontrivial (Fin d)] (p : ℝ) (rate : I) :
    let μ := markedFiniteLaw sites p rate
    let bad := (cellDefectGood corners hcell c sliceCap markCap)ᶜ
    (∫ z, physicalCellDefects corners hcell c z ∂μ) ≤
      (d * (sliceCap * B^(d-2)) * markCap : ℕ) + ∫ z in bad, cellMarkCount (B := B) c z ∂μ := by
  intro μ bad
  let C : ℝ := (d * (sliceCap * B^(d-2)) * markCap : ℕ)
  let g := cellMarkCount (sites := sites) (B := B) c
  haveI : IsProbabilityMeasure μ := by unfold μ markedFiniteLaw; infer_instance
  have hm : MeasurableSet bad := bad.toFinite.measurableSet
  have hi (f : MarkedSample sites × CutSample sites → ℝ) : Integrable f μ :=
    (SimpleFunc.ofFinite f).integrable_of_isFiniteMeasure
  calc
    _ ≤ ∫ z, C + bad.indicator g z ∂μ := by
      apply integral_mono (hi _) (hi _)
      intro z
      change physicalCellDefects corners hcell c z ≤ C + bad.indicator g z
      by_cases hz : z ∈ bad
      · rw [Set.indicator_of_mem hz]
        exact (physicalCellDefects_le_markCount corners hcell c z).trans (le_add_of_nonneg_left (by positivity))
      · rw [Set.indicator_of_notMem hz,add_zero]
        exact physicalCellDefects_le_of_good corners hcell c sliceCap markCap haxis z
          (by simpa [bad] using hz)
    _ = _ := by rw [integral_add (hi _) (hi _),integral_indicator hm,integral_const,probReal_univ,one_smul]

/-- A coarse form of the bad-cell cost, for use once the original-law
retention failure probability is known. -/
theorem originalLaw_cellDefects_le_bad_mass (c : Site d) (sliceCap markCap : ℕ)
    (haxis : Nonempty (Fin d)) [Nontrivial (Fin d)] (p : ℝ) (rate : I) :
    let μ := markedFiniteLaw sites p rate
    let bad := (cellDefectGood corners hcell c sliceCap markCap)ᶜ
    (∫ z, physicalCellDefects corners hcell c z ∂μ) ≤
      (d * (sliceCap * B^(d-2)) * markCap : ℕ) +
        μ.real bad * ((CutVolume.cellSites c B).card : ℝ) := by
  intro μ bad
  haveI : IsProbabilityMeasure μ := by unfold μ markedFiniteLaw; infer_instance
  apply (originalLaw_cellDefects_le corners hcell c sliceCap markCap haxis p rate).trans
  apply add_le_add_right
  rw [← smul_eq_mul, ← setIntegral_const]
  refine integral_mono (SimpleFunc.ofFinite _).integrable_of_isFiniteMeasure (integrable_const _) fun z => ?_
  exact Nat.cast_le.mpr (Finset.card_filter_le _ _)

end
end LorentzMirror.Affine.Raw
