import LorentzMirror.Affine.FaceExteriorCount
import LorentzMirror.Affine.ExteriorDefectCharge
import LorentzMirror.Affine.RetainedDefectCount

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace LorentzMirror.Affine.Raw

open Moments

variable {d B : ℕ} {V : CutVolume d} {corner : Site d}

/-- A forceable exterior self-connection is charged to the annealed
incomplete-line count of the actual retained cell. A uniform cap can be
taken on a good event; the complement contributes its full mass. -/
theorem retained_window_defect_measure (V : CutVolume d) (corners : Finset (Site d))
    (hcell : ∀ c ∈ corners, CutVolume.cellSites c B ⊆ V.sites)
    (hc : corner ∈ corners) (axis : Fin d) (cap : ℕ) (p : ℝ)
    (G : Set (Site d → Bool × Matching d)) (hG : MeasurableSet G)
    (hcap : ∀ η ∈ G, ∀ L ∈ incompleteLines (fun x => (η x).2) (hcell corner hc),
      (markedLineSites (fun x => (η x).1) L corner).card ≤ cap) :
    let μ := Retention.markedEnvironmentLaw d p
    μ (windowDefect V (CutVolume.cellSites corner B)) ≤
      (∫⁻ η in G, ((incompleteLines (fun x => (η x).2) (hcell corner hc)).card : ℝ≥0∞) *
        (cap : ℝ≥0∞) ∂μ) + μ Gᶜ := by
  classical
  dsimp only
  let μ := Retention.markedEnvironmentLaw d p
  let E := windowDefect V (CutVolume.cellSites corner B)
  have hE : MeasurableSet E := windowDefect_measurable _ _
  have hsplit : E = (E ∩ G) ∪ (E ∩ Gᶜ) := by
    ext η
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_union]
    tauto
  have hgood : μ (E ∩ G) ≤
      ∫⁻ η in G, ((incompleteLines (fun x => (η x).2) (hcell corner hc)).card : ℝ≥0∞) *
        (cap : ℝ≥0∞) ∂μ := by
    rw [← Measure.restrict_apply hE, ← lintegral_indicator_one hE]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hG] with η hη
    by_cases h : η ∈ E
    · rw [Set.indicator_of_mem h]
      obtain ⟨x, hx, hmark, hinactive⟩ := h
      have hdef : x.1.val ∈ retainedDefects (fun y => (η y).2) (fun y => (η y).1)
          corners hcell corner :=
        Finset.mem_filter.mpr ⟨hx, hmark, Or.inr ⟨x.1.property, x.2, hinactive⟩⟩
      have hc0 := Finset.card_pos.mpr ⟨x.1.val, hdef⟩
      have hn := (Nat.succ_le_of_lt hc0).trans
        (retained_defect_card (fun y => (η y).2) (fun y => (η y).1) corners hcell hc axis cap (hcap η hη))
      change (1 : ℝ≥0∞) ≤ _
      exact_mod_cast hn
    · rw [Set.indicator_of_notMem h]
      exact zero_le
  calc
    μ E = μ ((E ∩ G) ∪ (E ∩ Gᶜ)) := congrArg μ hsplit
    _ ≤ μ (E ∩ G) + μ (E ∩ Gᶜ) := measure_union_le _ _
    _ ≤ _ := add_le_add hgood (measure_mono Set.inter_subset_right)

/-- The normalization for two independent uniformly selected face roots
is the square of the actual size of the face index. The witnessed
cross-window count has this same denominator as the path pair estimate. -/
theorem normalized_cross_window_bound
    {ω : Environment d} {erased core : Finset (Site d)} {R : Type*}
    [DecidableEq R] [Fintype R]
    {axis : Fin d} {plane : ℤ} (root : R → FaceRoot V axis plane)
    (hinj : Function.Injective (fun r => (root r).bond))
    (registered : V.PortAt → Prop) (region : Finset (Site d)) (k : ℕ) :
    letI := Classical.propDecidable
    let J := selectedFaceJumps (V := V) (ω := ω) (core := core) region
    let bad := ((Finset.univ : Finset R) ×ˢ Finset.univ).filter fun rt =>
      CrossWindowLink (V := V) (ω := ω) (erased := erased) (core := core) registered region k
        (root rt.1) (root rt.2)
    let same := ((Finset.univ : Finset J) ×ˢ (Finset.univ : Finset J)).filter fun jk : J × J =>
      Affine.CutVolume.fullPathLabel V ω core jk.1.val =
        Affine.CutVolume.fullPathLabel V ω core jk.2.val
    (bad.card : ℝ) / (Fintype.card R : ℝ)^2 ≤
      (((2 * d + 1)^k * (2 * d) : ℕ) : ℝ)^2 * ((same.card : ℝ) / (Fintype.card R : ℝ)^2) := by
  classical
  dsimp only
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact_mod_cast crossWindowLink_card (erased := erased) (core := core) (ω := ω) root hinj registered region k

/-- Direct self-connection charge through to the annealed count of
incomplete lines of the retained cell. Neither the selected report nor
the chosen circuit needs to be independent of the exterior. -/
theorem retained_forceable_shape_charge (V : CutVolume d) (erased : Finset (Site d))
    (corners : Finset (Site d)) (hcell : ∀ c ∈ corners, CutVolume.cellSites c B ⊆ V.sites)
    (hc : corner ∈ corners) (axis : Fin d) (cap K : ℕ)
    {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (G : Set (Site d → Bool × Matching d)) (hG : MeasurableSet G)
    (hcap : ∀ η ∈ G, ∀ L ∈ incompleteLines (fun x => (η x).2) (hcell corner hc),
      (markedLineSites (fun x => (η x).1) L corner).card ≤ cap) :
    let μ := Retention.markedEnvironmentLaw d p
    ENNReal.ofReal ((1 / (2 * (d : ℝ) - 1)) ^ K) *
      μ (⋃ a ∈ forceableShapes V erased (CutVolume.cellSites corner B) K,
          shapeProfile V erased ⁻¹' {a}) ≤
      (∫⁻ η in G, ((incompleteLines (fun x => (η x).2) (hcell corner hc)).card : ℝ≥0∞) *
        (cap : ℝ≥0∞) ∂μ) + μ Gᶜ :=
  (forceableShapes_charge V erased _ K (Nat.succ_le_of_lt (Nat.zero_lt_of_lt axis.isLt)) hp hp1).trans
    (retained_window_defect_measure V corners hcell hc axis cap p G hG hcap)

end LorentzMirror.Affine.Raw
