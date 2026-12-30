import LorentzMirror.Moments.LocalHierarchyTests
import LorentzMirror.Moments.SupersetExpansion
import LorentzMirror.Escape.Retention.PhysicalLineMarkCap
import LorentzMirror.Escape.Retention.MarkedExposure

namespace LorentzMirror.Moments
open CutVolume LorentzMirror.Retention MeasureTheory ProbabilityTheory
open scoped Classical ENNReal

variable {d B : ℕ} [NeZero B]

/-- The first local row test on a complete physical cell. Its bound
uses the actual finite marginal of the original marked field. -/
theorem markedBoxLaw_any_lineCap_failure_le {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (hd : 0 < d) (sites : Finset (Site d)) (corner : Site d) (inside : cellSites corner B ⊆ sites) :
    markedBoxLaw sites p
      {z | ∃ L : CellLine d B, ⌈2*p*(B:ℝ)⌉₊ < (lineMarks (c := corner) L (sampleMark z)).card} ≤
      ((d * B^(d-1) : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-p*B/6)) := by
  let cap : ℕ := ⌈2*p*(B:ℝ)⌉₊
  let bad (L : CellLine d B) : Set (MarkedSample sites) :=
    {z | cap < (lineMarks (c := corner) L (sampleMark z)).card}
  have hb (L : CellLine d B) : markedBoxLaw sites p (bad L) ≤
      ENNReal.ofReal (Real.exp (-p*B/6)) := by
    let emb : Fin B ↪ Site d := ⟨L.site corner, L.site_injective corner⟩
    let row := Finset.univ.map emb
    have hrow : row.card = B := by simp [row]
    have hmap : (markedEnvironmentLaw d p).map sites.restrict = markedBoxLaw sites p :=
      markedEnvironmentLaw_map_profile p sites
    rw [← hmap,Measure.map_apply sites.measurable_restrict (Set.toFinite _).measurableSet]
    refine (measure_mono ?_).trans (measure_physicalLineMarkCap_failure_le hp row B hrow.le)
    intro η hη
    change cap < (lineMarks (c := corner) L (sampleMark (sites.restrict η))).card at hη
    have hmark (k : Fin B) : sampleMark (sites.restrict η) (L.site corner k) =
        (η (L.site corner k)).1 := by
      simp only [sampleMark,dite_eq_left (inside (L.site_mem_cell corner k))]
      rfl
    have he : (row.filter fun x => (η x).1 = true).card =
        (lineMarks (c := corner) L (sampleMark (sites.restrict η))).card := by
      simp only [row, Finset.filter_map, Finset.card_map, Function.comp_apply, emb,
        Function.Embedding.coeFn_mk, lineMarks, hmark]
    change 2*p*(B:ℝ) < ((row.filter fun x => (η x).1 = true).card : ℝ)
    rw [he]
    exact (Nat.le_ceil (2*p*(B:ℝ))).trans_lt (by exact_mod_cast hη)
  calc
    _ = markedBoxLaw sites p (⋃ L, bad L) := by congr 1; ext z; simp [bad,cap]
    _ ≤ ∑ L, markedBoxLaw sites p (bad L) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _ : CellLine d B, ENNReal.ofReal (Real.exp (-p*B/6)) := Finset.sum_le_sum fun L _ => hb L
    _ = _ := by simp [card_cellLine hd,nsmul_eq_mul]

namespace CutVolume

variable (V : CutVolume d) (corner : Site d) (inside : cellSites corner B ⊆ V.sites)

/-- The exact crossing labels used by local goodness and by the checked
conditional superset bound are the same physical labels. -/
theorem markedContactBoundary_sampleMark_eq (z : MarkedSample V.sites)
    (U S : Finset (CellLine d B)) :
    ((CellLine.completeContactBoundary U S).filter
      fun e => sampleMark z (fun i => corner i + (e.2 i : ℤ)) = true) =
      contactsCut (V.physicalMarkedContacts corner inside z)
        CellLine.fullContactTail CellLine.fullContactHead U S := by
  ext e
  have hmem : (fun i => corner i + (e.2 i : ℤ)) ∈ V.sites :=
    (V.cellOffsetSite corner inside e.2).property
  unfold CellLine.completeContactBoundary contactBoundary contactsCut physicalMarkedContacts
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have he : sampleMark z (fun i => corner i + (e.2 i : ℤ)) =
      (z (V.cellOffsetSite corner inside e.2)).1 := by
    simp only [sampleMark,dite_eq_left hmem]
    rfl
  rw [he]
  tauto

/-- The checked conditional expansion bound applies to failure of the
exact superset clause of the local predicate under the finite
marked-box posterior. The slice test is imposed on the frozen field,
and the line caps are part of the event. -/
theorem localSuperset_failure_cond (ω : Environment d) (hd : 0 < d)
    (p : ℝ) (hp : 0 < density p) (K L A M : ℕ) (hL : 0 < L) (hA₀ : 0 < A/2)
    (transverse : CellLine d B → Fin d) (htransverse : ∀ l, transverse l ≠ l.axis)
    (slice : ∀ l : CellLine d B, ∀ j : Fin d, j ≠ l.axis →
      (Finset.univ.filter (fun k : Fin B =>
        CellLine.atOffset j (Function.update l.base l.axis k) ∉
          V.actualCompleteLines corner inside ω)).card ≤ K)
    (hsmall : 2 * (4 + 8 * (d : ℝ) ^ 2) * (2 * d * K : ℕ) ≤ B)
    (hblock : 2 * (4 + 8 * (d : ℝ) ^ 2) * ((d * d) * (A * L) : ℕ) ≤ B)
    (hsize : A * L ≤ B - K)
    (hblank : (1 - flagLowerMass d p) ^ L ≤ (16 : ℝ≥0∞)⁻¹)
    (hA : ((V.actualCompleteLines corner inside ω).card : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ A ≤
      (2 : ℝ≥0∞)⁻¹) :
    let complete := V.actualCompleteLines corner inside ω
    let H := (A/2 : ℕ)
    let h := (H : ℝ)^2 / (2 * (H : ℝ) + (d * M : ℕ))
    cond (markedBoxLaw V.sites p) {z | ∀ x, (z x).2 = ω x.val}
      {z | (∀ l : CellLine d B, (lineMarks (c := corner) l (sampleMark z)).card ≤ M) ∧
        ∃ U S : Finset (CellLine d B), complete ⊆ U ∧ S ⊆ U ∧ 2 * S.card ≤ U.card ∧
          (((CellLine.completeContactBoundary U S).filter
            fun e => sampleMark z (fun i => corner i + (e.2 i : ℤ)) = true).card : ℝ) <
              h * (S.card : ℝ)} ≤
      (8 * (complete.card : ℝ≥0∞) + 4 * (Fintype.card (CellLine d B) : ℝ≥0∞)) * ((2 : ℝ≥0∞)⁻¹) ^ A := by
  intro complete H h
  refine (measure_mono ?_).trans (V.actualMarkedContact_superset_failure_cond corner inside
    ω hd p hp K L A M hL transverse htransverse slice hsmall hblock hsize hblank hA)
  rintro z ⟨cap,U,S,hU,hS,hhalf,hfail⟩
  refine ⟨?_,U,S,hU,hS,hhalf,?_⟩
  · intro l _
    have he (k : Fin B) : sampleMark z (l.site corner k) =
        (z (V.cellOffsetSite corner inside (Function.update l.base l.axis k))).1 := by
      simp only [sampleMark, dite_eq_left (inside (l.site_mem_cell corner k))]
      rfl
    simpa only [lineMarks,he] using cap l
  · rw [V.markedContactBoundary_sampleMark_eq corner inside z U S] at hfail
    have hH : 0 < (H : ℝ) := by exact_mod_cast hA₀
    have hdiv : 0 < 2 * (H : ℝ) + (d * M : ℕ) := by positivity
    dsimp only [h] at hfail
    rw [div_mul_eq_mul_div] at hfail
    simpa only [mul_comm] using (lt_div_iff₀ hdiv).mp hfail

end CutVolume
end LorentzMirror.Moments
