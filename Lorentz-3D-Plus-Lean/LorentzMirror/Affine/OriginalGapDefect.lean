import LorentzMirror.Affine.FaceOriginalSampling
import LorentzMirror.Affine.FullBoxDefectCount

open MeasureTheory ProbabilityTheory Set
open scoped Classical BigOperators ENNReal unitInterval

namespace LorentzMirror.Affine.Raw

open Moments Retention
open _root_.LorentzMirror.Moments.CutVolume.RouteSection

noncomputable section

variable {d B : ℕ} [NeZero B] {sites : Finset (Site d)}
variable {R : Type*} [Fintype R] [Nonempty R] [MeasurableSpace R] [MeasurableSingletonClass R]

/-- Use the physical post-cut volume to form the common defect labels.
The same set includes marks outside the core and marks with inactive
incidences, and counts each site only once. -/
def cellGapDefectLabels
    (corners : MarkedSample sites × CutSample sites → Finset (Site d))
    (inside : ∀ z c, c ∈ corners z → CutVolume.cellSites c B ⊆ (sampleVolume sites z.2).sites)
    (c : Site d) (z : MarkedSample sites × CutSample sites) :
    Finset (VolumeSite (sampleVolume sites z.2)) :=
  Finset.univ.filter fun x => x.val ∈ retainedDefects
    (profileEnvironment sites z.1) (finiteMarkField z.1) (corners z) (inside z) c

theorem cellGapDefectLabels_card
    (corners : MarkedSample sites × CutSample sites → Finset (Site d))
    (inside : ∀ z c, c ∈ corners z → CutVolume.cellSites c B ⊆ (sampleVolume sites z.2).sites)
    (c : Site d) (hc : CutVolume.cellSites c B ⊆ sites) (z : MarkedSample sites × CutSample sites) :
    ((cellGapDefectLabels corners inside c z).card : ℝ) = physicalCellDefects corners inside c z := by
  let defects := retainedDefects (profileEnvironment sites z.1) (finiteMarkField z.1)
    (corners z) (inside z) c
  let e : VolumeSite (sampleVolume sites z.2) ↪ Site d := ⟨Subtype.val, Subtype.val_injective⟩
  have he : (cellGapDefectLabels corners inside c z).map e = defects := by
    ext x
    constructor
    · intro hx
      obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hx
      exact (Finset.mem_filter.mp hv).2
    · intro hx
      have hs : x ∈ sites := hc (Finset.mem_filter.mp hx).1
      exact Finset.mem_map.mpr ⟨⟨x,hs⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩,rfl⟩
  rw [← Finset.card_map e, he]
  rfl

/-- Both roots are sampled on the real finite physical experiment.
A hit anywhere in the listed cells is counted on their common gap
graph, with the original marks, matchings and cut field. -/
def originalCellGapHit
    (corners : MarkedSample sites × CutSample sites → Finset (Site d))
    (inside : ∀ z c, c ∈ corners z → CutVolume.cellSites c B ⊆ (sampleVolume sites z.2).sites)
    (cells : Finset (Site d)) (root : R → Site d) (normal : Fin d) (K : ℕ) :
    Set ((MarkedSample sites × CutSample sites) × (R × R)) :=
  {z | ∃ c ∈ cells, ∃ x ∈ cellGapDefectLabels corners inside c z.1,
    GapReaches (sampleVolume sites z.1.2) (finiteMarkField z.1.1) normal K (root z.2.1) x ∨
      GapReaches (sampleVolume sites z.1.2) (finiteMarkField z.1.1) normal K (root z.2.2) x}

/-- Every erased mark of a complete uncut physical stage that is
missing from the reconstructed core, or has an inactive port, gives
an actual common gap-label hit. The enclosing cells can be chosen
before running the transcript. -/
theorem midpoint_erased_defect_cellGapHit
    (corners : MarkedSample sites × CutSample sites → Finset (Site d))
    (inside : ∀ z c, c ∈ corners z → CutVolume.cellSites c B ⊆ (sampleVolume sites z.2).sites)
    (cells : Finset (Site d)) (root : R → Site d) (rt : R × R)
    (cutoff : ℕ) (normal : Fin d) (K : ℕ) (hc : 1 < cutoff)
    (η : Site d → Bool × Matching d) (cuts : CutSample sites)
    (hfield : ∀ x, (η x).1 = false → (η x).2 = Matching.straight d)
    (hcover : ∀ x ∈ inspectionRegion (root rt.1) (root rt.2) ((K+1)*cutoff+1),
      ∃ c ∈ cells, x ∈ CutVolume.cellSites c B) :
    let V := sampleVolume sites cuts
    let z := (sites.restrict η,cuts)
    let s := initial (root rt.1) (root rt.2) normal K
    let flags := stoppedTranscript cutoff (root rt.1) (root rt.2) normal K hc (fun x => (η x).1)
    Intact V (transcriptFootprint cutoff s flags) →
    ∀ (h : CompleteFlags cutoff s flags) (hfit : transcriptErased cutoff s flags ⊆ V.sites),
      let E := stagePortEquiv V cutoff s flags (by simp [s,initial]) h hfit
      ∀ (i : StageScans s) (v : Port d),
        let x := (E (discoveryLabel s i,v)).val.1
        (x.val ∉ V.retainedCore (profileEnvironment sites z.1) (finiteMarkField z.1)
          (corners z) (inside z) ∨
          ∃ u : Port d, ¬ V.Active (profileEnvironment sites z.1) (.inl (x,u))) →
        (z,rt) ∈ originalCellGapHit corners inside cells root normal K := by
  intro V z s flags hintact h hfit E i v x hdefect
  let f := fun a => (η a).1
  have hreport := stoppedTranscript_report cutoff (root rt.1) (root rt.2) normal K hc f
  have hx : x.val ∈ transcriptErased cutoff s flags := (E (discoveryLabel s i,v)).property
  have hx' := stopped_footprint_subset cutoff (root rt.1) (root rt.2) normal K hc f
    (Finset.mem_union_right _ hx)
  obtain ⟨c,hc',hxc⟩ := hcover x.val hx'
  have hmarked := erased_marks_of_physical (by simp [s,initial]) hreport x.val hx
  have hmark : finiteMarkField z.1 x.val = true := by
    have hxsite : x.val ∈ sites := x.property
    simpa [z,finiteMarkField,hxsite,Finset.restrict] using hmarked
  have hb : x ∈ cellGapDefectLabels corners inside c z := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨hxc,hmark,?_⟩⟩
    rcases hdefect with ho | ⟨u,hu⟩
    · exact Or.inl ho
    · exact Or.inr ⟨x.property,u,hu⟩
  obtain ⟨second,upper,haddr⟩ := stage_midpointSlot (root rt.1) (root rt.2) normal K i
  have hgap := gapReaches_restrict_flags
    (midpointStage_gapReaches V cutoff (root rt.1) (root rt.2) normal K hc flags η
      hfield hreport hintact h hfit i v second upper haddr)
  have hflags : extendFlags V (fun a => (η a.val).1) = finiteMarkField z.1 := by
    funext a
    simp [extendFlags,finiteMarkField,z,V,Finset.restrict,sampleVolume]
  rw [hflags] at hgap
  refine ⟨c,hc',x,hb,?_⟩
  cases second
  · exact Or.inl hgap
  · exact Or.inr hgap

/-- Excluding the common gap defect event gives both physical gates
of the original reporter: every erased mark is in the post-cut core
and every registered port is active in the original environment. -/
theorem midpoint_report_retained_active_of_no_gapHit
    (corners : MarkedSample sites × CutSample sites → Finset (Site d))
    (inside : ∀ z c, c ∈ corners z → CutVolume.cellSites c B ⊆ (sampleVolume sites z.2).sites)
    (cells : Finset (Site d)) (root : R → Site d) (rt : R × R)
    (cutoff : ℕ) (normal : Fin d) (K : ℕ) (hc : 1 < cutoff)
    (η : Site d → Bool × Matching d) (cuts : CutSample sites)
    (hfield : ∀ x, (η x).1 = false → (η x).2 = Matching.straight d)
    (hcover : ∀ x ∈ inspectionRegion (root rt.1) (root rt.2) ((K+1)*cutoff+1),
      ∃ c ∈ cells, x ∈ CutVolume.cellSites c B)
    (hgood : ((sites.restrict η,cuts),rt) ∉ originalCellGapHit corners inside cells root normal K) :
    let V := sampleVolume sites cuts
    let z := (sites.restrict η,cuts)
    let s := initial (root rt.1) (root rt.2) normal K
    let flags := stoppedTranscript cutoff (root rt.1) (root rt.2) normal K hc (fun x => (η x).1)
    let erased := transcriptErased cutoff s flags
    Intact V (transcriptFootprint cutoff s flags) →
    CompleteFlags cutoff s flags → erased ⊆ V.sites →
    (erased ⊆ V.retainedCore (profileEnvironment sites z.1) (finiteMarkField z.1)
      (corners z) (inside z)) ∧
      (∀ a : registeredPorts V erased, V.Active (fun x => (η x).2) (.inl a.val)) := by
  intro V z s flags erased hintact h hfit
  let E := stagePortEquiv V cutoff s flags (by simp [s,initial]) h hfit
  have hs (a : registeredPorts V erased) :
      ∃ (i : StageScans s) (v : Port d), E (discoveryLabel s i,v) = a := by
    let y := E.symm a
    obtain ⟨i,hi⟩ := midpointLabel_surjective (root rt.1) (root rt.2) normal K y.1
    exact ⟨i,y.2,by rw [hi,Prod.eta]; exact E.apply_symm_apply a⟩
  have hg (i : StageScans s) (v : Port d) :
      let x := (E (discoveryLabel s i,v)).val.1
      x.val ∈ V.retainedCore (profileEnvironment sites z.1) (finiteMarkField z.1)
        (corners z) (inside z) ∧ ∀ u : Port d, V.Active (profileEnvironment sites z.1) (.inl (x,u)) := by
    intro x
    constructor
    · by_contra hd
      exact hgood (midpoint_erased_defect_cellGapHit corners inside cells root rt cutoff normal K hc
        η cuts hfield hcover hintact h hfit i v (Or.inl hd))
    · intro u
      by_contra hd
      exact hgood (midpoint_erased_defect_cellGapHit corners inside cells root rt cutoff normal K hc
        η cuts hfield hcover hintact h hfit i v (Or.inr ⟨u,hd⟩))
  constructor
  · intro x hx
    let a : registeredPorts V erased := ⟨(⟨x,hfit hx⟩,(normal,true)),hx⟩
    obtain ⟨i,v,he⟩ := hs a
    simpa only [he] using (hg i v).1
  · intro a
    have he : profileEnvironment sites z.1 = extendMatchingTable V (fun a => (η a.val).2) := rfl
    have hscatter : V.scatter (profileEnvironment sites z.1) = V.scatter (fun x => (η x).2) := by
      rw [he]
      exact scatter_extendMatchingTable V (fun x => (η x).2)
    obtain ⟨i,v,he⟩ := hs a
    have ha := (hg i v).2 a.val.2
    rw [he,V.active_eq_of_scatter_eq hscatter] at ha
    exact ha

/-- Charge the actual pair event on the padded law directly to summed
cell expectations on the post-cut hierarchy. No survival conditioning
or replacement of the physical cut field enters the comparison. -/
theorem faceExperiment_cellGapHit_le
    (p rate : I)
    (corners : MarkedSample sites × CutSample sites → Finset (Site d))
    (inside : ∀ z c, c ∈ corners z → CutVolume.cellSites c B ⊆ (sampleVolume sites z.2).sites)
    (cells : Finset (Site d)) (hcell : ∀ c ∈ cells, CutVolume.cellSites c B ⊆ sites)
    (root : R → Site d) (normal : Fin d) (plane : ℤ)
    (hinj : Function.Injective root) (hplane : ∀ r, root r normal = plane) (K : ℕ) :
    let μ := (faceExperimentLaw sites p rate).prod (uniformOn (Set.univ : Set (R × R)))
    let project (z : FaceExperiment sites × (R × R)) :=
      ((sites.restrict (faceExperimentPhysical z.1).1,z.1.2),z.2)
    μ.real (project ⁻¹' originalCellGapHit corners inside cells root normal K) ≤
      (2 * ((2*d+1)^K : ℕ) / (Fintype.card R : ℝ)) *
        ∑ c ∈ cells, ∫ z, physicalCellDefects corners inside c z ∂markedFiniteLaw sites p rate := by
  intro μ project
  let ν := markedFiniteLaw sites p rate
  let : IsProbabilityMeasure ν := by unfold ν markedFiniteLaw; infer_instance
  let U := uniformOn (Set.univ : Set (R × R))
  let A := originalCellGapHit corners inside cells root normal K
  have hm : MeasurableSet A := A.toFinite.measurableSet
  have hproj : Measurable project := by
    apply Measurable.prodMk _ measurable_snd
    exact ((sites.measurable_restrict.comp
      (measurable_fst.comp (faceExperimentPhysical_measurable sites))).comp measurable_fst).prodMk
        (measurable_snd.comp measurable_fst)
  have hmap : μ.map project = ν.prod U := faceExperiment_map_finite_pairs sites p rate
  rw [show μ.real (project ⁻¹' A) = (ν.prod U).real A by
    rw [Measure.real, Measure.real, ← hmap, Measure.map_apply hproj hm]]
  let S (r : R × R) := {z | (z,r) ∈ A}
  have he := product_uniform_sections_eq_count ν S (fun r => (S r).toFinite.measurableSet)
  change (ν.prod U) A = _ at he
  rw [Measure.real, he, ← integral_toReal (measurable_of_countable _).aemeasurable]
  · have hint (f : MarkedSample sites × CutSample sites → ℝ) : Integrable f ν :=
      (SimpleFunc.ofFinite f).integrable_of_isFiniteMeasure
    let coeff : ℝ := 2 * ((2*d+1)^K : ℕ) / (Fintype.card R : ℝ)
    change _ ≤ coeff * _
    rw [← integral_finsetSum _ (fun c _ => hint _), ← integral_const_mul]
    apply integral_mono (hint _) (hint _)
    intro z
    let V := sampleVolume sites z.2
    let bad := cells.biUnion fun c => cellGapDefectLabels corners inside c z
    have hcount := gapReachesBad_pairs_card V root normal plane hinj hplane K (finiteMarkField z.1) bad
    have hcount' : (Finset.univ.filter fun r : R × R => z ∈ S r).card ≤
        2 * Fintype.card R * ((2*d+1)^K * bad.card) := by
      apply (Finset.card_le_card ?_).trans hcount
      intro r hr
      obtain ⟨c,hc,x,hx,hreach⟩ := (Finset.mem_filter.mp hr).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,Finset.mem_biUnion.mpr ⟨c,hc,hx⟩,hreach⟩
    have hbad : (bad.card : ℝ) ≤ ∑ c ∈ cells, physicalCellDefects corners inside c z := by
      calc
        _ ≤ ((∑ c ∈ cells, (cellGapDefectLabels corners inside c z).card : ℕ) : ℝ) :=
          Nat.cast_le.mpr Finset.card_biUnion_le
        _ = _ := by push_cast; exact Finset.sum_congr rfl fun c hc => cellGapDefectLabels_card corners inside c (hcell c hc) z
    change ((↑(Finset.univ.filter fun r : R × R => z ∈ S r).card : ℝ≥0∞) /
      (Fintype.card (R × R) : ℝ≥0∞)).toReal ≤ _
    rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast, Fintype.card_prod]
    push_cast
    have hn : 0 < (Fintype.card R : ℝ) := by positivity
    have hcc : (0 : ℝ) ≤ coeff := by dsimp [coeff]; positivity
    apply le_trans _ (mul_le_mul_of_nonneg_left hbad hcc)
    have hc' : ((Finset.univ.filter fun r : R × R => z ∈ S r).card : ℝ) ≤
        2 * Fintype.card R * (((2*d+1)^K : ℕ) * bad.card) := by exact_mod_cast hcount'
    apply (div_le_iff₀ (mul_pos hn hn)).mpr
    refine hc'.trans_eq ?_
    dsimp [coeff]
    field_simp
  · refine ae_of_all _ fun _ => lt_top_iff_ne_top.mpr (ENNReal.div_ne_top (by simp) ?_)
    exact_mod_cast Fintype.card_ne_zero

/-- The window charge preserves the single inverse face count in the
physical full box, including empty-core samples. The local slice and
large-scale retention losses enter at their original probabilities. -/
theorem fullBox_faceExperiment_cellGapHit_of_witness
    {b top : ℕ} [Nontrivial (Fin d)] (hd : 2 ≤ d) (haxis : Nonempty (Fin d))
    (anchor : Site d) (p rate : I) (hp : 0 < (p : ℝ)) (htop : 0 < top) (hb : 0 < b)
    (L sliceCap M K : ℕ) (h κ ζ : ℝ)
    (hL : (L : ℝ) ≤ 2*(p : ℝ)*B) (hK : (sliceCap : ℝ) ≤ ζ*B)
    (hκ : ENNReal.ofReal (Real.exp (-κ)) ≤ 1/2)
    (w : FullBoxWitnessBound anchor B b top p L sliceCap M h (ENNReal.ofReal (Real.exp (-κ))))
    (cells : Finset (FullBottom b top ({0} : Finset (Site d))))
    (root : R → Site d) (normal : Fin d) (plane : ℤ)
    (hinj : Function.Injective root) (hplane : ∀ r, root r normal = plane) :
    let sites := CutVolume.cellSites anchor (B*b^top)
    let base := sampledCellBase sites anchor B L sliceCap M h true
    let corners z := frontierCorners anchor B b top (base z)
    let inside z := frontierCorners_inside (B := B) (top := top) anchor hb (base z)
    let μ := (faceExperimentLaw sites p rate).prod (uniformOn (Set.univ : Set (R × R)))
    let project (z : FaceExperiment sites × (R × R)) :=
      ((sites.restrict (faceExperimentPhysical z.1).1,z.1.2),z.2)
    μ.real (project ⁻¹' originalCellGapHit corners inside
      (cells.image (fun x => tileLower anchor B x.val)) root normal K) ≤
      (2 * ((2*d+1)^K : ℕ) / (Fintype.card R : ℝ)) *
        ((cells.card : ℝ) * ((2*(d : ℝ)*ζ + 2*Real.exp (-κ)/(p : ℝ)) * ((p : ℝ)*(B : ℝ)^d))) := by
  intro sites base corners inside μ project
  let indices := cells.image (fun x => tileLower anchor B x.val)
  have hcell : ∀ c ∈ indices, CutVolume.cellSites c B ⊆ sites := by
    intro c hc
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hc
    exact cellSites_tileLower_subset_fullBox anchor hb x.val x.property
  apply (faceExperiment_cellGapHit_le p rate corners inside indices hcell root normal plane hinj hplane K).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let C := (2*(d : ℝ)*ζ + 2*Real.exp (-κ)/(p : ℝ)) * ((p : ℝ)*(B : ℝ)^d)
  have hB : (0 : ℝ) < B := by exact_mod_cast NeZero.pos B
  have hC : 0 ≤ C := by
    have hζ : 0 ≤ ζ := nonneg_of_mul_nonneg_left
      ((show (0 : ℝ) ≤ sliceCap by positivity).trans hK) hB
    dsimp [C]
    positivity
  calc
    _ ≤ ∑ _c ∈ indices, C := by
      apply Finset.sum_le_sum
      intro c hc
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hc
      exact (div_le_iff₀ (by positivity : 0 < (p : ℝ)*(B : ℝ)^d)).mp
        (fullBox_normalizedDefects_of_witness hd haxis anchor p hp rate htop hb L sliceCap M h κ ζ hL hK hκ w x)
    _ = (indices.card : ℝ) * C := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ (cells.card : ℝ) * C :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr Finset.card_image_le) hC

end
end LorentzMirror.Affine.Raw
