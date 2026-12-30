import LorentzMirror.Affine.CommonMarkGapGraph
import LorentzMirror.Affine.RawFootprintBound

open scoped Classical

namespace LorentzMirror.Affine.Raw

open Moments MeasureTheory
open scoped ENNReal

variable {d : ℕ}

/-- The first marks on either side of the same midpoint are successive
marks on the common coordinate line. -/
theorem midpointFirst_markGap {field : Site d → Bool} {lo x y : Site d} {normal : Fin d}
    (hx : MidpointFirst field lo normal false x) (hy : MidpointFirst field lo normal true y) :
    MarkGap field x y (normal,true) := by
  obtain ⟨l,hl,hx,hblank₁⟩ := hx
  obtain ⟨r,hr,hy,hblank₂⟩ := hy
  refine ⟨hx,hy,l+1+r,by omega,?_ ,?_⟩
  · rw [hl,midpoint_segment_position,if_neg (by omega),show l+1+r-(l+1) = r by omega,← hr]
  · intro i hi hj
    rw [hl,midpoint_segment_position]
    split
    · exact hblank₁ _ (by omega)
    · exact hblank₂ _ (by omega)

/-- Every ledger edge of the actual stage registry is an edge in a
single mark-gap graph, regardless of which sites that registry erases. -/
theorem midpointStageEdge_markGap (V : CutVolume d) (cutoff : ℕ) (lo₁ lo₂ : Site d)
    (normal : Fin d) (K : ℕ) (hc : 1 < cutoff) (flags : List Bool) (η : Site d → Bool × Matching d)
    (hfield : ∀ x, (η x).1 = false → (η x).2 = Matching.straight d)
    (hreport : PhysicalReport (query cutoff (initial lo₁ lo₂ normal K)) (fun x => (η x).1) flags)
    (hintact : Intact V (transcriptFootprint cutoff (initial lo₁ lo₂ normal K) flags))
    (h : CompleteFlags cutoff (initial lo₁ lo₂ normal K) flags)
    (hfit : transcriptErased cutoff (initial lo₁ lo₂ normal K) flags ⊆ V.sites)
    (a b : StagePort (initial lo₁ lo₂ normal K))
    (he : midpointForestEdge cutoff lo₁ lo₂ normal K flags h a b) :
    let E := stagePortEquiv V cutoff (initial lo₁ lo₂ normal K) flags (by simp [initial]) h hfit
    MarkGap (fun x => (η x).1) (E a).val.1.val (E b).val.1.val a.2 := by
  intro E
  let s := initial lo₁ lo₂ normal K
  rcases he with he | ⟨second,rfl,rfl⟩
  · have hd (t) (ht : t ∈ s.pending) : t.depth = K := (initial_task_data lo₁ lo₂ normal K ht).1
    have he' := (stageChildEdge_iff_accepted V cutoff s K flags hd (by simp [s,initial]) h hfit a b).mp he
    obtain ⟨t,ht,htK,hanchor,hdir,hsite,_⟩ := he'
    obtain ⟨x,y,_,_,_,_,_,_,hg⟩ :=
      accepted_child_erased_route V cutoff lo₁ lo₂ normal K hc η flags t hfield hreport hintact ht htK
    change (E a).val.1.val = t.anchor at hanchor
    change a.2 = t.direction at hdir
    change (E b).val.1.val = t.site at hsite
    exact hanchor.symm ▸ hsite.symm ▸ hdir.symm ▸ hg
  · let lo := if second then lo₂ else lo₁
    have hf (upper : Bool) : MidpointFirst (fun x => (η x).1) lo normal upper
        (acceptedStageTask cutoff s flags h (midpointStage cutoff lo₁ lo₂ normal K flags h second upper)).site :=
      accepted_midpoint_first cutoff lo₁ lo₂ normal K hc flags _ hreport lo upper _
        (acceptedStageTask_accepted cutoff s flags h _) (midpointStage_birth cutoff lo₁ lo₂ normal K flags h second upper)
    change MarkGap (fun x => (η x).1)
      (forestSite cutoff s flags (discoveryLabel s (midpointStage cutoff lo₁ lo₂ normal K flags h second false)))
      (forestSite cutoff s flags (discoveryLabel s (midpointStage cutoff lo₁ lo₂ normal K flags h second true))) (normal,true)
    rw [acceptedStageTask_site cutoff s flags h,acceptedStageTask_site cutoff s flags h]
    exact midpointFirst_markGap (hf false) (hf true)

/-- Map an actual adaptive registry into the mark-gap graph without
freezing its erased marks or any exterior report. -/
noncomputable def midpointStageMarkGapHom (V : CutVolume d) (cutoff : ℕ) (lo₁ lo₂ : Site d)
    (normal : Fin d) (K : ℕ) (hc : 1 < cutoff) (flags : List Bool) (η : Site d → Bool × Matching d)
    (hfield : ∀ x, (η x).1 = false → (η x).2 = Matching.straight d)
    (hreport : PhysicalReport (query cutoff (initial lo₁ lo₂ normal K)) (fun x => (η x).1) flags)
    (hintact : Intact V (transcriptFootprint cutoff (initial lo₁ lo₂ normal K) flags))
    (h : CompleteFlags cutoff (initial lo₁ lo₂ normal K) flags)
    (hfit : transcriptErased cutoff (initial lo₁ lo₂ normal K) flags ⊆ V.sites) :
    stageSiteGraph (midpointForestEdge cutoff lo₁ lo₂ normal K flags h) →g
      markGapGraph V (fun x => (η x).1) := by
  let E := stagePortEquiv V cutoff (initial lo₁ lo₂ normal K) flags (by simp [initial]) h hfit
  refine ⟨fun j => (E (j,(normal,true))).val.1,?_⟩
  rintro x y ⟨_,u,v,he | he⟩
  · exact ⟨u,midpointStageEdge_markGap V cutoff lo₁ lo₂ normal K hc flags η hfield hreport hintact h hfit _ _ he⟩
  · exact ⟨v.opposite,(midpointStageEdge_markGap V cutoff lo₁ lo₂ normal K hc flags η hfield hreport hintact h hfit _ _ he).reverse⟩

/-- A selected endpoint can be charged to its booked midpoint in at
most K common mark gaps. The report itself may depend on both roots. -/
theorem midpointStage_gapReaches (V : CutVolume d) (cutoff : ℕ) (lo₁ lo₂ : Site d)
    (normal : Fin d) (K : ℕ) (hc : 1 < cutoff) (flags : List Bool) (η : Site d → Bool × Matching d)
    (hfield : ∀ x, (η x).1 = false → (η x).2 = Matching.straight d)
    (hreport : PhysicalReport (query cutoff (initial lo₁ lo₂ normal K)) (fun x => (η x).1) flags)
    (hintact : Intact V (transcriptFootprint cutoff (initial lo₁ lo₂ normal K) flags))
    (h : CompleteFlags cutoff (initial lo₁ lo₂ normal K) flags)
    (hfit : transcriptErased cutoff (initial lo₁ lo₂ normal K) flags ⊆ V.sites)
    (i : StageScans (initial lo₁ lo₂ normal K)) (v : Port d) (second upper : Bool)
    (hi : (stageTreeAddress _ i).1 = midpointSlot second upper) :
    let E := stagePortEquiv V cutoff (initial lo₁ lo₂ normal K) flags (by simp [initial]) h hfit
    GapReaches V (fun x => (η x).1) normal K (if second then lo₂ else lo₁)
      (E (discoveryLabel _ i,v)).val.1 := by
  intro E
  let s := initial lo₁ lo₂ normal K
  let edge := midpointForestEdge cutoff lo₁ lo₂ normal K flags h
  let first := midpointStage cutoff lo₁ lo₂ normal K flags h second upper
  let L := midpointStageMarkGapHom V cutoff lo₁ lo₂ normal K hc flags η hfield hreport hintact h hfit
  obtain ⟨j,_,hj,w,hw⟩ := stage_rootWalk s edge (fun _ _ hh => Or.inl hh) i
  have he : j = first := Fin.ext (hj.trans hi)
  subst j
  let q := w.reverse.map L
  have hq : q.length ≤ K := by
    have hlength := (SimpleGraph.Walk.length_map L w.reverse).trans (SimpleGraph.Walk.length_reverse w)
    exact hlength.le.trans (hw.le.trans (midpointStage_address_length_le lo₁ lo₂ normal K i))
  refine ⟨(E (discoveryLabel s first,(normal,true))).val.1,
    markGapBall_mono V _ _ hq (markGapBall_walk V _ q),?_⟩
  let lo := if second then lo₂ else lo₁
  have hf := accepted_midpoint_first cutoff lo₁ lo₂ normal K hc flags _ hreport lo upper _
      (acceptedStageTask_accepted cutoff s flags h first) (midpointStage_birth cutoff lo₁ lo₂ normal K flags h second upper)
  obtain ⟨r,hr,_,_⟩ := hf
  intro a ha
  change lo a = forestSite cutoff s flags (discoveryLabel s first) a
  rw [acceptedStageTask_site cutoff s flags h, hr, midpointRay_tangent lo normal a ha upper r]

/-- A single envelope covers all stopped transcripts on a sampled
face. Its definition depends on the face roots and the chosen
inspection radius alone. -/
noncomputable def faceInspectionRegion {R : Type*} [Fintype R] (root : R → Site d) (radius : ℕ) :
    Finset (Site d) :=
  Finset.univ.biUnion (fun r => inspectionBox (root r) radius)

private theorem erased_mem_faceInspectionRegion {R : Type*} [Fintype R]
    (root : R → Site d) (r t : R) (cutoff : ℕ) (normal : Fin d) (K : ℕ) (hc : 1 < cutoff)
    (field : Site d → Bool) {x : Site d}
    (hx : x ∈ transcriptErased cutoff (initial (root r) (root t) normal K)
      (stoppedTranscript cutoff (root r) (root t) normal K hc field)) :
    x ∈ faceInspectionRegion root ((K+1)*cutoff+1) := by
  have he := stopped_footprint_subset cutoff (root r) (root t) normal K hc field
    (Finset.mem_union_right _ hx)
  rcases Finset.mem_union.mp he with hh | hh
  · exact Finset.mem_biUnion.mpr ⟨r,Finset.mem_univ _,hh⟩
  · exact Finset.mem_biUnion.mpr ⟨t,Finset.mem_univ _,hh⟩

/-- A selected report linking the first window to the second is
charged with two actual stage incidences. The finite volume, retained
core and mark field are common for all pairs. Only the erasure and
registry used by the selector vary with the two sampled roots. -/
noncomputable def selectedAdaptiveCross {R : Type*} [Fintype R]
    (V : CutVolume d) (core : Finset (Site d)) (root : R → Site d) (r t : R)
    (cutoff : ℕ) (normal : Fin d) (K : ℕ) (hc : 1 < cutoff)
    (η : Site d → Bool × Matching d) : Prop :=
  let s := initial (root r) (root t) normal K
  let flags := stoppedTranscript cutoff (root r) (root t) normal K hc (fun x => (η x).1)
  let erased := transcriptErased cutoff s flags
  let ω := fun x => (η x).2
  Intact V (transcriptFootprint cutoff s flags) ∧ erased ⊆ core ∧
    ∃ (h : CompleteFlags cutoff s flags) (hfit : erased ⊆ V.sites),
      let E := stagePortEquiv V cutoff s flags (by simp [s,initial]) h hfit
      let reg := stageRegistration E (midpointForestEdge cutoff (root r) (root t) normal K flags h)
      ∃ (i j : StageScans s) (u v : Port d) (a b : Bool),
        (stageTreeAddress s i).1 = midpointSlot false a ∧
        (stageTreeAddress s j).1 = midpointSlot true b ∧
        V.Active ω (.inl (E (discoveryLabel s i,u)).val) ∧
        (selectedExteriorPorts V ω erased (fun x y => ¬reg x y) =
          some ((E (discoveryLabel s i,u)).val,(E (discoveryLabel s j,v)).val) ∨
         selectedExteriorPorts V ω erased (fun x y => ¬reg x y) =
          some ((E (discoveryLabel s j,v)).val,(E (discoveryLabel s i,u)).val))

theorem route_of_selectedExteriorPorts {V : CutVolume d} {ω : Environment d}
    {erased : Finset (Site d)} {forbidden : V.PortAt → V.PortAt → Prop} {x y : V.PortAt}
    (h : selectedExteriorPorts V ω erased forbidden = some (x,y)) : ErasedRoute V ω erased x y := by
  unfold selectedExteriorPorts selectPair at h
  split at h
  · rename_i hn
    have he := Option.some.inj h
    have hm := (Finset.mem_filter.mp (he ▸ hn.choose_spec)).1
    exact (Finset.mem_filter.mp hm).2.2.2.2
  · contradiction

theorem selectedAdaptiveCross_common {R : Type*} [Fintype R]
    (V : CutVolume d) (core : Finset (Site d)) (root : R → Site d) (r t : R)
    (cutoff : ℕ) (normal : Fin d) (K : ℕ) (hc : 1 < cutoff)
    (η : Site d → Bool × Matching d)
    (hfield : ∀ x, (η x).1 = false → (η x).2 = Matching.straight d)
    (hselected : selectedAdaptiveCross V core root r t cutoff normal K hc η) :
    AdaptiveGapLink V (fun x => (η x).2) (fun x => (η x).1) core
      (faceInspectionRegion root ((K+1)*cutoff+1)) normal K (root r) (root t) := by
  let s := initial (root r) (root t) normal K
  let flags := stoppedTranscript cutoff (root r) (root t) normal K hc (fun x => (η x).1)
  let erased := transcriptErased cutoff s flags
  obtain ⟨hintact,hcore,h,hfit,i,j,u,v,a,b,hi,hj,hact,hsel⟩ := hselected
  let E := stagePortEquiv V cutoff s flags (by simp [s,initial]) h hfit
  let x := E (discoveryLabel s i,u)
  let y := E (discoveryLabel s j,v)
  have hroute : ErasedRoute V (fun x => (η x).2) erased x.val y.val :=
    hsel.elim route_of_selectedExteriorPorts (fun h => (route_of_selectedExteriorPorts h).reverse V)
  have hreport := stoppedTranscript_report cutoff (root r) (root t) normal K hc (fun x => (η x).1)
  have hr := midpointStage_gapReaches V cutoff (root r) (root t) normal K hc flags η hfield hreport
    hintact h hfit i u false a hi
  have ht := midpointStage_gapReaches V cutoff (root r) (root t) normal K hc flags η hfield hreport
    hintact h hfit j v true b hj
  exact ⟨erased,x.val,y.val,hroute,hcore x.property,hcore y.property,hact,
    erased_mem_faceInspectionRegion root r t cutoff normal K hc _ x.property,
    erased_mem_faceInspectionRegion root r t cutoff normal K hc _ y.property,hr,ht⟩

theorem midpointLabel_surjective (lo₁ lo₂ : Site d) (normal : Fin d) (K : ℕ) :
    Function.Surjective (discoveryLabel (initial lo₁ lo₂ normal K)) := by
  intro a
  let s := initial lo₁ lo₂ normal K
  let j : StageScans s := ⟨a.val, by
    simpa only [s,SearchState.idealSize,initial,List.length_nil,Nat.zero_add] using a.isLt⟩
  exact ⟨j,Fin.ext (by simp [discoveryLabel,s,initial,j])⟩

theorem stage_midpointSlot (lo₁ lo₂ : Site d) (normal : Fin d) (K : ℕ)
    (i : StageScans (initial lo₁ lo₂ normal K)) :
    ∃ second upper, (stageTreeAddress _ i).1 = midpointSlot second upper := by
  have h : (stageTreeAddress _ i).1 < 4 := (stageTreeAddress_bounds _ i).1
  have hh : (stageTreeAddress _ i).1 = 0 ∨ (stageTreeAddress _ i).1 = 1 ∨
    (stageTreeAddress _ i).1 = 2 ∨ (stageTreeAddress _ i).1 = 3 := by omega
  rcases hh with h | h | h | h
  · exact ⟨false,false,h⟩
  · exact ⟨false,true,h⟩
  · exact ⟨true,false,h⟩
  · exact ⟨true,true,h⟩

/-- Every selected extra route on an intact retained report is either
a same-root forcing event or an oriented pair in the common-label
count. The selected order of the two ports is immaterial in the latter. -/
theorem selected_midpoint_exterior_cases {R : Type*} [Fintype R]
    (V : CutVolume d) (core : Finset (Site d)) (root : R → Site d) (r t : R)
    (cutoff : ℕ) (normal : Fin d) (K : ℕ) (hc : 1 < cutoff)
    (η : Site d → Bool × Matching d)
    (hfield : ∀ x, (η x).1 = false → (η x).2 = Matching.straight d) :
    let s := initial (root r) (root t) normal K
    let flags := stoppedTranscript cutoff (root r) (root t) normal K hc (fun x => (η x).1)
    let erased := transcriptErased cutoff s flags
    let ω := fun x => (η x).2
    ∀ (hintact : Intact V (transcriptFootprint cutoff s flags)) (hcore : erased ⊆ core)
      (h : CompleteFlags cutoff s flags) (hfit : erased ⊆ V.sites),
      let E := stagePortEquiv V cutoff s flags (by simp [s,initial]) h hfit
      let reg := stageRegistration E (midpointForestEdge cutoff (root r) (root t) normal K flags h)
      ∀ x y : V.PortAt, V.Active ω (.inl x) →
        selectedExteriorPorts V ω erased (fun a b => ¬reg a b) = some (x,y) →
        η ∈ midpointSelectedSameRoot V cutoff (root r) (root t) normal K hc
          (faceInspectionRegion root ((K+1)*cutoff+1)) ∨
        selectedAdaptiveCross V core root r t cutoff normal K hc η := by
  intro s flags erased ω hintact hcore h hfit E reg x y hact hsel
  have hr := route_of_selectedExteriorPorts hsel
  let a := E.symm ⟨x,hr.departure_mem_window V ω erased⟩
  let b := E.symm ⟨y,hr.reverse.departure_mem_window V ω erased⟩
  obtain ⟨i,hi⟩ := midpointLabel_surjective (root r) (root t) normal K a.1
  obtain ⟨j,hj⟩ := midpointLabel_surjective (root r) (root t) normal K b.1
  have hx : (E (discoveryLabel s i,a.2)).val = x := by
    rw [hi,Prod.eta]
    exact congrArg Subtype.val (E.apply_symm_apply _)
  have hy : (E (discoveryLabel s j,b.2)).val = y := by
    rw [hj,Prod.eta]
    exact congrArg Subtype.val (E.apply_symm_apply _)
  have hsel' : selectedExteriorPorts V ω erased (fun a b => ¬reg a b) =
      some ((E (discoveryLabel s i,a.2)).val,(E (discoveryLabel s j,b.2)).val) := by
    rwa [hx,hy]
  obtain ⟨ra,ua,hia⟩ := stage_midpointSlot (root r) (root t) normal K i
  obtain ⟨rb,ub,hjb⟩ := stage_midpointSlot (root r) (root t) normal K j
  by_cases he : ra = rb
  · refine Or.inl ⟨hfield,hintact,h,hfit,i,j,a.2,b.2,ra,ua,ub,hia,he.symm ▸ hjb,hsel',?_⟩
    exact erased_mem_faceInspectionRegion root r t cutoff normal K hc _ (E (discoveryLabel s j,b.2)).property
  · apply Or.inr
    cases ra <;> cases rb
    · contradiction
    · exact ⟨hintact,hcore,h,hfit,i,j,a.2,b.2,ua,ub,hia,hjb,hx.symm ▸ hact,Or.inl hsel'⟩
    · have hconn : Relation.ReflTransGen (V.Joined ω) (.inl x) (.inl y) := by
        obtain ⟨e,hx',hy'⟩ := hr
        have hconn := Affine.CutVolume.erased_link_connected V ω ω erased (fun _ _ _ => rfl) e
        rwa [hx',hy'] at hconn
      have hyact := active_connected hact hconn
      exact ⟨hintact,hcore,h,hfit,j,i,b.2,a.2,ub,ua,hjb,hia,hy.symm ▸ hyact,Or.inr hsel'⟩
    · contradiction

/-- The uniform multiplicity bound holds for the actual selected
reports across varying pair-specific registries. J retains the actual
oriented jump labels in the common retained network. -/
theorem selectedAdaptiveCross_card {R : Type*} [Fintype R] [DecidableEq R]
    (V : CutVolume d) (core : Finset (Site d)) (root : R → Site d) (plane : ℤ)
    (cutoff : ℕ) (normal : Fin d) (K : ℕ) (hc : 1 < cutoff)
    (η : Site d → Bool × Matching d)
    (hfield : ∀ x, (η x).1 = false → (η x).2 = Matching.straight d)
    (hinj : Function.Injective root) (hplane : ∀ r, root r normal = plane) :
    letI := Classical.propDecidable
    let region := faceInspectionRegion root ((K+1)*cutoff+1)
    (((Finset.univ : Finset R) ×ˢ Finset.univ).filter fun rt =>
      selectedAdaptiveCross V core root rt.1 rt.2 cutoff normal K hc η).card ≤
      ((2*d+1)^K)^2 *
        (selectedSamePathPairs V (fun x => (η x).2) core region).card := by
  dsimp only
  have hsub : (((Finset.univ : Finset R) ×ˢ Finset.univ).filter fun rt =>
      selectedAdaptiveCross V core root rt.1 rt.2 cutoff normal K hc η) ⊆
      ((Finset.univ : Finset R) ×ˢ Finset.univ).filter fun rt =>
        AdaptiveGapLink V (fun x => (η x).2) (fun x => (η x).1) core
          (faceInspectionRegion root ((K+1)*cutoff+1)) normal K (root rt.1) (root rt.2) := by
    intro rt h
    simp only [Finset.mem_filter] at h ⊢
    exact ⟨h.1,selectedAdaptiveCross_common V core root rt.1 rt.2 cutoff normal K hc η hfield h.2⟩
  apply (Finset.card_le_card hsub).trans
  have hh := adaptiveGapLink_card V (fun x => (η x).2) (fun x => (η x).1) core
    (faceInspectionRegion root ((K+1)*cutoff+1)) normal plane K root hinj hplane
  convert hh using 2
  congr 1
  ext rt
  simp [selectedSamePathPairs]

theorem normalized_selectedAdaptiveCross {R : Type*} [Fintype R] [DecidableEq R]
    (V : CutVolume d) (core : Finset (Site d)) (root : R → Site d) (plane : ℤ)
    (cutoff : ℕ) (normal : Fin d) (K : ℕ) (hc : 1 < cutoff)
    (η : Site d → Bool × Matching d)
    (hfield : ∀ x, (η x).1 = false → (η x).2 = Matching.straight d)
    (hinj : Function.Injective root) (hplane : ∀ r, root r normal = plane) :
    letI := Classical.propDecidable
    let region := faceInspectionRegion root ((K+1)*cutoff+1)
    let bad := ((Finset.univ : Finset R) ×ˢ Finset.univ).filter fun rt =>
      selectedAdaptiveCross V core root rt.1 rt.2 cutoff normal K hc η
    (bad.card : ℝ) / (Fintype.card R : ℝ)^2 ≤
      (((2*d+1)^K : ℕ) : ℝ)^2 *
        ((selectedSamePathPairs V (fun x => (η x).2) core region).card / (Fintype.card R : ℝ)^2) := by
  dsimp only
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact_mod_cast selectedAdaptiveCross_card V core root plane cutoff normal K hc η hfield hinj hplane

/-- Anneal the normalized adaptive face-pair count under the original
marked law. The two counts are evaluated on the same marked sample
and therefore need no independence of the adaptive selection. -/
theorem annealed_selectedAdaptiveCross {R : Type*} [Fintype R] [DecidableEq R]
    (V : CutVolume d) (core : (Site d → Bool × Matching d) → Finset (Site d)) (root : R → Site d) (plane : ℤ)
    (cutoff : ℕ) (normal : Fin d) (K : ℕ) (hc : 1 < cutoff) (p : ℝ)
    (hinj : Function.Injective root) (hplane : ∀ r, root r normal = plane) :
    letI := Classical.propDecidable
    let μ := Retention.markedEnvironmentLaw d p
    let region := faceInspectionRegion root ((K+1)*cutoff+1)
    let bad := fun η => ((Finset.univ : Finset R) ×ˢ Finset.univ).filter fun rt =>
      selectedAdaptiveCross V (core η) root rt.1 rt.2 cutoff normal K hc η
    (∫⁻ η, (bad η).card / (Fintype.card R : ℝ≥0∞)^2 ∂μ) ≤
      (((2*d+1)^K : ℕ) : ℝ≥0∞)^2 *
        ∫⁻ η, (selectedSamePathPairs V (fun x => (η x).2) (core η) region).card /
          (Fintype.card R : ℝ≥0∞)^2 ∂μ := by
  dsimp only
  have hfin : ((((2*d+1)^K : ℕ) : ℝ≥0∞)^2) ≠ ⊤ := by
    rw [← Nat.cast_pow]
    exact ENNReal.natCast_ne_top _
  rw [← lintegral_const_mul' _ _ hfin]
  apply lintegral_mono_ae
  filter_upwards [physical_blanks_straight d p] with η hfield
  rw [← mul_div_assoc]
  gcongr
  exact_mod_cast selectedAdaptiveCross_card V (core η) root plane cutoff normal K hc η hfield hinj hplane

end LorentzMirror.Affine.Raw
