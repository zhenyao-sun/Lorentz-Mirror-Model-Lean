import LorentzMirror.Affine.OriginalGapDefect
import LorentzMirror.Affine.MarkedStageGapWalk
import LorentzMirror.Affine.MarkedBulkSampling

open MeasureTheory ProbabilityTheory Set
open scoped Classical BigOperators ENNReal unitInterval

namespace LorentzMirror.Affine.Raw

open Moments Retention

noncomputable section

variable {d B : ℕ} [NeZero B] {sites : Finset (Site d)}

/-- Charge a sampled marked vertex to a common physical defect in its
mark-gap ball. Reversing the actual walk charges at most the same
bounded number of roots per defective mark. -/
def originalMarkedGapHit
    (corners : MarkedSample sites × CutSample sites → Finset (Site d))
    (inside : ∀ z c, c ∈ corners z → CutVolume.cellSites c B ⊆ (sampleVolume sites z.2).sites)
    (cells : Finset (Site d)) (K : ℕ) : Set (MarkedRootSample sites) :=
  {w | (w.1.1 w.2).1 = true ∧ ∃ c ∈ cells, ∃ x ∈ cellGapDefectLabels corners inside c w.1,
    ∃ r : (markGapGraph (sampleVolume sites w.1.2) (finiteMarkField w.1.1)).Walk w.2 x,
      r.length ≤ K}

/-- A defective label in the actual completed marked-root report
forces a hit in the common finite set counted by the original
conditioned sampler. This includes the marked root itself. -/
theorem markedReport_erased_defect_gapHit
    (corners : MarkedSample sites × CutSample sites → Finset (Site d))
    (inside : ∀ z c, c ∈ corners z → CutVolume.cellSites c B ⊆ (sampleVolume sites z.2).sites)
    (cells : Finset (Site d)) (K cutoff : ℕ) (hc : 1 < cutoff)
    (w : MarkedRootSample sites) (hm : w ∈ finiteRootMarked sites)
    (flags : List Bool) (hcover : ∀ x ∈ sites, ∃ c ∈ cells, x ∈ CutVolume.cellSites c B) :
    let V := sampleVolume sites w.1.2
    let s := initialMarked w.2.val K
    let field := finiteMarkField w.1.1
    let erased := transcriptErased cutoff s flags
    let ω := profileEnvironment sites w.1.1
    PhysicalReport (query cutoff s) field flags →
    Intact V (transcriptFootprint cutoff s flags) →
    CompleteFlags cutoff s flags → erased ⊆ V.sites →
    ∀ x : VolumeSite V, x.val ∈ erased →
      (x.val ∉ V.retainedCore ω field (corners w.1) (inside w.1) ∨
        ∃ v : Port d, ¬ V.Active ω (.inl (x,v))) →
      w ∈ originalMarkedGapHit corners inside cells (K+1) := by
  intro V s field erased ω hr hintact h hfit x hx hdef
  have hs : x.val ∈ sites := x.property
  have hrm : field w.2.val = true := by
    simpa [field,finiteMarkField,w.2.property,finiteRootMarked] using hm
  have hmark : field x.val = true :=
    physical_report_discoveries_marked cutoff s field flags
      (by simpa [s,initialMarked] using hrm) hr x.val (List.mem_toFinset.mp hx)
  obtain ⟨c,hc',hxc⟩ := hcover x.val hs
  have hbad : x ∈ cellGapDefectLabels corners inside c w.1 := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_filter.mpr ⟨hxc,hmark,?_⟩⟩
    rcases hdef with ho | ⟨v,hv⟩
    · exact Or.inl ho
    · exact Or.inr ⟨hs,v,hv⟩
  refine ⟨hm,c,hc',x,hbad,?_⟩
  by_cases he : x = w.2
  · let walk : (markGapGraph V field).Walk (w.2 : VolumeSite V) x :=
      (SimpleGraph.Walk.nil : (markGapGraph V field).Walk (w.2 : VolumeSite V) w.2).copy rfl he.symm
    have hlen : walk.length ≤ K+1 := by
      exact (SimpleGraph.Walk.length_copy
        (SimpleGraph.Walk.nil : (markGapGraph V field).Walk (w.2 : VolumeSite V) w.2) rfl he.symm).le.trans
          (Nat.zero_le _)
    exact ⟨walk,hlen⟩
  · have hd : 0 < d := by
      by_contra! ho
      have hno : d = 0 := by omega
      subst d
      have hh : x.val = w.2.val := by funext i; exact Fin.elim0 i
      exact he (Subtype.ext hh)
    let v : Port d := (⟨0,hd⟩,true)
    let E := stagePortEquiv V cutoff s flags (by simp [s,initialMarked]) h hfit
    let q := E.symm ⟨(x,v),hx⟩
    have hq : (E q).val.1 = x := congrArg (fun a : registeredPorts V erased => a.val.1)
      (E.apply_symm_apply _)
    have hp : q.1.val ≠ 0 := by
      intro hq0
      have hsite := stagePortEquiv_site V cutoff s flags (by simp [s,initialMarked]) h hfit q
      rw [hq] at hsite
      have hval : x.val = w.2.val := by
        rw [hsite]
        simp [forestSite,hq0,replay_discoveries_eq_acceptedRays,s,initialMarked]
      exact he (Subtype.ext hval)
    have hqbound := q.1.isLt
    change q.1.val < 1 + (forestPlan s.discoveries.length s.idealRoots).length at hqbound
    let i : StageScans s := ⟨q.1.val-1,by omega⟩
    have hi : discoveryLabel s i = q.1 := by
      apply Fin.ext
      change s.discoveries.length+(q.1.val-1) = q.1.val
      rw [show s.discoveries.length = 1 by simp [s,initialMarked]]
      omega
    obtain ⟨path,hpath⟩ := markedStage_gapWalk V cutoff w.2 K hc flags field hrm hr hintact h hfit i q.2
    have heq : (E (discoveryLabel s i,q.2)).val.1 = x := by rw [hi,Prod.eta,hq]
    let walk : (markGapGraph V field).Walk (w.2 : VolumeSite V) x := path.copy rfl heq
    have hlen : walk.length ≤ K+1 :=
      (SimpleGraph.Walk.length_copy path rfl heq).le.trans hpath
    exact ⟨walk,hlen⟩

/-- The charged count keeps the exact denominator of the uniform
physical vertex conditioned on being marked. The numerator is the
same original post-cut defect expectation as on the face. -/
theorem integral_originalMarkedGapHit_le [Nonempty sites]
    (p : ℝ) (rate : I) (hp : 0 < p) (hp1 : p ≤ 1)
    (corners : MarkedSample sites × CutSample sites → Finset (Site d))
    (inside : ∀ z c, c ∈ corners z → CutVolume.cellSites c B ⊆ (sampleVolume sites z.2).sites)
    (cells : Finset (Site d)) (hcell : ∀ c ∈ cells, CutVolume.cellSites c B ⊆ sites) (K : ℕ) :
    let A := originalMarkedGapHit corners inside cells K
    (∫ w, A.indicator (1 : MarkedRootSample sites → ℝ) w
      ∂cond (finiteRootLaw sites p rate) (finiteRootMarked sites)) ≤
      (((2*d+1)^K : ℕ) : ℝ) *
        (∑ c ∈ cells, ∫ z, physicalCellDefects corners inside c z ∂markedFiniteLaw sites p rate) /
        (p*sites.card) := by
  intro A
  let f := A.indicator (1 : MarkedRootSample sites → ℝ)
  let μ := markedFiniteLaw sites p rate
  let : IsProbabilityMeasure μ := by unfold μ markedFiniteLaw; infer_instance
  have hf (w : MarkedRootSample sites) (hw : w ∉ finiteRootMarked sites) : f w = 0 := by
    exact Set.indicator_of_notMem (fun ha => hw ha.1) _
  rw [integral_conditioned_finiteRoot sites p rate hp hp1 f hf]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← integral_finsetSum _ (fun _ _ => Integrable.of_finite), ← integral_const_mul]
  apply integral_mono Integrable.of_finite Integrable.of_finite
  intro z
  let V := sampleVolume sites z.2
  let field := finiteMarkField z.1
  let bad := cells.biUnion fun c => cellGapDefectLabels corners inside c z
  let roots := bad.biUnion fun x => markGapBall V field x K
  let hit := Finset.univ.filter (fun r : sites => (z,r) ∈ A)
  have hhit : hit ⊆ roots := by
    intro y hy
    obtain ⟨_,c,hc,x,hx,path,hpath⟩ := (Finset.mem_filter.mp hy).2
    apply Finset.mem_biUnion.mpr
    refine ⟨x,Finset.mem_biUnion.mpr ⟨c,hc,hx⟩,?_⟩
    exact markGapBall_mono V field x ((SimpleGraph.Walk.length_reverse path).le.trans hpath)
      (markGapBall_walk V field path.reverse)
  have hroots : roots.card ≤ (2*d+1)^K * bad.card := by
    apply Finset.card_biUnion_le.trans
    calc
      _ ≤ ∑ x ∈ bad, (2*d+1)^K := Finset.sum_le_sum fun x _ => markGapBall_card V field x K
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,mul_comm]; rfl
  have hbad : (bad.card : ℝ) ≤ ∑ c ∈ cells, physicalCellDefects corners inside c z := by
    calc
      _ ≤ ((∑ c ∈ cells, (cellGapDefectLabels corners inside c z).card : ℕ) : ℝ) :=
        Nat.cast_le.mpr Finset.card_biUnion_le
      _ = _ := by
        push_cast
        exact Finset.sum_congr rfl fun c hc => cellGapDefectLabels_card corners inside c (hcell c hc) z
  have hsum : ∑ r : sites, f (z,r) = (hit.card : ℝ) := by
    rw [Finset.card_filter,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro r _
    by_cases hr : (z,r) ∈ A <;> simp [f,hit,hr]
  change ∑ r : sites, f (z,r) ≤ _
  rw [hsum]
  exact (Nat.cast_le.mpr ((Finset.card_le_card hhit).trans hroots)).trans
    (by push_cast; exact mul_le_mul_of_nonneg_left hbad (by positivity))

end
end LorentzMirror.Affine.Raw
