import LorentzMirror.Affine.PaddedMarkedScore
import LorentzMirror.Affine.ChronologicalMarkedScore

open scoped Classical unitInterval

namespace LorentzMirror.Affine.Raw

open Moments Retention DirectedNetwork Affine.CutVolume

noncomputable section

variable {d B : ℕ} [NeZero B] {sites : Finset (Site d)}

set_option maxHeartbeats 1500000 in
/-- On the original marked good event the full padded ideal tree
reproduces both score observables at every booked truncation level. -/
theorem originalMarked_padded_scores
    (corners : MarkedSample sites × CutSample sites → Finset (Site d))
    (inside : ∀ z c, c ∈ corners z → CutVolume.cellSites c B ⊆ (sampleVolume sites z.2).sites)
    (cells : Finset (Site d)) (hcover : ∀ x ∈ sites, ∃ c ∈ cells, x ∈ CutVolume.cellSites c B)
    (cutoff n K : ℕ) (hc : 1 < cutoff) (hn : markedScanLength cutoff d K ≤ n)
    (w : MarkedRootSample sites) (hm : w ∈ finiteRootMarked sites) (F : Site d ⊕ ℕ → Bool)
    (draw : MatchingDraw d (Site d) (Fin (initialMarked w.2.val K).idealSize))
    (hdraw : sites.restrict (markedPhysicalDraw w.2.val F draw.1) = w.1.1)
    (ha : F ∉ activeDisagrees cutoff (initialMarked w.2.val K))
    (hfail : F ∉ idealFails cutoff (initialMarked w.2.val K))
    (hgap : w ∉ originalMarkedGapHit corners inside cells (K+1))
    (hext : w ∉ originalMarkedExteriorFailure cutoff K)
    (axis : Fin d) (p : I) (m : ℕ) (hmK : m+1 ≤ K)
    (k : ℕ) (hk : k ≤ m+1)
    (embed : (sampleVolume sites w.1.2).Dart ↪ ℕ)
    (rank : StagePort (initialMarked w.2.val K) ↪ ℕ)
    (source : StageLocalSource (initialMarked w.2.val K))
    (unused : StageForestTape (initialMarked w.2.val K) K)
    (fallback : StageScans (initialMarked w.2.val K)) :
    let V := sampleVolume sites w.1.2
    let s := initialMarked w.2.val K
    let η := extendMarkedTable w.1.1
    let ω := fun x => (η x).2
    let field := finiteMarkField w.1.1
    let flags := markedStoppedFlags cutoff w.2.val K field
    let core := V.retainedCore (profileEnvironment sites w.1.1) field (corners w.1) (inside w.1)
    let Q := markedReportOfDraw V cutoff n w.2.val K (F,draw)
    let S := V.signsOfCoins ω (fun q => source.1 (.inl (embed q.val.val.val)))
    let G := V.directed ω core (V.orientationFromSigns ω core S)
    let t := actualMarkedTree V cutoff n w.2.val K K rank embed
      (markedStage_address_length_le w.2.val K) (((F,draw),source),unused)
    Intact V (transcriptFootprint cutoff s flags) →
    ∃ x : V.Interior ω core, x.val = w.2 ∧
      bulkTrialAt V ω core S axis (p : ℝ) k w.2 = idealDecoratedEnergy p axis K k (by omega) t ∧
      remaining G (increment V ω core S axis (p : ℝ)) k x =
        (d : ℝ) * idealRootScore p axis k (IdealDecoratedTree.level (K+1) k (by omega) t) := by
  intro V s η ω field flags core Q S G t hi
  let raw := markedRootField w.2.val F
  have hsite (a : sites) : markedPhysicalDraw w.2.val F draw.1 a.val = w.1.1 a :=
    congrFun hdraw a
  have hflags : markedStoppedFlags cutoff w.2.val K raw = flags := by
    apply markedStoppedFlags_congr hc
    intro a haz
    have hv : a ∈ sites := (hi a haz).choose
    simpa [raw,markedPhysicalDraw,realizeMarkedSite,field,finiteMarkField,hv] using
      congrArg Prod.fst (hsite ⟨a,hv⟩)
  have h : CompleteFlags cutoff s flags := by
    rw [← hflags]
    exact markedStopped_complete_of_good cutoff w.2.val K n hc F hn ha hfail
  have hf : transcriptErased cutoff s flags ⊆ V.sites :=
    fun a ha => (hi a (Finset.mem_union_right _ ha)).choose
  have hb (a : sites) (ha : (w.1.1 a).1 = false) : (w.1.1 a).2 = Matching.straight d := by
    rw [← hsite a] at ha ⊢
    change raw a.val = false at ha
    simp [markedPhysicalDraw,realizeMarkedSite,show markedRootField w.2.val F a.val = false from ha]
  have hω : ω = profileEnvironment sites w.1.1 := by
    funext a
    by_cases hv : a ∈ sites <;> simp [ω,η,extendMarkedTable,profileEnvironment,hv]
  obtain ⟨hre,hai,hce,hr,hchildren⟩ :=
    originalMarked_chronological_gates corners inside cells hcover cutoff K hc w hm hb hgap hext axis p hi h hf
  obtain ⟨_,_,hmat,hwait⟩ := originalMarked_numbered_data cutoff n K hc hn w F draw hdraw ha hi h
  let C := transcriptErased cutoff s flags
  let E := stagePortEquiv V cutoff s flags (by simp [s,initialMarked]) h hf
  let edge := markedStageEdge w.2.val K
  have hact : ∀ a : registeredPorts V C, V.Active ω (.inl a.val) := by rwa [hω]
  have hcert : ∀ a b, edge a b → ErasedRoute V ω C (E a).val (E b).val := by rwa [hω]
  have hreport : selectedExteriorPorts V ω C (fun a b => ¬stageRegistration E edge a b) = none := by
    rwa [hω]
  have ht (a) : E (stageTurn Q.2.2 a) = registeredTurn V ω C (E a) := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change Q.2.2 a.1 a.2 = ω (forestSite cutoff s flags a.1) a.2
      rw [hmat,hω]
  let q : StagePort s := (markedRootLabel w.2.val K,(axis,true))
  let j := coreJumpAt (ω := ω) core (E q).val (hre (E q).property) (hact (E q))
  let x : V.Interior ω core := ⟨(E q).val.1,⟨j,rfl⟩⟩
  have hx : x.val = w.2 := by
    apply Subtype.ext
    change (E q).val.1.val = w.2.val
    rw [stagePortEquiv_site]
    simp [q,markedRootLabel,forestSite,replay_discoveries_eq_acceptedRays,s,initialMarked]
  obtain ⟨f,hframe,he,hl,hs,hmf⟩ :=
    originalMarked_frame_success corners inside cells hcover cutoff n K hc hn w hm F draw hdraw
      ha hgap hext axis hi h hf
  have hsf : V.scatter f.val.environment = V.scatter ω := by rwa [hω]
  have hout := paddedMarkedScore_original V cutoff w.2.val K flags h hf η core hre hact axis p
    f he hl hsf rank embed source (waitingPrefix _ (Adaptive.answer (query cutoff s) F)) unused fallback
    (hwait h) m hmK k hk (by rwa [hmf]) hcert hreport (hchildren S) x (congrArg Subtype.val hx)
  refine ⟨x,hx,?_⟩
  have htape : t = decodeMarkedForest w.2.val K K
    ((f.val.matching (markedRootLabel w.2.val K),
      fun v => stagePairTapeForFrame rank embed (some f) source (markedRootLabel w.2.val K,v)),
      paddedStageForest K (markedStage_address_length_le w.2.val K)
        (waitingPrefix _ (Adaptive.answer (query cutoff s) F),
          fun j => (f.val.matching (discoveryLabel s j),
            fun v => stagePairTapeForFrame rank embed (some f) source (discoveryLabel s j,v))) unused) := by
    unfold t actualMarkedTree markedStageData
    dsimp only
    rw [hframe,hmf]
  rw [htape]
  exact ⟨(congrArg (bulkTrialAt V ω core S axis (p : ℝ) k) hx).symm.trans hout.1,hout.2⟩

end
end LorentzMirror.Affine.Raw
