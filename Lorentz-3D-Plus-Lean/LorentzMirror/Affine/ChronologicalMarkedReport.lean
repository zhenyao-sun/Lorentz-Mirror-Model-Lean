import LorentzMirror.Affine.MarkedExteriorAveraging
import LorentzMirror.Affine.StageMarkedScore
import LorentzMirror.Affine.FiniteMidpointFrame

open scoped Classical unitInterval

namespace LorentzMirror.Affine.Raw

open Moments Retention

noncomputable section

variable {d : ℕ}

/-- The actual tagged sample forces only the reserved root flag.
Its matching still comes from the latent uniform matching field. -/
def markedPhysicalDraw (root : Site d) (F : Site d ⊕ ℕ → Bool)
    (latent : Site d → Matching d) (x : Site d) : Bool × Matching d :=
  realizeMarkedSite (markedRootField root F x,latent x)

/-- The finite tagged report uses the same numbered stage seeds as the
ideal forest, including the root seed at stage zero. -/
def markedReportOfDraw (V : CutVolume d) (cutoff n : ℕ) (root : Site d) (K : ℕ)
    (z : (Site d ⊕ ℕ → Bool) × MatchingDraw d (Site d) (Fin (initialMarked root K).idealSize)) :
    MidpointFrameReport V (initialMarked root K) :=
  let s := initialMarked root K
  let hist := fun F => Adaptive.history (query cutoff s) F n
  (stopFlags cutoff s (hist z.1),fun a => (markedPhysicalDraw root z.1 z.2.1 a.val).2,
    shareSeeds {F | CompleteFlags cutoff s (hist F)} (fun F => forestSite cutoff s (hist F)) z.1 z.2)

/-- The numbered finite report reads the actual stopped flags, physical
scatter table and shared stage matching on an intact successful replay.
The cut field and orientation coins are absent from this identity. -/
theorem markedReportOfDraw_actual (V : CutVolume d) (cutoff n : ℕ) (root : Site d) (K : ℕ)
    (hc : 1 < cutoff) (hn : markedScanLength cutoff d K ≤ n)
    (F : Site d ⊕ ℕ → Bool) (draw : MatchingDraw d (Site d) (Fin (initialMarked root K).idealSize))
    (ha : F ∉ activeDisagrees cutoff (initialMarked root K)) :
    let s := initialMarked root K
    let flags := markedStoppedFlags cutoff root K (markedRootField root F)
    let ω := fun x => (markedPhysicalDraw root F draw.1 x).2
    CompleteFlags cutoff s flags →
      markedReportOfDraw V cutoff n root K (F,draw) =
        (flags,(fun a : V.sites => ω a.val),
          shareSeeds {f | CompleteFlags cutoff s f} (forestSite cutoff s) flags draw) := by
  intro s flags ω h
  let tape := Adaptive.history (query cutoff s) F n
  have hflags : flags = stopFlags cutoff s tape := markedStoppedFlags_eq_numbered cutoff root K n hc F hn ha
  have hReplay : replay cutoff s tape = replay cutoff s flags :=
    (replay_stopFlags cutoff s tape).symm.trans (congrArg (replay cutoff s) hflags.symm)
  have ht : CompleteFlags cutoff s tape := by simpa only [CompleteFlags,hReplay] using h
  have hm : shareSeeds {f | CompleteFlags cutoff s f} (forestSite cutoff s) tape draw =
      shareSeeds {f | CompleteFlags cutoff s f} (forestSite cutoff s) flags draw := by
    funext j
    simp only [shareSeeds,Set.mem_setOf_eq,if_pos ht,if_pos h,forestSite,hReplay]
  change (stopFlags cutoff s tape, (fun a : V.sites => ω a.val),
    shareSeeds {f | CompleteFlags cutoff s f} (forestSite cutoff s) tape draw) =
      (flags,(fun a : V.sites => ω a.val),shareSeeds {f | CompleteFlags cutoff s f} (forestSite cutoff s) flags draw)
  rw [← hflags,hm]

variable {B : ℕ} [NeZero B] {sites : Finset (Site d)}

/-- Off the actual gap and selected exterior events on the original
sample, the marked chronology has retained active ports, exactly the
registered physical routes and every child flight. -/
theorem originalMarked_chronological_gates
    (corners : MarkedSample sites × CutSample sites → Finset (Site d))
    (inside : ∀ z c, c ∈ corners z → CutVolume.cellSites c B ⊆ (sampleVolume sites z.2).sites)
    (cells : Finset (Site d)) (hcover : ∀ x ∈ sites, ∃ c ∈ cells, x ∈ CutVolume.cellSites c B)
    (cutoff K : ℕ) (hc : 1 < cutoff) (w : MarkedRootSample sites) (hm : w ∈ finiteRootMarked sites)
    (hblank : ∀ x : sites, (w.1.1 x).1 = false → (w.1.1 x).2 = Matching.straight d)
    (hgap : w ∉ originalMarkedGapHit corners inside cells (K+1))
    (hext : w ∉ originalMarkedExteriorFailure cutoff K) (axis : Fin d) (p : ℝ) :
    let V := sampleVolume sites w.1.2
    let s := initialMarked w.2.val K
    let η := extendMarkedTable w.1.1
    let field := finiteMarkField w.1.1
    let ω := profileEnvironment sites w.1.1
    let flags := markedStoppedFlags cutoff w.2.val K field
    let erased := transcriptErased cutoff s flags
    let core := V.retainedCore ω field (corners w.1) (inside w.1)
    Intact V (transcriptFootprint cutoff s flags) →
    ∀ (h : CompleteFlags cutoff s flags) (hfit : erased ⊆ V.sites),
      let E := stagePortEquiv V cutoff s flags (by simp [s,initialMarked]) h hfit
      let edge := markedStageEdge w.2.val K
      erased ⊆ core ∧ (∀ a : registeredPorts V erased, V.Active ω (.inl a.val)) ∧
        (∀ a b, edge a b → ErasedRoute V ω erased (E a).val (E b).val) ∧
          selectedExteriorPorts V ω erased (fun a b => ¬stageRegistration E edge a b) = none ∧
          ∀ (S : V.PathSigns (fun x => (η x).2)) (i : StageScans s),
            PhysicalTranscriptChild V η core S axis p (acceptedStageTask cutoff s flags h i) := by
  intro V s η field ω flags erased core hi h hfit E edge
  have hη₁ : (fun x => (η x).1) = field := by
    funext x
    by_cases hx : x ∈ sites <;> simp [η,field,extendMarkedTable,finiteMarkField,hx]
  have hη₂ : (fun x => (η x).2) = ω := by
    funext x
    by_cases hx : x ∈ sites <;> simp [η,ω,extendMarkedTable,profileEnvironment,hx]
  have hroot : (η w.2.val).1 = true := by
    simpa [η,extendMarkedTable,w.2.property,finiteRootMarked] using hm
  have hdefault (x : Site d) (hx : (η x).1 = false) : (η x).2 = Matching.straight d := by
    by_cases hs : x ∈ sites
    · simpa [η,extendMarkedTable,hs] using hblank ⟨x,hs⟩ (by simpa [η,extendMarkedTable,hs] using hx)
    · simp [η,extendMarkedTable,hs]
  have hr : PhysicalReport (query cutoff s) (fun x => (η x).1) flags := by
    rw [hη₁]
    exact markedStoppedFlags_report cutoff w.2.val K field
  obtain ⟨hre,ha⟩ := markedStopped_retained_active corners inside cells hcover cutoff K hc w hm hgap hi h
  have hac (a : V.PortAt) (ha' : a.1.val ∈ erased) : V.Active (fun x => (η x).2) (.inl a) := by
    rw [hη₂]
    exact ha ⟨a,ha'⟩
  have hcert (a b) (hb : edge a b) : ErasedRoute V ω erased (E a).val (E b).val := by
    rw [← hη₂]
    exact markedStageEdge_route V cutoff w.2.val K hc flags h η hroot hdefault hr hi hfit hac axis a b hb
  have hframe : extendFlags V (fun x : V.sites => (η x.val).1) = field := by
    funext x
    by_cases hs : x ∈ sites <;> simp [V,sampleVolume,η,field,extendFlags,extendMarkedTable,finiteMarkField,hs]
  have hx : selectedExteriorPorts V ω erased (fun a b => ¬stageRegistration E edge a b) = none := by
    by_contra hn
    have hs : (selectedExteriorPorts V ω erased (fun a b => ¬stageRegistration E edge a b)).isSome :=
      Option.isSome_iff_ne_none.mpr hn
    apply hext
    change markedExteriorTest V w.2 cutoff K (extendFlags V (fun x => (η x.val).1)) (fun x => (η x).2)
    rw [hframe,hη₂]
    have hroot' : field w.2.val = true := (congrFun hη₁ _).symm.trans hroot
    exact ⟨hroot',hi,h,hfit,hcert,hs⟩
  refine ⟨hre,ha,hcert,hx,?_⟩
  intro S i
  have hcore (x : Site d) (hx : x ∈ core) : (η x).1 = true := by
    rw [show (η x).1 = field x from congrFun hη₁ x]
    simp only [core,CutVolume.retainedCore,Finset.mem_filter] at hx
    exact hx.2.1
  exact markedRoot_physical_hits V cutoff w.2.val K hc flags η hi hdefault hr
    core hcore hre hac S axis p _ (acceptedStageTask_accepted cutoff s flags h i)

/-- On an intact original tagged report the numbered waits and stage
matchings are those at the actual accepted physical children. This
includes the matching at the reserved root, with no conditioning on
the subsequent exterior test or trail signs. -/
theorem originalMarked_numbered_data
    (cutoff n K : ℕ) (hc : 1 < cutoff) (hn : markedScanLength cutoff d K ≤ n)
    (w : MarkedRootSample sites) (F : Site d ⊕ ℕ → Bool)
    (draw : MatchingDraw d (Site d) (Fin (initialMarked w.2.val K).idealSize))
    (hdraw : sites.restrict (markedPhysicalDraw w.2.val F draw.1) = w.1.1)
    (ha : F ∉ activeDisagrees cutoff (initialMarked w.2.val K)) :
    let V := sampleVolume sites w.1.2
    let s := initialMarked w.2.val K
    let field := finiteMarkField w.1.1
    let ω := profileEnvironment sites w.1.1
    let flags := markedStoppedFlags cutoff w.2.val K field
    let Q := markedReportOfDraw V cutoff n w.2.val K (F,draw)
    Intact V (transcriptFootprint cutoff s flags) →
      CompleteFlags cutoff s flags →
      Q.1 = flags ∧ (∀ x : V.sites, Q.2.1 x = ω x.val) ∧
      (∀ j, Q.2.2 j = ω (forestSite cutoff s flags j)) ∧
      ∀ (h : CompleteFlags cutoff s flags) (i : StageScans s),
        (acceptedStageTask cutoff s flags h i).distance =
          waitingPrefix _ (Adaptive.answer (query cutoff s) F) i + 1 := by
  intro V s field ω flags Q hi h
  let raw := markedRootField w.2.val F
  let η := markedPhysicalDraw w.2.val F draw.1
  have hsite (x : Site d) (hx : x ∈ V.sites) : η x = w.1.1 ⟨x,hx⟩ :=
    congrFun hdraw ⟨x,hx⟩
  have hflags : markedStoppedFlags cutoff w.2.val K raw = flags := by
    apply markedStoppedFlags_congr hc
    intro x hx
    have hV : x ∈ sites := (hi x hx).choose
    simpa [raw,η,markedPhysicalDraw,realizeMarkedSite,field,finiteMarkField,hV] using
      congrArg Prod.fst (hsite x hV)
  have hQ : Q = (flags,(fun a : V.sites => (η a.val).2),
      shareSeeds {f | CompleteFlags cutoff s f} (forestSite cutoff s) flags draw) := by
    have he := markedReportOfDraw_actual V cutoff n w.2.val K hc hn F draw ha
    rw [show markedStoppedFlags cutoff w.2.val K (markedRootField w.2.val F) = flags from hflags] at he
    exact he h
  refine ⟨congrArg Prod.fst hQ,?_,?_,?_⟩
  · intro x
    rw [hQ]
    have hx : x.val ∈ sites := x.property
    simpa [ω,profileEnvironment,hx] using congrArg Prod.snd (hsite x.val x.property)
  · intro j
    rw [hQ]
    have hmark (x : Site d) (hx : x ∈ s.discoveries) : raw x = true := by
      have hx' : x = w.2.val := by simpa [s,initialMarked] using hx
      simp [hx',raw,markedRootField]
    have hreport : PhysicalReport (query cutoff s) raw flags := by
      rw [← hflags]
      exact markedStoppedFlags_report cutoff w.2.val K raw
    have hmatch := forestMatching_eq_physical cutoff s flags h raw hmark hreport draw.1 draw.2 j
    have hj : forestSite cutoff s flags j ∈ V.sites := by
      apply (hi _ (Finset.mem_union_right _ _)).choose
      unfold transcriptErased
      exact List.mem_toFinset.mpr (by rw [forestSite_on_complete h j]; exact List.getElem_mem _)
    have hs : forestSite cutoff s flags j ∈ sites := hj
    exact hmatch.trans (by simpa [η,ω,raw,markedPhysicalDraw,profileEnvironment,hs] using congrArg Prod.snd (hsite _ hj))
  · have hs := markedStopped_numbered_distance cutoff w.2.val K n hc F hn ha
    rw [show markedStoppedFlags cutoff w.2.val K (markedRootField w.2.val F) = flags from hflags] at hs
    exact hs

end
end LorentzMirror.Affine.Raw
