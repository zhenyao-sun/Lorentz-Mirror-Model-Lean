import LorentzMirror.Escape.Retention.ActualWitnessEligibleSelection
import LorentzMirror.Escape.RootLate.ActualRootCompletion
import LorentzMirror.Escape.RootLate.ActualRootCellTests
import LorentzMirror.Escape.RootLate.ContactPathTail

namespace LorentzMirror.Retention.ClippedProbeScale

open LorentzMirror.Escape.RootLate LorentzMirror.Escape.Coefficient
open LorentzMirror.Moments LorentzMirror.Moments.CutVolume
open scoped Classical

variable {n : ℕ}

local instance (p : ℝ) : NeZero (box p) := ⟨by obtain ⟨j,hj⟩ := odd_box p; omega⟩

theorem trimmedFlags_eq_of_rootReport_eq {d : ℕ} {ambient : Finset (Site d)}
    {η ξ : MarkedEnvironment d}
    (hr : rootInactiveReport ambient η = rootInactiveReport ambient ξ)
    (hη : ∀ x ∉ ambient, (η x).1 = false) (hξ : ∀ x ∉ ambient, (ξ x).1 = false) :
    ∀ x, (η x).1 = (ξ x).1 := by
  intro x
  by_cases hx : x ∈ ambient
  · exact congrFun (congrArg Prod.fst hr) ⟨x,hx⟩
  · exact (hη x hx).trans (hξ x hx).symm

theorem sourceWitnessCellGood_congr_report {p c : ℝ} {V : CutVolume (n+3)}
    (hcut : ∀ b, V.cut b = false) (origin y : Site (n+3))
    {η ξ : MarkedEnvironment (n+3)} (hr : rootInactiveReport V.sites η = rootInactiveReport V.sites ξ) :
    sourceWitnessCellGood p c V origin η y ↔ sourceWitnessCellGood p c V origin ξ y := by
  classical
  have hflags (z : Site (n+3)) (hz : z ∈ V.sites) : (η z).1 = (ξ z).1 :=
    congrFun (congrArg Prod.fst hr) ⟨z,hz⟩
  unfold sourceWitnessCellGood
  apply exists_congr
  intro hx
  have hmarked := markedExpansionException_congr_flags p c V _ hx (matchingField η)
    (V.sites.restrict η) (V.sites.restrict ξ) (fun z _ hz => hflags z hz)
  have hlines := V.actualCompleteLines_eq_of_rootReport_eq hx hcut hr
  refine and_congr (not_congr (physicalFirstLocalFailure_congr V.sites origin y p hx (fun z hz =>
    hflags z (Finset.mem_inter.mp hz).2))) ?_
  refine and_congr ?_ (not_congr ?_)
  · simp only [rootSliceFails,hlines]
  · simpa only [markedExpansionException,hlines] using hmarked

theorem quietWitnessSlice_congr_report {p : ℝ} {V : CutVolume (n+3)}
    (hcut : ∀ b, V.cut b = false) {origin x : Site (n+3)}
    {hc : cellSites (witnessCellCorner origin (box p) x) (box p) ⊆ V.sites}
    {η ξ : MarkedEnvironment (n+3)} {plane : WitnessPlaneSpec n (box p)}
    (hr : rootInactiveReport V.sites η = rootInactiveReport V.sites ξ)
    (hf : ∀ y, (η y).1 = (ξ y).1) :
    quietWitnessSlice p V origin x hc η plane ↔ quietWitnessSlice p V origin x hc ξ plane := by
  unfold quietWitnessSlice rootSliceFails
  rw [V.actualCompleteLines_eq_of_rootReport_eq hc hcut hr]
  apply and_congr_right
  intro _
  apply not_congr
  exact ⟨fullPlaneSpacingFailure_mono_flags _ _ _ _ (fun y hy => (hf y).symm ▸ hy),
    fullPlaneSpacingFailure_mono_flags _ _ _ _ (fun y hy => hf y ▸ hy)⟩

theorem LocalWitnessFamily_congr_report {p c : ℝ} {V : CutVolume (n+3)}
    (hcut : ∀ b, V.cut b = false) {origin : Site (n+3)}
    {s : ℕ} {S : Finset (Site (n+3))} {plane : S → WitnessPlaneSpec n (box p)} {tag : Fin 3}
    {η ξ : MarkedEnvironment (n+3)} (hr : rootInactiveReport V.sites η = rootInactiveReport V.sites ξ)
    (hf : ∀ y, (η y).1 = (ξ y).1) :
    η ∈ LocalWitnessFamily p c V origin s S plane tag ↔
      ξ ∈ LocalWitnessFamily p c V origin s S plane tag := by
  classical
  unfold LocalWitnessFamily
  split
  · rename_i hc
    split
    · simp only [Set.mem_iInter]
      apply forall_congr'
      intro j
      by_cases h₀ : tag = 0
      · rw [witnessLocalEvent,ite_eq_left h₀]
        exact physicalFirstLocalFailure_congr V.sites origin j.val p (hc j) (fun y _ => hf y)
      · by_cases h₁ : tag = 1
        · simp only [witnessLocalEvent,h₀,h₁,ite_false,ite_true,witnessSpacingEvent]
          exact ⟨fullPlaneSpacingFailure_mono_flags _ _ _ _ (fun y hy => (hf y).symm ▸ hy),
            fullPlaneSpacingFailure_mono_flags _ _ _ _ (fun y hy => hf y ▸ hy)⟩
        · simp only [witnessLocalEvent,h₀,h₁,ite_false,Set.mem_setOf_eq]
          have he := markedExpansionException_congr_flags p c V _ (hc j) (matchingField η)
            (V.sites.restrict η) (V.sites.restrict ξ) (fun y _ _ => hf y)
          have hm := V.actualCompleteLines_eq_of_rootReport_eq (hc j) hcut hr
          change markedExpansionException p c V _ _ (matchingField η) _ ↔
            markedExpansionException p c V _ _ (matchingField ξ) _
          simpa only [markedExpansionException,hm] using he
    · simp
  · simp

variable {d : ℕ} {outer : Finset (Site d)}

theorem matchingField_extendMarkedProfile (z : MarkedProfile outer d) :
    matchingField (extendMarkedProfile outer z) = profileEnvironment outer z :=
  extendMarkedProfile_matching outer z

theorem originalContactFairProfile_first (B : BoxOrientation outer ∅) (flags : ↥outer → Bool)
    (known : ↥outer → Port d → Option (Port d)) (hW : Nonempty (B.ActiveCompletions flags known))
    (origin : Site d) (width : ℕ)
    (Q : (B.physicalContactCompression flags known hW origin width).graph.AcyclicAssignments)
    (J : B.InactiveCompletions flags known) :
    (B.contactFairProfile flags known hW origin width (Q,J)).1 =
      B.physicalProfile flags known ((B.physicalContactAssignments flags known hW origin width).symm Q,J) := by
  let e := B.compressedCompletionsEquiv flags known hW
  let f := B.physicalContactAssignments flags known hW origin width
  change B.physicalProfile flags known (e.symm (e (f.symm Q)),J) =
    B.physicalProfile flags known (f.symm Q,J)
  rw [e.symm_apply_apply]

theorem trimmedPhysicalCompletion_blank (B : BoxOrientation outer ∅) (flags : ↥outer → Bool)
    (known : ↥outer → Port d → Option (Port d))
    (A : B.ActiveCompletions flags known) (J : B.InactiveCompletions flags known) :
    let η := extendMarkedProfile outer (B.physicalProfile flags known (A,J))
    ∀ y, (η y).1 = false → (η y).2 = Matching.straight d := by
  intro η y h
  by_cases hy : y ∈ outer
  · have he : η y = B.physicalProfile flags known (A,J) ⟨y,hy⟩ := dite_eq_left hy
    rw [he] at h ⊢
    have hr := B.physicalProfile_respectsMarks flags known (A,J) ⟨y,hy⟩
    exact hr.2 (hr.1.symm.trans h)
  · simp [η,extendMarkedProfile,hy]

end LorentzMirror.Retention.ClippedProbeScale
