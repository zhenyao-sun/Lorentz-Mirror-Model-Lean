import LorentzMirror.Homogenization.FiniteBoxAssigned
import LorentzMirror.Homogenization.JointFiniteScore
import LorentzMirror.Homogenization.RootedGraphStability

open scoped Classical

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments

variable {d : ℕ}

private theorem terminated_iff_namedCross (V : CutVolume d) (x : V.PortAt) :
    V.IsTerminated x ↔ namedCross (finiteBoxCut V) (.inl x.state) = .inr x.state := by
  rw [← show finiteDartName V (.inl x) = .inl x.state from rfl, ← finiteDartName_cross_boxCut]
  by_cases h : V.IsTerminated x <;> simp [CutVolume.cross,finiteDartName,h]

/-- The labelled sign of a corresponding oriented jump is unchanged by
grounding cuts outside a footprint containing the internal bonds. -/
theorem sharedPhysicalForward_extendCutFootprint (box : Finset (Site d)) (Q : Finset (PhysicalBond d))
    (hQ : internalBonds box ⊆ Q) (cut : PhysicalBond d → Bool) (ω : Environment d)
    (core : Finset (Site d)) (rank : State d → ℕ) (hr : Function.Injective rank)
    (bits : State d → Bool)
    (a : (CutVolume.mk box (extendCutFootprint Q (Q.restrict cut))).Jump ω core)
    (b : (CutVolume.mk box cut).Jump ω core)
    (hab : finiteDartName _ a.val.val = finiteDartName _ b.val.val) :
    let V₁ := CutVolume.mk box (extendCutFootprint Q (Q.restrict cut))
    let V₂ := CutVolume.mk box cut
    (V₁.orientationFromSigns ω core (sharedPhysicalPathSigns V₁ ω rank hr bits)).forward a =
      (V₂.orientationFromSigns ω core (sharedPhysicalPathSigns V₂ ω rank hr bits)).forward b := by
  let V₁ := CutVolume.mk box (extendCutFootprint Q (Q.restrict cut))
  let V₂ := CutVolume.mk box cut
  let start₁ := V₁.pathEntry ω a.val
  let m := (V₁.alternating ω ∅).length start₁
  obtain ⟨k,hkm,htrace⟩ := V₁.pathEntry_spec ω a.val
  obtain ⟨s₀,hs₀⟩ := V₁.emptyCore_jump_is_terminal ω start₁
  obtain ⟨t₀,ht₀⟩ := V₁.emptyCore_jump_is_terminal ω (V₁.reverseJump ω ∅ start₁)
  let s := s₀.val.state
  let t := t₀.val.state
  have hs : finiteDartName V₁ start₁.val.val = .inr s :=
    congrArg (fun e : V₁.Jump ω ∅ => finiteDartName V₁ e.val.val) hs₀
  have ht : finiteDartName V₁ (V₁.reverseJump ω ∅ start₁).val.val = .inr t :=
    congrArg (fun e : V₁.Jump ω ∅ => finiteDartName V₁ e.val.val) ht₀
  let x : V₂.PortAt := s₀.val
  have hx : x.state = s := rfl
  have hc : namedCross (finiteBoxCut V₁) = namedCross (finiteBoxCut V₂) :=
    namedCross_finiteBoxCut_extendCutFootprint box Q hQ cut
  have hsTerminal : V₂.IsTerminated x := by
    apply (terminated_iff_namedCross V₂ x).mpr
    rw [hx,← hc]
    exact (terminated_iff_namedCross V₁ s₀.val).mp s₀.property
  let start₂ := V₂.terminalJump ω ∅ ⟨x,hsTerminal⟩
  have hstart₂ : finiteDartName V₂ start₂.val.val = .inr s := rfl
  have hstep : namedStep ω (finiteBoxCut V₁) ∅ = namedStep ω (finiteBoxCut V₂) ∅ := by
    unfold namedStep
    rw [hc]
  have hretEq : namedReturn ω (finiteBoxCut V₁) ∅ (.inr s) =
      namedReturn ω (finiteBoxCut V₂) ∅ (.inr s) := by
    unfold namedReturn
    simp only [hstep]
  have hreturn := namedReturn_finiteBoxCut V₁ ω ∅ start₁
  rw [Finset.coe_empty,hs,ht] at hreturn
  have h1 := finiteDartName_iterate_boxCut V₁ ω ∅ start₁.val k
  rw [Finset.coe_empty,hs,htrace] at h1
  have h2 := h1.symm
  rw [hstep,hab] at h2
  exact (sharedPathForward_eq_of_namedBoxRoute V₁ ω core rank hr bits a start₁ s t k m
    hkm hs hreturn h1.symm).trans
      (sharedPathForward_eq_of_namedBoxRoute V₂ ω core rank hr bits b start₂ s t k m
        hkm hstart₂ (hretEq ▸ hreturn) h2).symm

/-- Every named graph coordinate in the finite test has the same
value on the raw and normalized cut input. -/
theorem finiteRootedGraphAt_extendCutFootprint (box : Finset (Site d))
    (Q : Finset (PhysicalBond d)) (hQ : internalBonds box ⊆ Q) (cut : PhysicalBond d → Bool)
    (ω : Environment d) (core : Finset (Site d)) (mark : Site d → Bool)
    (rank : State d → ℕ) (hr : Function.Injective rank) (bits : State d → Bool)
    (a : State d) (ha : physicalBond a ∈ Q) :
    let V₁ := CutVolume.mk box (extendCutFootprint Q (Q.restrict cut))
    let V₂ := CutVolume.mk box cut
    finiteRootedGraphAt V₁ ω (sharedPhysicalPathSigns V₁ ω rank hr bits) core mark a =
      finiteRootedGraphAt V₂ ω (sharedPhysicalPathSigns V₂ ω rank hr bits) core mark a := by
  let V₁ := CutVolume.mk box (extendCutFootprint Q (Q.restrict cut))
  let V₂ := CutVolume.mk box cut
  let s₁ := sharedPhysicalPathSigns V₁ ω rank hr bits
  let s₂ := sharedPhysicalPathSigns V₂ ω rank hr bits
  let H₁ := V₁.exposureBoxOrientation ω s₁
  let H₂ := V₂.exposureBoxOrientation ω s₂
  have hK := keptBonds_extendCutFootprint box Q hQ cut
  have hA : H₁.active a ↔ H₂.active a := by
    change (a.1 ∈ box ∧ Retention.Active ω
      (Retention.keptBonds box (cutSet (extendCutFootprint Q (Q.restrict cut)))) a) ↔
      (a.1 ∈ box ∧ Retention.Active ω (Retention.keptBonds box (cutSet cut)) a)
    rw [hK]
  have hF (h₁ : H₁.active a) (h₂ : H₂.active a) :
      ((V₁.orientationFromSigns ω box s₁).forward
        (V₁.elementaryJump ω (V₁.activeHalfDart ω ⟨a,h₁⟩))) =
      ((V₂.orientationFromSigns ω box s₂).forward
        (V₂.elementaryJump ω (V₂.activeHalfDart ω ⟨a,h₂⟩))) :=
    sharedPhysicalForward_extendCutFootprint box Q hQ cut ω box rank hr bits _ _ rfl
  have hO : H₁.outward a ↔ H₂.outward a := by
    constructor
    · rintro ⟨h,ho⟩
      exact ⟨hA.mp h,(hF h (hA.mp h)).symm.trans ho⟩
    · rintro ⟨h,ho⟩
      exact ⟨hA.mpr h,(hF (hA.mpr h) h).trans ho⟩
  have hc : V₁.cut (physicalBond a) = V₂.cut (physicalBond a) :=
    extendCutFootprint_agrees Q cut ha
  change finiteRootedGraphAt V₁ ω s₁ core mark a = finiteRootedGraphAt V₂ ω s₂ core mark a
  unfold finiteRootedGraphAt
  by_cases hs : a.1 ∈ box
  · rw [dite_eq_left hs,dite_eq_left hs]
    change (V₁.cut (physicalBond a),mark a.1,decide (H₁.active a),decide (H₁.outward a),_) =
      (V₂.cut (physicalBond a),mark a.1,decide (H₂.active a),decide (H₂.outward a),_)
    rw [hc,propext hA,propext hO]
    rfl
  · rw [dite_eq_right hs,dite_eq_right hs,hc]

/-- Cut localization preserves the complete first-return map on names,
including terminal departures and the length of each return. -/
theorem namedReturn_extendCutFootprint (box : Finset (Site d))
    (Q : Finset (PhysicalBond d)) (hQ : internalBonds box ⊆ Q) (cut : PhysicalBond d → Bool)
    (ω : Environment d) (core : Set (Site d)) :
    namedReturn ω (finiteBoxCut (CutVolume.mk box (extendCutFootprint Q (Q.restrict cut)))) core =
      namedReturn ω (finiteBoxCut (CutVolume.mk box cut)) core := by
  have hc : namedStep ω (finiteBoxCut (CutVolume.mk box (extendCutFootprint Q
      (Q.restrict cut)))) core = namedStep ω (finiteBoxCut (CutVolume.mk box cut)) core := by
    unfold namedStep
    rw [namedCross_finiteBoxCut_extendCutFootprint box Q hQ cut]
  funext a
  unfold namedReturn
  simp only [hc]

/-- Bounded named scans of the assigned path are preserved by cutting
the finite test down to its internal footprint. -/
theorem namedAssignedPrefix_extendCutFootprint (box : Finset (Site d))
    (Q : Finset (PhysicalBond d)) (hQ : internalBonds box ⊆ Q) (cut : PhysicalBond d → Bool)
    (ω : Environment d) (core : Set (Site d)) (a : PhysicalDart d) (n : ℕ) :
    tracePrefix (namedFirstReturnAssignedNext ω
      (finiteBoxCut (CutVolume.mk box (extendCutFootprint Q (Q.restrict cut)))) core) a n =
    tracePrefix (namedFirstReturnAssignedNext ω (finiteBoxCut (CutVolume.mk box cut)) core) a n := by
  have h : namedFirstReturnAssignedNext ω
      (finiteBoxCut (CutVolume.mk box (extendCutFootprint Q (Q.restrict cut)))) core =
        namedFirstReturnAssignedNext ω (finiteBoxCut (CutVolume.mk box cut)) core := by
    funext a
    unfold namedFirstReturnAssignedNext
    rw [namedReturn_extendCutFootprint box Q hQ cut ω core]
  rw [h]

private theorem footprintChart_eq {A D : PortWalkChart d}
    (hOut : A.outgoing = D.outgoing) (hEnd : A.jumpEnd = D.jumpEnd) : A = D := by
  cases A
  cases D
  cases hOut
  cases hEnd
  rfl

private theorem finiteChartEnd_of_noArrow (V : CutVolume d) (ω : Environment d)
    (core : Finset (Site d)) (O : V.Orientation ω core) (a : State d)
    (h : ¬ ∃ e, physicalArrowName V ω core O e = .inl a) :
    (physicalPortWalkChart V ω core O).jumpEnd a = .inl a := by
  unfold physicalPortWalkChart
  exact dite_eq_right h

set_option maxHeartbeats 1000000 in
/-- Normalizing the finite cut footprint preserves the physical
transition chart seen by every common-coin tape. -/
theorem physicalPortWalkChart_extendCutFootprint (box : Finset (Site d))
    (Q : Finset (PhysicalBond d)) (hQ : internalBonds box ⊆ Q) (cut : PhysicalBond d → Bool)
    (ω : Environment d) (core : Finset (Site d)) (hcore : core ⊆ box)
    (rank : State d → ℕ) (hr : Function.Injective rank) (bits : State d → Bool) :
    let V₁ := CutVolume.mk box (extendCutFootprint Q (Q.restrict cut))
    let V₂ := CutVolume.mk box cut
    physicalPortWalkChart V₁ ω core
      (V₁.orientationFromSigns ω core (sharedPhysicalPathSigns V₁ ω rank hr bits)) =
    physicalPortWalkChart V₂ ω core
      (V₂.orientationFromSigns ω core (sharedPhysicalPathSigns V₂ ω rank hr bits)) := by
  let V₁ := CutVolume.mk box (extendCutFootprint Q (Q.restrict cut))
  let V₂ := CutVolume.mk box cut
  let O₁ := V₁.orientationFromSigns ω core (sharedPhysicalPathSigns V₁ ω rank hr bits)
  let O₂ := V₂.orientationFromSigns ω core (sharedPhysicalPathSigns V₂ ω rank hr bits)
  let name₁ := physicalArrowName V₁ ω core O₁
  let name₂ := physicalArrowName V₂ ω core O₂
  have hK := keptBonds_extendCutFootprint box Q hQ cut
  have ha (a : State d) :
      Retention.Active ω (Retention.keptBonds V₁.sites V₁.cuts) a ↔
        Retention.Active ω (Retention.keptBonds V₂.sites V₂.cuts) a := by
    change Retention.Active ω (Retention.keptBonds box
      (cutSet (extendCutFootprint Q (Q.restrict cut)))) a ↔
      Retention.Active ω (Retention.keptBonds box (cutSet cut)) a
    rw [hK]
  have he (a : State d) : (∃ e, name₁ e = .inl a) ↔ ∃ e, name₂ e = .inl a := by
    constructor
    · rintro ⟨e,he⟩
      obtain ⟨hk,hact⟩ := jump_name_site_facts V₁ ω core e.val a he
      obtain ⟨f,hf⟩ := active_siteJump_name V₂ ω core a (hcore hk) hk ((ha a).mp hact)
      have hs := sharedPhysicalForward_extendCutFootprint box Q hQ cut ω core rank hr bits
        e.val f (he.trans hf.symm)
      exact ⟨⟨f,hs.symm.trans e.property⟩,hf⟩
    · rintro ⟨e,he⟩
      obtain ⟨hk,hact⟩ := jump_name_site_facts V₂ ω core e.val a he
      obtain ⟨f,hf⟩ := active_siteJump_name V₁ ω core a (hcore hk) hk ((ha a).mpr hact)
      have hs := sharedPhysicalForward_extendCutFootprint box Q hQ cut ω core rank hr bits
        f e.val (hf.trans he.symm)
      exact ⟨⟨f,hs.trans e.property⟩,hf⟩
  change physicalPortWalkChart V₁ ω core O₁ = physicalPortWalkChart V₂ ω core O₂
  apply footprintChart_eq
  · funext x
    ext p
    exact (mem_physicalOutgoingPorts_iff V₁ ω core O₁ x p).trans
      ((he (x,p)).trans (mem_physicalOutgoingPorts_iff V₂ ω core O₂ x p).symm)
  · funext a
    by_cases h : ∃ e, name₁ e = .inl a
    · obtain ⟨e,he₁⟩ := h
      obtain ⟨f,he₂⟩ := (he a).mp ⟨e,he₁⟩
      rw [physicalPortWalkChart_jumpEnd V₁ ω core O₁ e a he₁,
        physicalPortWalkChart_jumpEnd V₂ ω core O₂ f a he₂]
      have hret := congrFun (namedReturn_extendCutFootprint box Q hQ cut ω (core : Set (Site d)))
        (.inl a)
      have h₁ := namedReturn_finiteBoxCut V₁ ω core e.val
      have h₂ := namedReturn_finiteBoxCut V₂ ω core f.val
      change finiteDartName V₁ e.val.val.val = .inl a at he₁
      change finiteDartName V₂ f.val.val.val = .inl a at he₂
      rw [he₁] at h₁
      rw [he₂] at h₂
      exact congrArg Prod.snd (Option.some.inj (h₁.symm.trans (hret.trans h₂)))
    · have h' : ¬ ∃ e, name₂ e = .inl a := fun hh => h ((he a).mpr hh)
      exact (finiteChartEnd_of_noArrow V₁ ω core O₁ a h).trans
        (finiteChartEnd_of_noArrow V₂ ω core O₂ a h').symm

end LorentzMirror.Homogenization
