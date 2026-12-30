import LorentzMirror.Homogenization.RareRoot.GroundedWindowShift
import LorentzMirror.Homogenization.CanonicalFiniteGeometry

open LorentzMirror.Moments LorentzMirror.Retention
open scoped Classical

namespace LorentzMirror.Homogenization

variable {d : ℕ}

private theorem arrowName_site_mem (V : CutVolume d) (ω : Environment d)
    (C : Finset (Site d)) (O : V.Orientation ω C) (e : V.Arrow ω C O) :
    physicalDartSite (physicalArrowName V ω C O e) ∈ V.sites := by
  unfold physicalArrowName finiteDartName
  cases e.val.val.val <;> exact Subtype.property _

private theorem terminalArrowName_iff (V : CutVolume d) (ω : Environment d)
    (C : Finset (Site d)) (O : V.Orientation ω C) (a : State d) :
    (∃ e, physicalArrowName V ω C O e = .inr a) ↔
      ∃ t : V.Terminal, t.val.state = a ∧ V.IsSource ω C O t := by
  constructor
  · rintro ⟨e,he⟩
    cases hd : e.val.val.val with
    | inl a => simp [physicalArrowName,finiteDartName,hd] at he
    | inr t =>
      have ht : e.val = V.terminalJump ω C t := V.terminalJump_unique ω C t e.val hd
      refine ⟨t,?_,?_⟩
      · exact Sum.inr.inj (by simpa only [physicalArrowName,finiteDartName,hd,Sum.map_inr] using he)
      · change O.forward (V.terminalJump ω C t) = true
        rw [← ht]
        exact e.property
  · rintro ⟨t,ht,ho⟩
    exact ⟨⟨V.terminalJump ω C t,ho⟩,congrArg Sum.inr ht⟩

private theorem finiteGroundedChargeAt_from_chart_terminals
    (V U : CutVolume d) (ω η : Environment d) (C : Finset (Site d))
    (s : V.PathSigns ω) (t : U.PathSigns η)
    (f : State d → ℂ) (hf : ∀ a, ‖f a‖ ≤ 1) (r : PositiveRootSlot d) (R H : ℕ)
    (hbox : V.sites = U.sites)
    (hcut : ∀ a ∈ positiveRootSlots V, V.cut a.bond = U.cut a.bond)
    (hrcut : V.cut r.bond = U.cut r.bond)
    (hchart : physicalPortWalkChart V ω C (V.orientationFromSigns ω C s) =
      physicalPortWalkChart U η C (U.orientationFromSigns η C t))
    (hterm : ∀ a : State d,
      (∃ u : V.Terminal, u.val.state = a ∧ V.IsSource ω C (V.orientationFromSigns ω C s) u) ↔
      (∃ u : U.Terminal, u.val.state = a ∧ U.IsSource η C (U.orientationFromSigns η C t) u))
    (hend : ∀ a : PhysicalDart d, physicalDartSite a ∈ V.sites →
      namedReturn ω (finiteBoxCut V) C a = namedReturn η (finiteBoxCut U) C a) :
    finiteGroundedChargeAt V ω C s f r R H = finiteGroundedChargeAt U η C t f r R H := by
  refine finiteGroundedChargeAt_named_congr V U ω η C C s t f hf r R H
    (by unfold positiveRootSlots; rw [hbox]) hcut hrcut hchart ?_ ?_
  · intro a
    cases a with
    | inr a => rw [terminalArrowName_iff,terminalArrowName_iff,hterm]
    | inl a =>
      rw [← mem_physicalOutgoingPorts_iff V ω C _ a.1 a.2,
        ← mem_physicalOutgoingPorts_iff U η C _ a.1 a.2]
      change a.2 ∈ (physicalPortWalkChart V ω C (V.orientationFromSigns ω C s)).outgoing a.1 ↔
        a.2 ∈ (physicalPortWalkChart U η C (U.orientationFromSigns η C t)).outgoing a.1
      rw [hchart]
  · intro e a he
    have h₁ := namedReturn_finiteBoxCut V ω C e.val
    have h₂ := namedReturn_finiteBoxCut U η C a.val
    change namedReturn ω (finiteBoxCut V) C (physicalArrowName V ω C _ e) =
      some (_,physicalArrowEnd V ω C _ e) at h₁
    change namedReturn η (finiteBoxCut U) C (physicalArrowName U η C _ a) =
      some (_,physicalArrowEnd U η C _ a) at h₂
    have ht := hend _ (arrowName_site_mem V ω C _ e)
    rw [he] at h₁ ht
    exact congrArg Prod.snd (Option.some.inj (h₁.symm.trans (ht.trans h₂)))

/-- The actual local capped charge depends on no matching outside its
physical finite volume. -/
theorem finiteGroundedChargeAt_boxMatching_congr (V : CutVolume d) (ω η : Environment d)
    (C : Finset (Site d)) (hcore : C ⊆ V.sites) (hω : ∀ x ∈ V.sites, ω x = η x)
    (rank : State d → ℕ) (hr : Function.Injective rank) (bits : State d → Bool)
    (f : State d → ℂ) (hf : ∀ a, ‖f a‖ ≤ 1) (r : PositiveRootSlot d) (R H : ℕ) :
    finiteGroundedChargeAt V ω C (sharedPhysicalPathSigns V ω rank hr bits) f r R H =
      finiteGroundedChargeAt V η C (sharedPhysicalPathSigns V η rank hr bits) f r R H := by
  refine finiteGroundedChargeAt_from_chart_terminals V V ω η C _ _ f hf r R H rfl
    (fun _ _ => rfl) rfl (physicalPortWalkChart_boxMatching_congr V ω η hω C hcore rank hr bits)
    (fun a => ?_) (fun a ha => namedReturn_boxCut_congr V ω η hω C a ha)
  constructor
  · rintro ⟨t,ht,hs⟩
    have ho := sharedPhysicalForward_boxMatching_congr V ω η hω C rank hr bits
      (V.terminalJump ω C t) (V.terminalJump η C t) rfl
    exact ⟨t,ht,ho.symm.trans hs⟩
  · rintro ⟨t,ht,hs⟩
    have ho := sharedPhysicalForward_boxMatching_congr V ω η hω C rank hr bits
      (V.terminalJump ω C t) (V.terminalJump η C t) rfl
    exact ⟨t,ht,ho.trans hs⟩

/-- In the original finite volume the observable depends only on
internal cuts and the finitely many flags consulted by the cap. -/
theorem finiteGroundedChargeAt_extendCutFootprint (box : Finset (Site d))
    (Q : Finset (PhysicalBond d)) (hQ : internalBonds box ⊆ Q)
    (cut : PhysicalBond d → Bool) (ω : Environment d) (C : Finset (Site d)) (hcore : C ⊆ box)
    (rank : State d → ℕ) (hr : Function.Injective rank) (bits : State d → Bool)
    (f : State d → ℂ) (hf : ∀ a, ‖f a‖ ≤ 1) (r : PositiveRootSlot d)
    (hQr : r.bond ∈ Q) (hQcap : ∀ a ∈ positiveRootSlots ⟨box,cut⟩, a.bond ∈ Q) (R H : ℕ) :
    let V := CutVolume.mk box (extendCutFootprint Q (Q.restrict cut))
    let U := CutVolume.mk box cut
    finiteGroundedChargeAt V ω C (sharedPhysicalPathSigns V ω rank hr bits) f r R H =
      finiteGroundedChargeAt U ω C (sharedPhysicalPathSigns U ω rank hr bits) f r R H := by
  intro V U
  have hK := keptBonds_extendCutFootprint box Q hQ cut
  have hk (a : V.PortAt) : V.IsTerminated a ↔ U.IsTerminated a := by
    rw [V.terminated_iff_not_kept,U.terminated_iff_not_kept]
    change physicalBond (CutVolume.PortAt.state V a) ∉ keptBonds V.sites V.cuts ↔
      physicalBond (CutVolume.PortAt.state V a) ∉ keptBonds U.sites U.cuts
    change keptBonds V.sites V.cuts = keptBonds U.sites U.cuts at hK
    rw [hK]
  refine finiteGroundedChargeAt_from_chart_terminals V U ω ω C _ _ f hf r R H rfl
    (fun a ha => extendCutFootprint_agrees Q cut (hQcap a ha))
    (extendCutFootprint_agrees Q cut hQr)
    (physicalPortWalkChart_extendCutFootprint box Q hQ cut ω C hcore rank hr bits)
    (fun a => ?_) (fun a _ => congrFun (namedReturn_extendCutFootprint box Q hQ cut ω C) a)
  constructor
  · rintro ⟨t,ht,hs⟩
    let u : U.Terminal := ⟨t.val,(hk t.val).mp t.property⟩
    have he := sharedPhysicalForward_extendCutFootprint box Q hQ cut ω C rank hr bits
      (V.terminalJump ω C t) (U.terminalJump ω C u) rfl
    exact ⟨u,ht,he.symm.trans hs⟩
  · rintro ⟨u,ht,hs⟩
    let t : V.Terminal := ⟨u.val,(hk u.val).mpr u.property⟩
    have he := sharedPhysicalForward_extendCutFootprint box Q hQ cut ω C rank hr bits
      (V.terminalJump ω C t) (U.terminalJump ω C u) rfl
    exact ⟨t,ht,he.trans hs⟩

end LorentzMirror.Homogenization
