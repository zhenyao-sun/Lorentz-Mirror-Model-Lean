import LorentzMirror.Homogenization.CommonFairProfile
import LorentzMirror.Homogenization.GridCoreStability

open MeasureTheory ProbabilityTheory
open scoped Classical

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments

variable {d : ℕ} (V : CutVolume d)

abbrev BoxFlags := V.sites → Bool
abbrev BoxBits := V.sites → Port d → Bool
abbrev BoxKnown := V.sites → Port d → Option (Port d)

/-- The finite graph report includes the marked sites, the active darts,
their signs, and precisely the revealed complementary pairings. -/
abbrev FiniteObservedGrid := BoxFlags V × BoxBits V × BoxBits V × BoxKnown V

def validMarkedProfile (a : FairProfile V.sites V.cuts) : Prop :=
  ∀ x, (a.1 x).1 = false → (a.1 x).2 = Matching.straight d

noncomputable def observedActiveBits (a : FairProfile V.sites V.cuts) : BoxBits V :=
  fun x p => decide (a.2.boxOrientation.active (x.val,p))

noncomputable def observedOutwardBits (a : FairProfile V.sites V.cuts) : BoxBits V :=
  fun x p => decide (a.2.boxOrientation.outward (x.val,p))

/-- Compute a retained mask from the marks and activity report alone.
Invalid blank profiles have zero mass and receive an empty report tag. -/
noncomputable def finiteObservedGrid (selectCore : BoxFlags V → BoxBits V → Finset (Site d))
    (a : FairProfile V.sites V.cuts) : Option (FiniteObservedGrid V) :=
  if validMarkedProfile V a then
    let flags := fun x => (a.1 x).1
    let active := observedActiveBits V a
    some (flags,active,observedOutwardBits V a,
      V.exposureKnown (profileEnvironment V.sites a.1) (selectCore flags active))
  else none

private theorem boxOrientation_fields {B D : BoxOrientation V.sites V.cuts}
    (ha : B.active = D.active) (ho : B.outward = D.outward) : B = D := by
  cases B
  cases D
  cases ha
  cases ho
  rfl

private theorem boxOrientation_eq_of_bits {a b : FairProfile V.sites V.cuts}
    (hA : observedActiveBits V a = observedActiveBits V b)
    (hD : observedOutwardBits V a = observedOutwardBits V b) :
    a.2.boxOrientation = b.2.boxOrientation := by
  have ha : a.2.boxOrientation.active = b.2.boxOrientation.active := by
    funext q
    by_cases hq : q.1 ∈ V.sites
    · exact propext (decide_eq_decide.mp (congrFun (congrFun hA ⟨q.1,hq⟩) q.2))
    · apply propext
      constructor <;> intro h <;> exact (hq h.1).elim
  have ho : a.2.boxOrientation.outward = b.2.boxOrientation.outward := by
    funext q
    by_cases hq : q.1 ∈ V.sites
    · exact propext (decide_eq_decide.mp (congrFun (congrFun hD ⟨q.1,hq⟩) q.2))
    · apply propext
      constructor <;> intro h <;> exact (hq h.choose.1).elim
  exact boxOrientation_fields V ha ho

private theorem observed_orientation_reconstruct (a : FairProfile V.sites V.cuts) :
    V.exposureBoxOrientation (profileEnvironment V.sites a.1)
      (V.pathSignsOfHalfSigns (profileEnvironment V.sites a.1) a.2) = a.2.boxOrientation := by
  unfold CutVolume.exposureBoxOrientation
  rw [V.physicalHalfSigns_pathSignsOfHalfSigns]


/-- The marked, directed exposure data are recovered from a valid graph
report. Pairings inside the retained core do not enter these data. -/
theorem finiteObservedGrid_data_eq
    (selectCore : BoxFlags V → BoxBits V → Finset (Site d))
    {a b : FairProfile V.sites V.cuts}
    (ha : validMarkedProfile V a) (hb : validMarkedProfile V b)
    (h : finiteObservedGrid V selectCore a = finiteObservedGrid V selectCore b) :
    let ωa := profileEnvironment V.sites a.1
    let ωb := profileEnvironment V.sites b.1
    let ηa := fun x => (a.1 x).1
    let ηb := fun x => (b.1 x).1
    let Ka := selectCore ηa (observedActiveBits V a)
    let Kb := selectCore ηb (observedActiveBits V b)
    V.exposureBoxOrientation ωa (V.pathSignsOfHalfSigns ωa a.2) =
      V.exposureBoxOrientation ωb (V.pathSignsOfHalfSigns ωb b.2) ∧
    ηa = ηb ∧ Ka = Kb ∧ V.exposureKnown ωa Ka = V.exposureKnown ωb Kb := by
  intro ωa ωb ηa ηb Ka Kb
  rw [finiteObservedGrid, if_pos ha, finiteObservedGrid, if_pos hb, Option.some.injEq] at h
  have hF : ηa = ηb := congrArg Prod.fst h
  have hA : observedActiveBits V a = observedActiveBits V b :=
    congrArg (fun r : FiniteObservedGrid V => r.2.1) h
  have hD : observedOutwardBits V a = observedOutwardBits V b :=
    congrArg (fun r : FiniteObservedGrid V => r.2.2.1) h
  have hK : Ka = Kb := congrArg₂ selectCore hF hA
  refine ⟨?_, hF, hK, ?_⟩
  · exact (observed_orientation_reconstruct V a).trans
      ((boxOrientation_eq_of_bits V hA hD).trans (observed_orientation_reconstruct V b).symm)
  · exact congrArg (fun r : FiniteObservedGrid V => r.2.2.2) h

/-- Every nonempty valid physical report fibre is exactly the decorated
posterior fibre of the observed marked and oriented physical network. -/
theorem finiteObservedGrid_fibre (selectCore : BoxFlags V → BoxBits V → Finset (Site d))
    (representative : FairProfile V.sites V.cuts) (hvalid : validMarkedProfile V representative)
    (a : FairProfile V.sites V.cuts) :
    let ω := profileEnvironment V.sites representative.1
    let s := V.pathSignsOfHalfSigns ω representative.2
    let flags := fun x => (representative.1 x).1
    let core := selectCore flags (observedActiveBits V representative)
    let B := V.exposureBoxOrientation ω s
    let known := V.exposureKnown ω core
    finiteObservedGrid V selectCore a = finiteObservedGrid V selectCore representative ↔
      B.ObservedProfile flags known a.1 ∧ B.SignsAgree a := by
  intro ω s flags core B known
  have hblank (x : V.sites) (hx : flags x = false) : ω x.val = Matching.straight d := by
    simpa [ω,profileEnvironment,x.property] using hvalid x hx
  have hB : B = representative.2.boxOrientation := observed_orientation_reconstruct V representative
  have hlocal (w : MarkedProfile V.sites d) (x : V.sites) :
      profileEnvironment V.sites w x.val = (w x).2 := by simp [profileEnvironment,x.property]
  unfold finiteObservedGrid
  rw [ite_eq_left hvalid]
  by_cases hv : validMarkedProfile V a
  · rw [ite_eq_left hv,Option.some.injEq]
    constructor
    · intro he
      have hF : (fun x => (a.1 x).1) = flags := congrArg Prod.fst he
      have hA : observedActiveBits V a = observedActiveBits V representative :=
        congrArg (fun r : FiniteObservedGrid V => r.2.1) he
      have hD : observedOutwardBits V a = observedOutwardBits V representative :=
        congrArg (fun r : FiniteObservedGrid V => r.2.2.1) he
      have hK : V.exposureKnown (profileEnvironment V.sites a.1) core = known := by
        have h := congrArg (fun r : FiniteObservedGrid V => r.2.2.2) he
        simpa only [hF,hA] using h
      let ω' := profileEnvironment V.sites a.1
      let s' := V.pathSignsOfHalfSigns ω' a.2
      have hE : V.exposureBoxOrientation ω' s' = B :=
        (observed_orientation_reconstruct V a).trans
          ((boxOrientation_eq_of_bits V hA hD).trans hB.symm)
      have hb' (x : V.sites) (hx : flags x = false) : ω' x.val = Matching.straight d :=
        (hlocal a.1 x).trans (hv x ((congrFun hF x).trans hx))
      have hObs := V.exposure_observedProfile ω' s' core flags hb'
      have hw : (fun x => (flags x,ω' x.val)) = a.1 := by
        funext x
        exact Prod.ext (congrFun hF x).symm (hlocal _ _)
      rw [hE,hK,hw] at hObs
      refine ⟨hObs,?_⟩
      intro q
      rw [hB,← boxOrientation_eq_of_bits V hA hD]
      have hsign : a.2.boxOrientation.outward q.val ↔ a.2.sign q = true :=
        ⟨fun ⟨_,h⟩ => h,fun h => ⟨q.property,h⟩⟩
      by_cases hs : a.2.sign q = true
      · exact hs.trans (decide_eq_true (hsign.mpr hs)).symm
      · have hf : a.2.sign q = false := Bool.eq_false_iff.mpr hs
        exact hf.trans (decide_eq_false (fun h => hs (hsign.mp h))).symm
    · rintro ⟨ho,hd⟩
      have hF : (fun x => (a.1 x).1) = flags := funext fun x => (ho.1 x).1
      have hE : a.2.boxOrientation = representative.2.boxOrientation :=
        (observed_orientation_reconstruct V a).symm.trans
          ((V.exposureBoxOrientation_of_fairProfile ω s flags known a ho hd).trans hB)
      have hA : observedActiveBits V a = observedActiveBits V representative := by
        unfold observedActiveBits
        rw [hE]
      have hD : observedOutwardBits V a = observedOutwardBits V representative := by
        unfold observedOutwardBits
        rw [hE]
      have hKnown : V.exposureKnown (profileEnvironment V.sites a.1) core = known := by
        funext x p
        by_cases hc : x.val ∈ core
        · simp [CutVolume.exposureKnown, known, hc]
        · have hK : known x p = some (ω x.val p) := by simp [known,CutVolume.exposureKnown,hc]
          have hm := ho.2.1 x p _ hK
          simpa only [CutVolume.exposureKnown, ite_eq_right hc,hlocal,hK] using congrArg some hm
      rw [hF,hA,hD]
      change (flags,observedActiveBits V representative,observedOutwardBits V representative,
        V.exposureKnown (profileEnvironment V.sites a.1) core) =
        (flags,observedActiveBits V representative,observedOutwardBits V representative,known)
      rw [hKnown]
  · rw [ite_eq_right hv]
    constructor
    · intro h; cases h
    · intro h
      exact (hv (fun x hx => (h.1.1 x).2 (((h.1.1 x).1).symm.trans hx))).elim

end LorentzMirror.Homogenization
