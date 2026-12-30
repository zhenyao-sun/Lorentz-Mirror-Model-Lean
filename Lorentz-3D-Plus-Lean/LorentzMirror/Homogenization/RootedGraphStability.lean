import LorentzMirror.Homogenization.RootedInfiniteScore

open Filter MeasureTheory
open scoped Classical unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments

variable {d b B : ℕ} [NeZero b] [NeZero B]

/-- Physical port report on an actual finite volume. -/
noncomputable def finiteRootedGraphAt (V : CutVolume d) (ω : Environment d)
    (s : V.PathSigns ω) (core : Finset (Site d)) (mark : Site d → Bool) (a : State d) :
    RootedGraphReadout d :=
  if h : a.1 ∈ V.sites then
    (V.cut (physicalBond a),mark a.1,decide ((V.exposureBoxOrientation ω s).active a),
      decide ((V.exposureBoxOrientation ω s).outward a),V.exposureKnown ω core ⟨a.1,h⟩ a.2)
  else (V.cut (physicalBond a),false,false,false,none)

/-- Every graph port observation stabilizes including cut flags, marks,
actual activity, the outgoing sign, and the unhidden scattering report. -/
theorem finiteRootedGraphAt_eventually_eq (lineCap trailCap incompleteCap expansion : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank)
    (digits : Fin d × ℕ → Fin b) (η : Site d → Bool × Matching d)
    (bits : State d → Bool) (rate : I) (hpos : 0 < (rate : ℝ))
    (hex : ∀ x, ∀ᶠ n in atTop, x ∈ digitRootBox B (fun j k => digits (j,k)) n) :
    ∀ᵐ cut ∂latticeCutLaw d rate, ∀ a : State d, ∀ᶠ n in atTop,
      let z : RootedSignedSample b d := ((digits,η,cut),bits)
      let V := CutVolume.mk (digitRootBox B (sampleDigits z.1) n) cut
      finiteRootedGraphAt V (sampleMatching z.1) (sharedPhysicalPathSigns V
        (sampleMatching z.1) rank hr bits)
        (finiteMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion
          (sampleMark z.1) (sampleMatching z.1) (sampleDigits z.1) cut n)
        (sampleMark z.1) a =
      rootedGraphAt (B := B) lineCap trailCap incompleteCap expansion rank z a := by
  let D := fun j k => digits (j,k)
  let boxes := digitRootBox B D
  let ω := fun x => (η x).2
  let mark := fun x => (η x).1
  filter_upwards [eventually_boxActivity_iff_ae ω rate hpos boxes hex,
    all_active_fullNamedPathWitness_ae ω rate hpos,
    markedGrid_exposureKnown_eventually_ae (B := B) lineCap trailCap incompleteCap expansion
      mark ω D (Nat.pos_of_ne_zero (NeZero.ne b)) rate hpos hex] with cut hAct hW hKnown a
  let z : RootedSignedSample b d := ((digits,η,cut),bits)
  let V (n : ℕ) := CutVolume.mk (boxes n) cut
  let s (n : ℕ) := sharedPhysicalPathSigns (V n) ω rank hr bits
  have hSign := eventually_sharedPhysicalForward ω cut rank hr bits boxes boxes hex hAct hW a
  filter_upwards [hex a.1,hAct a,hKnown a,hSign] with n hn ha hk hs
  let core := finiteMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion mark ω D cut n
  let H := (V n).exposureBoxOrientation ω (s n)
  have hA : H.active a ↔ Active ω (infiniteKept cut) a := by
    change (a.1 ∈ boxes n ∧ Active ω (keptBonds (boxes n) (cutSet cut)) a) ↔ _
    exact (and_iff_right hn).trans ha
  have hO : H.outward a ↔ Active ω (infiniteKept cut) a ∧ hasOutgoingPathWitness rank a z := by
    constructor
    · rintro ⟨h,hout⟩
      have hinf := hA.mp h
      let e := (V n).elementaryJump ω ((V n).activeHalfDart ω ⟨a,h⟩)
      have he : finiteDartName (V n) e.val.val = .inl a := rfl
      have hs' := hs e he
      have hf : ((V n).orientationFromSigns ω (boxes n) (s n)).forward e = true := hout
      exact ⟨hinf,(hasOutgoingPathWitness_iff_sharedInfiniteForward rank hr a z boxes hex hinf).mpr
        (hs'.symm.trans hf)⟩
    · rintro ⟨hinf,hout⟩
      have h := hA.mpr hinf
      let e := (V n).elementaryJump ω ((V n).activeHalfDart ω ⟨a,h⟩)
      have he : finiteDartName (V n) e.val.val = .inl a := rfl
      have hs' := hs e he
      exact ⟨h,hs'.trans
        ((hasOutgoingPathWitness_iff_sharedInfiniteForward rank hr a z boxes hex hinf).mp hout)⟩
  change finiteRootedGraphAt (V n) ω (s n) core mark a =
    rootedGraphAt (B := B) lineCap trailCap incompleteCap expansion rank z a
  unfold finiteRootedGraphAt rootedGraphAt
  rw [dite_eq_left hn]
  change (cut (physicalBond a),mark a.1,decide (H.active a),decide (H.outward a),
      (V n).exposureKnown ω core ⟨a.1,hn⟩ a.2) =
    (cut (physicalBond a),mark a.1,decide (Active ω (infiniteKept cut) a),
      decide (Active ω (infiniteKept cut) a ∧ hasOutgoingPathWitness rank a z),_)
  rw [show H.active a = Active ω (infiniteKept cut) a from propext hA,
    show H.outward a = (Active ω (infiniteKept cut) a ∧ hasOutgoingPathWitness rank a z) from propext hO]
  have hK' : (V n).exposureKnown ω core ⟨a.1,hn⟩ a.2 =
      infiniteGridKnown (sampleMatching z.1)
        (rootedInfiniteCore (B := B) lineCap trailCap incompleteCap expansion z) a := hk hn
  rw [hK']
  have hd : @decide (Active ω (infiniteKept cut) a ∧ hasOutgoingPathWitness rank a z)
      (Classical.propDecidable _) =
      decide (Active ω (infiniteKept cut) a ∧ hasOutgoingPathWitness rank a z) :=
    congrArg (@decide (Active ω (infiniteKept cut) a ∧ hasOutgoingPathWitness rank a z)) (Subsingleton.elim _ _)
  rw [hd]

end LorentzMirror.Homogenization
