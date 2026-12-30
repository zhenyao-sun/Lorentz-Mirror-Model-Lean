import LorentzMirror.Homogenization.FairSignTransport
import LorentzMirror.Homogenization.FiniteBoxShift
import LorentzMirror.Homogenization.PhysicalWalkChart

open MeasureTheory Function
open scoped Classical

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments

variable {d : ℕ}

/-- Translate the physical names on both ordinary and terminal darts. -/
def shiftPhysicalDart (x : Site d) : PhysicalDart d → PhysicalDart d :=
  Sum.map (shiftState x) (shiftState x)

@[simp] theorem rebaseDartEquiv_name (V : CutVolume d) (x : Site d)
    (a : (rebaseVolume V x).Dart) :
    finiteDartName V (rebaseDartEquiv V x a) =
      shiftPhysicalDart x (finiteDartName (rebaseVolume V x) a) := by
  cases a <;> rfl

/-- Fully unhidden paths in the rebased box and the original box
correspond by the same physical jump map. -/
noncomputable def rebaseFullJumpEquiv (V : CutVolume d) (x : Site d) (ω : Environment d) :
    (rebaseVolume V x).Jump (translate x ω) ∅ ≃ V.Jump ω ∅ :=
  rebaseJumpEquiv V x ω ∅

theorem rebaseFullJumpEquiv_reverse (V : CutVolume d) (x : Site d) (ω : Environment d) :
    Semiconj (rebaseFullJumpEquiv V x ω)
      ((rebaseVolume V x).reverseJump (translate x ω) ∅) (V.reverseJump ω ∅) :=
  rebaseJumpEquiv_reverse V x ω ∅

theorem rebaseFullJumpEquiv_val (V : CutVolume d) (x : Site d) (ω : Environment d)
    (e : (rebaseVolume V x).Jump (translate x ω) ∅) :
    (rebaseFullJumpEquiv V x ω e).val = rebaseActiveDartEquiv V x ω e.val := rfl

/-- Fair signs on the rebased finite box have exactly the original box
law after transporting the physical paths back to their original
labels, jointly with the unchanged independent walk tapes. -/
theorem rebaseCommonSignTapes_law (V : CutVolume d) (x : Site d) (ω : Environment d)
    (r r' : State d → ℕ) (hr : Function.Injective r) (hr' : Function.Injective r') :
    (scoreCoinLaw d).map
      (Prod.map (pathSignsTransport (rebaseFullJumpEquiv V x ω)
        (rebaseFullJumpEquiv_reverse V x ω) ∘
        sharedPhysicalPathSigns (rebaseVolume V x) (translate x ω) r hr) id) =
    (scoreCoinLaw d).map (Prod.map (sharedPhysicalPathSigns V ω r' hr') id) :=
  jointWalkTapes_pathSignsTransport (rebaseFullJumpEquiv V x ω)
    (rebaseFullJumpEquiv_reverse V x ω) r r' hr hr'

/-- The path-entry chosen for each active departure commutes with
recentring, so the sign of every partial jump is transported as well. -/
theorem rebaseFullJumpEquiv_pathEntry (V : CutVolume d) (x : Site d)
    (ω : Environment d) (a : (rebaseVolume V x).ActiveDart (translate x ω)) :
    rebaseFullJumpEquiv V x ω ((rebaseVolume V x).pathEntry (translate x ω) a) =
      V.pathEntry ω (rebaseActiveDartEquiv V x ω a) := by
  let e := (rebaseVolume V x).pathEntry (translate x ω) a
  obtain ⟨k,hk,hroute⟩ := (rebaseVolume V x).pathEntry_spec (translate x ω) a
  have hlen : (V.alternating ω ∅).length (rebaseFullJumpEquiv V x ω e) =
      ((rebaseVolume V x).alternating (translate x ω) ∅).length e :=
    rebaseJumpEquiv_length V x ω ∅ e
  symm
  apply V.pathEntry_eq_of_route ω _ _ (hlen.symm ▸ hk)
  have hit := (rebaseActiveDartEquiv_step V x ω (∅ : Finset (Site d))).iterate_right k
  have hit' : (V.alternating ω ∅).step^[k] (rebaseActiveDartEquiv V x ω e.val) =
      rebaseActiveDartEquiv V x ω (((rebaseVolume V x).alternating
        (translate x ω) ∅).step^[k] e.val) := by
    exact (hit e.val).symm
  rw [rebaseFullJumpEquiv_val,hit',hroute]

theorem rebaseOrientation_forward (V : CutVolume d) (x : Site d)
    (ω : Environment d) (K : Finset (Site d))
    (s : (rebaseVolume V x).PathSigns (translate x ω))
    (e : (rebaseVolume V x).Jump (translate x ω) (rebaseBox K x)) :
    (V.orientationFromSigns ω K (pathSignsTransport (rebaseFullJumpEquiv V x ω)
      (rebaseFullJumpEquiv_reverse V x ω) s)).forward (rebaseJumpEquiv V x ω K e) =
    ((rebaseVolume V x).orientationFromSigns (translate x ω) (rebaseBox K x) s).forward e := by
  change s.forward ((rebaseFullJumpEquiv V x ω).symm
    (V.pathEntry ω (rebaseActiveDartEquiv V x ω e.val))) =
    s.forward ((rebaseVolume V x).pathEntry (translate x ω) e.val)
  rw [← rebaseFullJumpEquiv_pathEntry,Equiv.symm_apply_apply]

private theorem shiftPhysicalDart_injective (x : Site d) : Injective (shiftPhysicalDart x) :=
  Sum.map_injective.mpr ⟨shiftState_injective x,shiftState_injective x⟩

/-- Recentring the finite signed network corresponds to a bijection
of the individually labelled oriented jumps. -/
noncomputable def rebaseArrowEquiv (V : CutVolume d) (x : Site d)
    (ω : Environment d) (K : Finset (Site d))
    (s : (rebaseVolume V x).PathSigns (translate x ω)) :
    let U := rebaseVolume V x
    U.Arrow (translate x ω) (rebaseBox K x)
      (U.orientationFromSigns (translate x ω) (rebaseBox K x) s) ≃
    V.Arrow ω K (V.orientationFromSigns ω K (pathSignsTransport
      (rebaseFullJumpEquiv V x ω) (rebaseFullJumpEquiv_reverse V x ω) s)) :=
  Equiv.subtypeEquiv (rebaseJumpEquiv V x ω K) (fun e => by
    rw [rebaseOrientation_forward V x ω K s e])

theorem rebaseArrowEquiv_name (V : CutVolume d) (x : Site d)
    (ω : Environment d) (K : Finset (Site d))
    (s : (rebaseVolume V x).PathSigns (translate x ω)) :
    let U := rebaseVolume V x
    let A := U.orientationFromSigns (translate x ω) (rebaseBox K x) s
    let D := V.orientationFromSigns ω K (pathSignsTransport
      (rebaseFullJumpEquiv V x ω) (rebaseFullJumpEquiv_reverse V x ω) s)
    ∀ a : U.Arrow (translate x ω) (rebaseBox K x) A,
      physicalArrowName V ω K D (rebaseArrowEquiv V x ω K s a) =
        shiftPhysicalDart x (physicalArrowName U (translate x ω) (rebaseBox K x) A a) := by
  intro U A D a
  exact rebaseDartEquiv_name V x a.val.val.val

theorem rebaseArrowEquiv_end (V : CutVolume d) (x : Site d)
    (ω : Environment d) (K : Finset (Site d))
    (s : (rebaseVolume V x).PathSigns (translate x ω)) :
    let U := rebaseVolume V x
    let A := U.orientationFromSigns (translate x ω) (rebaseBox K x) s
    let D := V.orientationFromSigns ω K (pathSignsTransport
      (rebaseFullJumpEquiv V x ω) (rebaseFullJumpEquiv_reverse V x ω) s)
    ∀ a : U.Arrow (translate x ω) (rebaseBox K x) A,
      physicalArrowEnd V ω K D (rebaseArrowEquiv V x ω K s a) =
        shiftPhysicalDart x (physicalArrowEnd U (translate x ω) (rebaseBox K x) A a) := by
  intro U A D a
  change finiteDartName V (V.reverseJump ω K (rebaseJumpEquiv V x ω K a.val)).val.val = _
  rw [← rebaseJumpEquiv_reverse V x ω K a.val]
  exact rebaseDartEquiv_name V x (U.reverseJump (translate x ω) (rebaseBox K x) a.val).val.val

theorem rebaseChart_outgoing_end (V : CutVolume d) (x : Site d)
    (ω : Environment d) (K : Finset (Site d))
    (s : (rebaseVolume V x).PathSigns (translate x ω)) :
    let U := rebaseVolume V x
    let A := U.orientationFromSigns (translate x ω) (rebaseBox K x) s
    let D := V.orientationFromSigns ω K (pathSignsTransport
      (rebaseFullJumpEquiv V x ω) (rebaseFullJumpEquiv_reverse V x ω) s)
    let charts := (physicalPortWalkChart U (translate x ω) (rebaseBox K x) A,
      physicalPortWalkChart V ω K D)
    (∀ y, charts.1.outgoing y = charts.2.outgoing (x+y)) ∧
      ∀ q, shiftPhysicalDart x (charts.1.jumpEnd q) = charts.2.jumpEnd (shiftState x q) := by
  intro U A D charts
  let J := rebaseArrowEquiv V x ω K s
  have hname (a : U.Arrow (translate x ω) (rebaseBox K x) A) :=
    rebaseArrowEquiv_name V x ω K s a
  have hlabel (q : State d) : (∃ a : U.Arrow (translate x ω) (rebaseBox K x) A,
      physicalArrowName U (translate x ω) (rebaseBox K x) A a = .inl q) ↔
      ∃ b : V.Arrow ω K D, physicalArrowName V ω K D b = .inl (shiftState x q) := by
    constructor
    · rintro ⟨a,ha⟩
      exact ⟨J a,(hname a).trans (congrArg (shiftPhysicalDart x) ha)⟩
    · rintro ⟨b,hb⟩
      refine ⟨J.symm b,shiftPhysicalDart_injective x ?_⟩
      rw [← hname (J.symm b)]
      change physicalArrowName V ω K D (J (J.symm b)) = _
      rw [Equiv.apply_symm_apply]
      exact hb
  constructor
  · intro y
    ext p
    exact (mem_physicalOutgoingPorts_iff U (translate x ω) (rebaseBox K x) A y p).trans
      ((hlabel (y,p)).trans (mem_physicalOutgoingPorts_iff V ω K D (x+y) p).symm)
  · intro q
    by_cases h : ∃ a, physicalArrowName U (translate x ω) (rebaseBox K x) A a = .inl q
    · obtain ⟨a,ha⟩ := h
      have hb := (hname a).trans (congrArg (shiftPhysicalDart x) ha)
      change shiftPhysicalDart x ((physicalPortWalkChart U (translate x ω) (rebaseBox K x) A).jumpEnd q) =
        (physicalPortWalkChart V ω K D).jumpEnd (shiftState x q)
      rw [physicalPortWalkChart_jumpEnd U (translate x ω) (rebaseBox K x) A a q ha,
        physicalPortWalkChart_jumpEnd V ω K D (J a) (shiftState x q) hb]
      exact (rebaseArrowEquiv_end V x ω K s a).symm
    · have h' := fun hh => h ((hlabel q).mpr hh)
      change shiftPhysicalDart x (if hh : ∃ a, physicalArrowName U (translate x ω) (rebaseBox K x) A a = .inl q then
        physicalArrowEnd U (translate x ω) (rebaseBox K x) A (Classical.choose hh) else .inl q) =
        (if hh : ∃ b, physicalArrowName V ω K D b = .inl (shiftState x q) then
          physicalArrowEnd V ω K D (Classical.choose hh) else .inl (shiftState x q))
      rw [dite_eq_right h,dite_eq_right h']
      rfl

/-- Each common walk tape transports the full sampled head process
under physical translation, at every depth. -/
theorem rebaseChart_headAt (V : CutVolume d) (x : Site d)
    (ω : Environment d) (K : Finset (Site d))
    (s : (rebaseVolume V x).PathSigns (translate x ω))
    (q : PhysicalDart d) (coins : ℕ → PortCoin d) (n : ℕ) :
    let U := rebaseVolume V x
    let A := physicalPortWalkChart U (translate x ω) (rebaseBox K x)
      (U.orientationFromSigns (translate x ω) (rebaseBox K x) s)
    let D := physicalPortWalkChart V ω K (V.orientationFromSigns ω K (pathSignsTransport
      (rebaseFullJumpEquiv V x ω) (rebaseFullJumpEquiv_reverse V x ω) s))
    shiftPhysicalDart x (A.headAt q coins n) = D.headAt (shiftPhysicalDart x q) coins n := by
  intro U A D
  obtain ⟨hout,hend⟩ := rebaseChart_outgoing_end V x ω K s
  have hnext (a : PhysicalDart d) (coin : PortCoin d) :
      shiftPhysicalDart x (A.nextHead a coin) = D.nextHead (shiftPhysicalDart x a) coin := by
    cases a with
    | inr t => rfl
    | inl a =>
      change shiftPhysicalDart x (A.nextHead (.inl a) coin) = D.nextHead (.inl (shiftState x a)) coin
      have hb : D.outgoing (shiftState x a).1 = A.outgoing a.1 := (hout a.1).symm
      simp only [PortWalkChart.nextHead,hb]
      cases h : selectPhysicalPort (A.outgoing a.1) coin with
      | none => rfl
      | some p => exact hend (a.1,p)
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [PortWalkChart.headAt,hnext,ih]

end LorentzMirror.Homogenization
