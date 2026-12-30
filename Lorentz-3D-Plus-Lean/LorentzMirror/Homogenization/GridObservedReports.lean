import LorentzMirror.Homogenization.GridCoreStability
import LorentzMirror.Homogenization.CommonPathSigns
import LorentzMirror.Moments.PhysicalExposureBridge
import LorentzMirror.Moments.ActualAssignment

open Filter MeasureTheory
open scoped Classical unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero B]

/-- The pairing observed at one named port of the infinite retained
report. Core membership is the actual aligned marked-grid event. -/
noncomputable def infiniteGridKnown (ω : Environment d) (core : Set (Site d))
    (a : State d) : Option (Port d) :=
  if a.1 ∈ core then none else some (ω a.1 a.2)

/-- For every named dart the outside-core pairing report eventually
agrees with the corresponding infinite report. -/
theorem markedGrid_exposureKnown_eventually_ae
    (lineCap trailCap incompleteCap expansion : ℝ) (mark : Site d → Bool)
    (ω : Environment d) (digits : Fin d → ℕ → Fin b) (hb : 0 < b)
    (rate : I) (hpos : 0 < (rate : ℝ)) (hex : ∀ x, ∀ᶠ n in atTop, x ∈ digitRootBox B digits n) :
    ∀ᵐ cut ∂latticeCutLaw d rate, ∀ a : State d, ∀ᶠ n in atTop,
      ∀ hx : a.1 ∈ digitRootBox B digits n,
        (CutVolume.mk (digitRootBox B digits n) cut).exposureKnown ω
          (finiteMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion mark ω digits cut n)
          ⟨a.1,hx⟩ a.2 =
        infiniteGridKnown ω
          (infiniteMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion mark ω digits cut) a := by
  filter_upwards [markedGridCore_eventually_ae lineCap trailCap incompleteCap expansion mark ω digits
    hb rate hpos hex] with cut hcore a
  filter_upwards [hcore a.1] with n hn _
  simp only [CutVolume.exposureKnown, infiniteGridKnown, hn]

/-- Substitution of the physical marked report into the common-star
coupling gives convergence of the actual signed outgoing charts. -/
theorem markedGrid_portWalkChart_eventually_ae
    (lineCap trailCap incompleteCap expansion : ℝ) (mark : Site d → Bool)
    (ω : Environment d) (digits : Fin d → ℕ → Fin b) (hb : 0 < b)
    (rate : I) (hpos : 0 < (rate : ℝ)) (rank : State d → ℕ) (hr : Function.Injective rank)
    (bits : State d → Bool) (hex : ∀ x, ∀ᶠ n in atTop, x ∈ digitRootBox B digits n) :
    ∀ᵐ cut ∂latticeCutLaw d rate,
      let core := finiteMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion mark ω digits
      let K := infiniteMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion mark ω digits
      let A := infinitePhysicalPortWalkChart ω cut (K cut) (sharedInfiniteForward ω cut rank bits)
      let Aₙ n :=
        let V := CutVolume.mk (digitRootBox B digits n) cut
        physicalPortWalkChart V ω (core cut n)
          (V.orientationFromSigns ω (core cut n) (sharedPhysicalPathSigns V ω rank hr bits))
      (∀ x, ∀ᶠ n in atTop, (Aₙ n).outgoing x = A.outgoing x) ∧
        (∀ x p, p ∈ A.outgoing x → ∀ᶠ n in atTop, (Aₙ n).jumpEnd (x,p) = A.jumpEnd (x,p)) :=
  physicalPortWalkChart_eventually_ae ω rate hpos rank hr bits (digitRootBox B digits)
    (finiteMarkedGridCore lineCap trailCap incompleteCap expansion mark ω digits)
    (infiniteMarkedGridCore lineCap trailCap incompleteCap expansion mark ω digits) hex
    (markedGridCore_eventually_ae lineCap trailCap incompleteCap expansion mark ω digits hb rate hpos hex)

private theorem source_shared_exact (V : CutVolume d) (ω : Environment d) (core : Finset (Site d))
    (rank : State d → ℕ) (hr : Function.Injective rank) (bits : State d → Bool) (t : V.Terminal) :
    (V.orientationFromSigns ω core (sharedPhysicalPathSigns V ω rank hr bits)).forward
      (V.terminalJump ω core t) =
      sharedPathForward rank bits t.val.state (V.terminalExit ω t).val.state := by
  change (sharedPhysicalPathSigns V ω rank hr bits).forward
    (V.pathEntry ω (V.terminalJump ω core t).val) = _
  rw [V.pathEntry_terminalJump]
  change sharedPathForward rank bits t.val.state
    (fullJumpTerminalName V ω (V.reverseJump ω ∅ ((V.terminalPathEquiv ω) t))) = _
  rw [show V.reverseJump ω ∅ ((V.terminalPathEquiv ω) t) =
    V.terminalPathEquiv ω (V.terminalExit ω t) from
      ((V.terminalPathEquiv ω).apply_symm_apply _).symm]
  rfl

/-- At each genuine cut half the source flag and the true exit
stabilize jointly, across every choice of finite retained core. -/
theorem cutSource_readout_eventually_ae (ω : Environment d) (rate : I) (hpos : 0 < (rate : ℝ))
    (rank : State d → ℕ) (hr : Function.Injective rank) (bits : State d → Bool)
    (boxes : ℕ → Finset (Site d)) (hex : ∀ x, ∀ᶠ n in atTop, x ∈ boxes n) :
    ∀ᵐ cut ∂latticeCutLaw d rate, ∀ a : State d, cut (physicalBond a) = true →
      ∃ n z, terminalReadout ω (infiniteKept cut) (reverseState a) = some (n,z) ∧
        ∀ᶠ i in atTop, let V := CutVolume.mk (boxes i) cut
          ∃ t : V.Terminal, t.val.state = a ∧ (V.terminalExit ω t).val.state = z ∧
            ∀ core, (V.orientationFromSigns ω core
                (sharedPhysicalPathSigns V ω rank hr bits)).forward (V.terminalJump ω core t) =
              sharedPathForward rank bits a z := by
  filter_upwards [all_cut_terminals_have_traversal_ae ω rate hpos] with cut hTrav a ha
  obtain ⟨n,hn⟩ := hTrav (reverseState a) (by simpa using ha)
  let z := stateAt ω (reverseState a) n
  refine ⟨n,z,terminalReadout_eq_some_iff.mpr ⟨hn,rfl⟩,?_⟩
  filter_upwards [hex a.1,eventually_box_traversal ω cut hn boxes hex] with i hi htrav
  let V : CutVolume d := ⟨boxes i,cut⟩
  let x : V.PortAt := (⟨a.1,hi⟩,a.2)
  have ht : V.IsTerminated x := (V.terminated_iff_not_kept x).mpr fun hh =>
    (physicalBond_mem_keptBonds.mp hh).1 (show cut (physicalBond a) = true from ha)
  let t : V.Terminal := ⟨x,ht⟩
  have hstate : t.val.state = a := rfl
  obtain ⟨m,hm⟩ := terminalReadout_cutVolume V ω t
  rw [hstate] at hm
  change terminalReadout ω (keptBonds (boxes i) (cutSet cut)) (reverseState a) = _ at hm
  rw [terminalReadout_eq_some_iff.mpr ⟨htrav,rfl⟩] at hm
  have hExit : (V.terminalExit ω t).val.state = z :=
    (congrArg Prod.snd (Option.some.inj hm)).symm
  refine ⟨t,hstate,hExit,fun core => ?_⟩
  rw [source_shared_exact,hstate,hExit]

/-- The initial outgoing walk position is the physical opposite dart
of the source's first return, with direct terminal-to-terminal arrows
included. This initial position stabilizes together with its length. -/
theorem cutSource_firstHead_eventually_ae (ω : Environment d) (rate : I) (hpos : 0 < (rate : ℝ))
    (boxes : ℕ → Finset (Site d)) (core : (PhysicalBond d → Bool) → ℕ → Finset (Site d))
    (K : (PhysicalBond d → Bool) → Set (Site d)) (hex : ∀ x, ∀ᶠ n in atTop, x ∈ boxes n)
    (hcore : ∀ᵐ cut ∂latticeCutLaw d rate, ∀ x, ∀ᶠ n in atTop, x ∈ core cut n ↔ x ∈ K cut) :
    ∀ᵐ cut ∂latticeCutLaw d rate, ∀ a : State d, cut (physicalBond a) = true →
      ∃ m head, namedReturn ω cut (K cut) (.inr a) = some (m,head) ∧
        ∀ᶠ i in atTop, let V := CutVolume.mk (boxes i) cut
          ∀ t : V.Terminal, t.val.state = a →
            (V.alternating ω (core cut i)).length (V.terminalJump ω (core cut i) t) = m ∧
            finiteDartName V (V.reverseJump ω (core cut i)
              (V.terminalJump ω (core cut i) t)).val.val = head := by
  filter_upwards [all_cut_terminals_have_traversal_ae ω rate hpos,hcore]
    with cut hTrav hCore a ha
  obtain ⟨n,hn⟩ := hTrav (reverseState a) (by simpa using ha)
  let w := fullNamedPathWitness_of_traversal ω cut a hn (k := 1) (by omega) hn.positive
  have hw : (namedStep ω cut ∅)^[n+1] (.inr a) = .inr w.last := w.finish
  obtain ⟨m,hm,_,hstop,hprev⟩ := exists_namedFirstReturn_of_terminal ω cut (K cut) (.inr a)
    (n+1) (by omega) hw
  refine ⟨m,(namedStep ω cut (K cut))^[m] (.inr a),
    namedReturn_eq_of_witness ω cut (K cut) _ m hm hstop hprev,?_⟩
  filter_upwards [eventually_finiteFirstReturn_name_eq ω cut (K cut) boxes (core cut)
    (.inr a) m hm hex hCore hstop hprev] with i hi
  dsimp only
  intro t ht
  exact hi _ (congrArg Sum.inr ht)

end LorentzMirror.Homogenization
