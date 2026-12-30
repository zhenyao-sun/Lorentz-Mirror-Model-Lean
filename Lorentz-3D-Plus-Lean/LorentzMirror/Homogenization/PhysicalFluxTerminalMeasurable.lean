import LorentzMirror.Homogenization.PhysicalFluxMomentTransport

open MeasureTheory Set
open scoped Classical BigOperators

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]

local instance fluxTerminalDartSpace : MeasurableSpace (PhysicalDart d) := ⊤
local instance fluxTerminalDartSingleton : MeasurableSingletonClass (PhysicalDart d) := ⟨fun _ => trivial⟩
local instance fluxTerminalReturnSpace : MeasurableSpace (Option (ℕ × PhysicalDart d)) := ⊤
local instance fluxTerminalEndpointSpace : MeasurableSpace (Option (PhysicalDart d)) := ⊤
local instance fluxTerminalBoxSpace : MeasurableSpace (Finset (Site d)) := ⊤
local instance fluxTerminalBoxSingleton : MeasurableSingletonClass (Finset (Site d)) := ⟨fun _ => trivial⟩

private theorem measurable_fluxFiniteBoxCut (n : ℕ) :
    Measurable (fun z : RootedSignedSample b d => finiteBoxCut (rootedCurrentVolume (B := B) n z)) := by
  apply measurable_pi_iff.mpr
  intro e
  have hs : MeasurableSet {z : RootedSignedSample b d | ∀ x ∈ e, x ∈
      (rootedCurrentVolume (B := B) n z).sites} :=
    measurable_fst (measurableSet_sampleBox_containsBond (B := B) n e)
  exact (((measurable_pi_apply e).comp measurable_sampleCut).comp measurable_fst).ite hs measurable_const

private noncomputable def rootedFluxFullEndpoint (n : ℕ) (a : State d)
    (z : RootedSignedSample b d) : Option (PhysicalDart d) :=
  finiteCurrentEndpoint (rootedCurrentVolume (B := B) n z) (sampleMatching z.1) ∅ (.inr a)

private theorem measurable_rootedFluxFullEndpoint (n : ℕ) (a : State d) :
    Measurable (rootedFluxFullEndpoint (B := B) (b := b) n a) := by
  unfold rootedFluxFullEndpoint finiteCurrentEndpoint
  simp only [Finset.coe_empty]
  exact (measurable_of_countable (Option.map Prod.snd)).comp
    (measurable_namedReturn (measurable_sampleMatching.comp measurable_fst)
      (measurable_fluxFiniteBoxCut (B := B) (b := b) n)
      (K := fun _ => (∅ : Set (Site d))) (fun _ => MeasurableSet.empty)
      (measurable_const (a := (Sum.inr a : PhysicalDart d))))

private theorem terminal_iff_finiteBoxCut (V : CutVolume d) (p : V.PortAt) :
    V.IsTerminated p ↔ finiteBoxCut V (physicalBond p.state) = true := by
  have h : (∀ x ∈ physicalBond p.state, x ∈ V.sites) ↔ p.neighbor ∈ V.sites := by
    change (∀ x ∈ s(p.1.val,p.neighbor), x ∈ V.sites) ↔ p.neighbor ∈ V.sites
    simp only [Sym2.mem_iff]
    exact ⟨fun hh => hh p.neighbor (Or.inr rfl),fun hn _ hx => by
      rcases hx with rfl | rfl
      · exact p.1.property
      · exact hn⟩
  unfold finiteBoxCut CutVolume.IsTerminated
  rw [propext h]
  by_cases hs : p.neighbor ∈ V.sites <;> simp [hs]

private theorem terminalFluxForward_exact (V : CutVolume d) (ω : Environment d) (K : Finset (Site d))
    (rank : State d → ℕ) (hr : Function.Injective rank) (bits : State d → Bool) (t : V.Terminal) :
    (V.orientationFromSigns ω K (sharedPhysicalPathSigns V ω rank hr bits)).forward
      (V.terminalJump ω K t) =
        sharedPathForward rank bits t.val.state (V.terminalExit ω t).val.state := by
  change (sharedPhysicalPathSigns V ω rank hr bits).forward (V.pathEntry ω (V.terminalJump ω K t).val) = _
  rw [V.pathEntry_terminalJump]
  change sharedPathForward rank bits t.val.state
    (fullJumpTerminalName V ω (V.reverseJump ω ∅ ((V.terminalPathEquiv ω) t))) = _
  rw [show V.reverseJump ω ∅ ((V.terminalPathEquiv ω) t) =
    V.terminalPathEquiv ω (V.terminalExit ω t) from ((V.terminalPathEquiv ω).apply_symm_apply _).symm]
  rfl

private noncomputable def rootedFiniteFluxTerminalGate (rank : State d → ℕ) (n : ℕ) (a : State d)
    (z : RootedSignedSample b d) : Prop :=
  a.1 ∈ (rootedCurrentVolume (B := B) n z).sites ∧
    finiteBoxCut (rootedCurrentVolume (B := B) n z) (physicalBond a) = true ∧
    ((rootedFluxFullEndpoint (B := B) n a z).elim false
      (fun t => t.elim (fun _ => false) (sharedPathForward rank z.2 a))) = true

private theorem measurableSet_rootedFiniteFluxTerminalGate (rank : State d → ℕ) (n : ℕ) (a : State d) :
    MeasurableSet {z : RootedSignedSample b d | rootedFiniteFluxTerminalGate (B := B) rank n a z} := by
  have hsite : MeasurableSet {z : RootedSignedSample b d | a.1 ∈
        (rootedCurrentVolume (B := B) n z).sites} :=
    ((measurable_sampleBox (B := B) n).comp measurable_fst)
      ((Set.to_countable {Q : Finset (Site d) | a.1 ∈ Q}).measurableSet)
  have hcut : MeasurableSet {z : RootedSignedSample b d | finiteBoxCut
      (rootedCurrentVolume (B := B) n z) (physicalBond a) = true} :=
    ((measurable_pi_apply (physicalBond a)).comp (measurable_fluxFiniteBoxCut (B := B) (b := b) n))
      (measurableSet_singleton true)
  let f (z : RootedSignedSample b d) (t : Option (PhysicalDart d)) : Bool :=
    t.elim false (fun q => q.elim (fun _ => false) (sharedPathForward rank z.2 a))
  have hf : Measurable (Function.uncurry f) := by
    apply measurable_from_prod_countable_left
    rintro (_ | q)
    · exact measurable_const
    · cases q with
      | inl x => exact measurable_const
      | inr x =>
        change Measurable (fun z : RootedSignedSample b d => sharedPathForward rank z.2 a x)
        unfold sharedPathForward
        split
        · exact (measurable_pi_apply a).comp measurable_snd
        · exact (measurable_of_countable Bool.not).comp ((measurable_pi_apply x).comp measurable_snd)
  have hm := hf.comp (measurable_id.prodMk (measurable_rootedFluxFullEndpoint (B := B) n a))
  exact hsite.inter (hcut.inter (hm (measurableSet_singleton true)))


private theorem rootedFluxFullEndpoint_of_terminal (n : ℕ) (a : State d) (z : RootedSignedSample b d)
    (t : (rootedCurrentVolume (B := B) n z).Terminal) (ht : t.val.state = a) :
    rootedFluxFullEndpoint (B := B) n a z =
      some (.inr (((rootedCurrentVolume (B := B) n z).terminalExit (sampleMatching z.1) t).val.state)) := by
  let V := rootedCurrentVolume (B := B) n z
  let ω := sampleMatching z.1
  have h := namedCurrentEndpoint_of_jump V ω ∅ (V.terminalJump ω ∅ t)
  have he : V.reverseJump ω ∅ (V.terminalJump ω ∅ t) = V.terminalJump ω ∅ (V.terminalExit ω t) :=
    ((V.terminalPathEquiv ω).apply_symm_apply _).symm
  rw [he] at h
  change finiteCurrentEndpoint V ω ∅ (.inr t.val.state) = _ at h
  rwa [ht] at h

/-- The measurable terminal flag selects the unique original finite
outgoing arrow at a terminal label, including artificial boundaries. -/
private theorem rootedFiniteFluxTerminalGate_iff_arrow (L M K h : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (n : ℕ) (a : State d)
    (z : RootedSignedSample b d) :
    let V := rootedCurrentVolume (B := B) n z
    let C := rootedCurrentCore (B := B) L M K h n z
    let ω := sampleMatching z.1
    let O := V.orientationFromSigns ω C (rootedCurrentSigns (B := B) rank hr n z)
    rootedFiniteFluxTerminalGate (B := B) rank n a z ↔
      ∃ e : V.Arrow ω C O, finiteDartName V e.val.val.val = .inr a := by
  intro V C ω O
  constructor
  · rintro ⟨hs,hcut,hbit⟩
    let p : V.PortAt := (⟨a.1,hs⟩,a.2)
    have hp : p.state = a := rfl
    let t : V.Terminal := ⟨p,(terminal_iff_finiteBoxCut V p).mpr (by simpa only [hp] using hcut)⟩
    have ht : t.val.state = a := hp
    have hb : sharedPathForward rank z.2 a (V.terminalExit ω t).val.state = true := by
      rw [rootedFluxFullEndpoint_of_terminal n a z t ht] at hbit
      exact hbit
    have hf : O.forward (V.terminalJump ω C t) = true := by
      rw [show O.forward (V.terminalJump ω C t) =
        sharedPathForward rank z.2 t.val.state (V.terminalExit ω t).val.state from
          terminalFluxForward_exact V ω C rank hr z.2 t,ht]
      exact hb
    exact ⟨⟨V.terminalJump ω C t,hf⟩,congrArg Sum.inr ht⟩
  · rintro ⟨e,he⟩
    have hterminal (q : V.Dart) (hq : finiteDartName V q = .inr a) :
        ∃ t : V.Terminal, q = .inr t ∧ t.val.state = a := by
      cases q with
      | inl p => exact (Sum.inl_ne_inr hq).elim
      | inr t => exact ⟨t,rfl,Sum.inr.inj hq⟩
    obtain ⟨t,ht,hta⟩ := hterminal e.val.val.val he
    have heq := V.terminalJump_unique ω C t e.val ht
    have hs : a.1 ∈ V.sites := by rw [← hta]; exact t.val.1.property
    have hcut : finiteBoxCut V (physicalBond a) = true := by
      rw [← hta]
      exact (terminal_iff_finiteBoxCut V t.val).mp t.property
    refine ⟨hs,hcut,?_⟩
    rw [rootedFluxFullEndpoint_of_terminal n a z t hta]
    change sharedPathForward rank z.2 a (V.terminalExit ω t).val.state = true
    rw [← hta,← terminalFluxForward_exact V ω C rank hr z.2 t,← heq]
    exact e.property


/-- Measurability of the true terminal departure-slot moment,
including the midpoint coordinates of artificial box terminals. -/
theorem measurable_rootedFiniteFluxSlotMoment_terminal (L M K h : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (n : ℕ) (a : State d) (i : Fin d) (r : ℕ) :
    Measurable (rootedFiniteFluxSlotMoment (B := B) (b := b) L M K h rank hr n (.inr a) i r) := by
  let S := {z : RootedSignedSample b d | rootedFiniteFluxTerminalGate (B := B) rank n a z}
  let E (z : RootedSignedSample b d) :=
    finiteCurrentEndpoint (rootedCurrentVolume (B := B) n z) (sampleMatching z.1)
      (rootedCurrentCore (B := B) L M K h n z) (.inr a)
  let g (e : Option (PhysicalDart d)) :=
    (e.map (fun t => |rootedDartPosition t i - rootedDartPosition (.inr a) i|^r)).getD 0
  have hE : Measurable E := measurable_rootedFiniteEndpoint L M K h n (.inr a)
  have hS : MeasurableSet S := measurableSet_rootedFiniteFluxTerminalGate rank n a
  have hm : Measurable (fun z => if z ∈ S then g (E z) else 0) :=
    ((measurable_of_countable g).comp hE).ite hS measurable_const
  convert hm using 1
  funext z
  let V := rootedCurrentVolume (B := B) n z
  let C := rootedCurrentCore (B := B) L M K h n z
  let ω := sampleMatching z.1
  let O := V.orientationFromSigns ω C (rootedCurrentSigns (B := B) rank hr n z)
  change finiteFluxSlotMoment V ω C O (.inr a) i r = if z ∈ S then g (E z) else 0
  have hg : z ∈ S ↔ ∃ e : V.Arrow ω C O, finiteDartName V e.val.val.val = .inr a :=
    rootedFiniteFluxTerminalGate_iff_arrow L M K h rank hr n a z
  by_cases hz : z ∈ S
  · obtain ⟨e,he⟩ := hg.mp hz
    rw [if_pos hz,← he,finiteFluxSlotMoment_at_arrow,finiteDisplacement_eq_named]
    have hh : E z = some (finiteDartName V (V.reverseJump ω C e.val).val.val) := by
      change finiteCurrentEndpoint V ω C (.inr a) = _
      rw [← he]
      exact namedCurrentEndpoint_of_jump V ω C e.val
    simp only [hh,g,Option.map_some,Option.getD_some,he]
  · rw [if_neg hz]
    unfold finiteFluxSlotMoment
    exact Finset.sum_eq_zero fun e _ => if_neg fun he => hz (hg.mpr ⟨e,he⟩)


/-- The complete finite physical departure-slot observable is measurable. -/
theorem measurable_rootedFiniteFluxSlotMoment (L M K h : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (n : ℕ) (a : PhysicalDart d) (i : Fin d) (r : ℕ) :
    Measurable (rootedFiniteFluxSlotMoment (B := B) (b := b) L M K h rank hr n a i r) := by
  cases a with
  | inl q => exact measurable_rootedFiniteFluxSlotMoment_core L M K h rank hr n q i r
  | inr q => exact measurable_rootedFiniteFluxSlotMoment_terminal L M K h rank hr n q i r

end LorentzMirror.Homogenization
