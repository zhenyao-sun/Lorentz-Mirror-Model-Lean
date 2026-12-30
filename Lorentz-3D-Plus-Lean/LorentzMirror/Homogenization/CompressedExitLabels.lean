import LorentzMirror.Affine.PhysicalPosteriorPathMass
import LorentzMirror.Homogenization.PhysicalCovariance
import LorentzMirror.Homogenization.PhysicalWalkChart

open scoped Classical

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments

variable {d : ℕ} (V : CutVolume d) (ω : Environment d) (s : V.PathSigns ω)
  (core : Finset (Site d)) (flags : V.sites → Bool)
  (hblank : ∀ x, flags x = false → ω x.val = Matching.straight d)
  (hcore : ∀ x : V.sites, x.val ∈ core → flags x = true)

local notation "C" => (V.exposureCompression ω s core flags hblank)
local notation "J" => (V.exposureJumpLabelEquiv ω s core flags hblank hcore)

/-- The location of an occupied retained vertex in the physical box. -/
def physicalInteriorSite (x : V.Interior ω core) : Site d := x.val.val

theorem physicalInteriorSite_injective : Function.Injective (physicalInteriorSite V ω core) :=
  fun _ _ h => Subtype.ext (Subtype.ext h)

theorem physical_vertexSite_activeTail (e : V.Jump ω core) :
    Option.map (physicalInteriorSite V ω core) (DirectedNetwork.interiorOption (V.activeTail ω core e)) =
      V.vertexSite (V.tail ω core e) := by
  unfold CutVolume.activeTail
  split
  · rename_i x hx
    exact (congrArg V.vertexSite hx).symm
  · rename_i t ht
    exact (congrArg V.vertexSite ht).symm

/-- Exact tail incidence, with the original physical location retained. -/
theorem exposure_label_physicalTail (e : (C).Label) :
    Option.map (physicalInteriorSite V ω core) ((V.physicalGraph ω core s).tail (J e)) =
      (C).graph.tail e := by
  change Option.map (physicalInteriorSite V ω core)
    (DirectedNetwork.interiorOption (V.activeTail ω core (J e).val)) = _
  rw [physical_vertexSite_activeTail,V.exposureJumpLabel_tail_site]

/-- Exact head incidence, including terminal arrows. Together with the
checked label equivalence this identifies the row of available outgoing
labels at every occupied physical site. -/
theorem exposure_label_physicalHead (e : (C).Label) :
    Option.map (physicalInteriorSite V ω core) ((V.physicalGraph ω core s).head (J e)) =
      (C).graph.head e := by
  change Option.map (physicalInteriorSite V ω core)
    (DirectedNetwork.interiorOption (V.activeTail ω core (V.reverseJump ω core (J e).val))) = _
  rw [physical_vertexSite_activeTail]
  exact V.exposureJumpLabel_head_site ω s core flags hblank hcore e

private theorem originalSink_crosses_terminal
    (b : (V.exposureBoxOrientation ω s).graph.Sink) :
    ∃ t : V.Terminal, V.cross (V.elementaryLabelDart ω s b.val).val = .inr t := by
  rcases (V.exposureBoxOrientation ω s).head_eq_none_iff.mp b.property with ⟨o,ho,hcut⟩
  rw [ho]
  let x : V.PortAt := (⟨o.val.1,o.property.1⟩,o.val.2)
  have ht : V.IsTerminated x := (V.terminated_iff_not_kept x).2 hcut
  change ∃ t : V.Terminal, V.cross (.inl x) = .inr t
  exact ⟨⟨x,ht⟩,by rw [CutVolume.cross,dite_eq_left ht]⟩

/-- The actual assigned exit of a compressed source has the named
physical terminal of its full path. This identifies the payoff on the
fixed finite posterior with the true two-sided physical readout. -/
theorem compressed_assigned_exit_name
    (P : (V.exposureBoxOrientation ω s).ActiveCompletions flags (V.exposureKnown ω core))
    (hP : (V.exposureBoxOrientation ω s).Realizes ω P.val) (a : (C).Label) (t : V.Terminal)
    (hStart : (J a).val.val.val = .inr t) :
    let Q := (V.exposureBoxOrientation ω s).compressedCompletionsEquiv flags (V.exposureKnown ω core)
      (V.exposure_feasible ω s core flags hblank) P
    physicalArrowEnd V ω core (V.orientationFromSigns ω core s)
      (J ((C).graph.terminalOf Q.val Q.property a)) =
      .inr (V.terminalExit ω t).val.state := by
  let A := V.alternating ω (∅ : Finset (Site d))
  obtain ⟨b,hb,he⟩ := V.exposure_terminalOf_entry ω s core flags hblank hcore P hP a
  obtain ⟨u,hu⟩ := originalSink_crosses_terminal V ω s b
  have hSource : (J a).val = V.terminalJump ω core t :=
    V.terminalJump_unique ω core t _ hStart
  have hSink : A.cross (V.elementaryLabelDart ω s b.val) = (V.terminalJump ω ∅ u).val :=
    Subtype.ext hu
  have hEntry : V.pathEntry ω (V.elementaryLabelDart ω s b.val) =
      V.reverseJump ω ∅ (V.terminalPathEquiv ω u) := by
    rw [← V.reverseJump_reverseJump ω ∅ (V.pathEntry ω (V.elementaryLabelDart ω s b.val)),
      ← V.pathEntry_cross, hSink, V.pathEntry_terminalJump]
  rw [hSource,V.pathEntry_terminalJump,hEntry] at he
  have hExit : V.terminalExit ω t = u := by
    unfold CutVolume.terminalExit
    rw [he,V.reverseJump_reverseJump,Equiv.symm_apply_apply]
  dsimp only
  rw [hb, hExit]
  have hD := V.exposureJumpLabel_sink_dart ω s core flags hblank hcore b
  dsimp only at hD
  change finiteDartName V ((V.alternating ω core).opposite (J ((C).sink b).val).val).val = _
  rw [hD]
  exact congrArg (finiteDartName V) hu

end LorentzMirror.Homogenization
