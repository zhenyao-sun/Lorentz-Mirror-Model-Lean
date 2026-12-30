module

public import Lorentz.Transport.RegisteredContactOutputs
public import Lorentz.Transport.RetainedCircuitArc
public import Lorentz.Transport.ResponseReference

@[expose] public section

namespace Lorentz.Transport

open Exposure Geometry Surgery Function Network Network.ExposedWire Network.PhysicalEnergy
open scoped Classical

theorem other_pairing_cases (old p₁ p₂ q : Pairing) :
    p₁ ≠ old → p₂ ≠ old → p₁ ≠ p₂ → q ≠ old → q = p₁ ∨ q = p₂ := by
  revert old p₁ p₂ q
  decide

theorem contactPairingAt_alt (old : Pairing) (a c : Direction)
    (hne : a ≠ c) (hsep : old.mate a ≠ c) :
    contactPairingAt old a c 1 ≠ old ∧ contactPairingAt old a c 2 ≠ old ∧
      contactPairingAt old a c 1 ≠ contactPairingAt old a c 2 := by
  cases old <;> cases a <;> cases c <;>
    simp_all [contactPairingAt,crossPairing,pairingFor,Pairing.mate,Direction.opposite]

namespace RetainedContactChart

variable {ω : Config} {tag : Dart} {mark : Vertex} {r v : ℕ} {inside active : Finset Vertex}

set_option maxHeartbeats 550000 in
/-- The two electrical outputs of the actual retained contact are the
same two switches whose inverse is registered at each marked head.
The closed-passage case carries all its stars on one of these outputs. -/
theorem retainedElectricalOutputs {ι : Type*} (C : RetainedContactChart ω tag mark r v)
    (geo : PhysicalEnergy.Geometry) (axis : Bool) (hweak : 0 < geo.weak)
    (hb : circuitInBin (circuitTrace ω tag) v) (hv : 530 ≤ v) (k : Fin 256)
    (tile : ι → NominationTile) (S : ℝ) (t : ι ⊕ ι → ℝ) (ret : (C.returns k).returns)
    (hret : ret ∈ C.retainedReturns k (fun i ↦ (rotateContactTile^[C.turn.val]) (tile i)) S t
      (active.image (rotateVertex^[C.turn.val])))
    (hin : ∀ e ∈ circuitTrace ω tag, e.head ∈ inside)
    (hnodup : (circuitActiveHeads active (circuitTrace ω tag)).Nodup)
    (hpositive : 0 < (circuitActiveHeads active (circuitTrace ω tag)).length) :
    let P := contactArcHeads inside active (circuitTrace ω tag)
    ∃ (w : Vertex) (p₁ p₂ : Pairing) (b : Dart),
      b ∈ circuitTrace ω tag ∧ b.head = w ∧ w ∉ active ∧
      (∀ i, S < t (.inl i) → w ∉ (tile i).sites) ∧
      p₁ ≠ ω w ∧ p₂ ≠ ω w ∧ p₁ ≠ p₂ ∧
      (∀ y : Active inside active, y ∈ P →
        ω ∈ orientedPassageCandidates r v (switch ω w p₁) y.val ∧
        ω ∈ orientedPassageCandidates r v (switch ω w p₂) y.val) ∧
      let η₁ := switch ω w p₁
      let η₂ := switch ω w p₂
      ((∑ y ∈ P, activeStar ω (minimizer geo axis ω) y) =
        (∑ y ∈ P, activeStar η₁ (minimizer geo axis η₁) y) ∨
      ∃ (arc₁ : PhysicalResponseArc η₁ (completionColors η₁))
        (arc₂ : PhysicalResponseArc η₂ (completionColors η₂))
        (l r' : Active inside active) (Y : ℝ),
        l ∈ P ∧ r' ∈ P ∧ 0 ≤ Y ∧
        arc₁.length + 1 = (circuitActiveHeads active (circuitTrace ω tag)).length ∧
        arc₂.length + 1 = (circuitActiveHeads active (circuitTrace ω tag)).length ∧
        (exterior η₁).arrive arc₁.left = .inl l ∧ (exterior η₁).arrive arc₁.right = .inl r' ∧
        (exterior η₂).arrive arc₂.left = .inl l ∧ (exterior η₂).arrive arc₂.right = .inl r' ∧
        ContactActiveEndpoints active (circuitTrace ω (successor ω b)) l.val r'.val ∧
        ContactArcFoldWitness geo axis η₁ hweak arc₁ Y ∧ ContactArcFoldWitness geo axis η₂ hweak arc₂ Y ∧
        (∑ y ∈ P, activeStar ω (minimizer geo axis ω) y) ≤ 2656152 *
          (contactArcStarGap geo axis η₁ P l r' + contactArcStarGap geo axis η₂ P l r' +
            physicalArcResponse geo axis η₁ hweak arc₁ Y + physicalArcResponse geo axis η₂ hweak arc₂ Y)) := by
  intro P
  obtain ⟨w,q₁,q₂,base,hFirst,hSite,hq₁,hq₂,hq,hbit,hinv⟩ := C.registerBothPhysicalOutputs hb hv k ret
  obtain ⟨_,hmask,hCommon⟩ := Finset.mem_filter.mp hret
  have hTile (i : ι) (hi : S < t (.inl i)) : w ∉ (tile i).sites := by
    intro hh
    exact hmask base hFirst i hi (hSite ▸ (mem_iteratedRotateContactTile_sites _ _ _).mpr hh)
  have hActive : w ∉ active := by
    intro ha
    obtain ⟨hReturn,hCircuit⟩ := transportFirstContact_mem ret.val base hFirst
    apply hCommon
    refine ⟨base.site,Finset.mem_inter.mpr ⟨?_,hCircuit⟩,?_⟩
    · exact Finset.mem_image.mpr ⟨w,ha,hSite.symm⟩
    · exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨base.dart,List.mem_of_mem_dropLast hReturn,rfl⟩)
  obtain ⟨cut,st,a,b,hb₀,ha,ha₀,hsite,hB,hDis⟩ := C.pullbackPhysicalReturn k ret base hFirst
  have hbW : b.head = w := (Equiv.injective rotateVertex |>.iterate C.turn.val) (hB.trans hSite)
  obtain ⟨_,_,_,hne,hsep,_⟩ := retainedCircuit_rotated_arc (active := active) ω tag C.periodic_original
    st b a hb₀ ha ha₀ hsite hin hDis hnodup hpositive
  let a₀ := (ω b.head).mate b.direction.opposite
  let c₀ := a.direction.opposite
  let p₁ := contactPairingAt (ω b.head) a₀ c₀ 1
  let p₂ := contactPairingAt (ω b.head) a₀ c₀ 2
  have hd : p₁ ≠ ω b.head ∧ p₂ ≠ ω b.head ∧ p₁ ≠ p₂ := contactPairingAt_alt _ _ _ hne hsep
  have hp₁ : p₁ ≠ ω w := by simpa only [hbW] using hd.1
  have hp₂ : p₂ ≠ ω w := by simpa only [hbW] using hd.2.1
  refine ⟨w,p₁,p₂,b,hb₀,hbW,hActive,hTile,hp₁,hp₂,hd.2.2,?_,?_⟩
  · intro y hy
    have hy₀ : y.val ≠ w := fun h ↦ hActive (h ▸ (Finset.mem_inter.mp y.property).2)
    obtain ⟨hL,hR⟩ := hinv y.val hy₀ ((contactArcHeads_mem_iff _ _).mp hy)
    constructor
    · rcases other_pairing_cases (ω w) q₁ q₂ p₁ hq₁ hq₂ hq hp₁ with h | h
      · exact h ▸ hL
      · exact h ▸ hR
    · rcases other_pairing_cases (ω w) q₁ q₂ p₂ hq₁ hq₂ hq hp₂ with h | h
      · exact h ▸ hL
      · exact h ▸ hR
  · have hd := retainedCircuit_physical_charges geo axis ω tag C.periodic_original hweak st b a hb₀ ha ha₀
      hsite hin hDis hnodup hpositive (by rwa [hbW])
    dsimp only at hd ⊢
    change _ = (∑ y ∈ P, activeStar (switch ω b.head p₁) (minimizer geo axis (switch ω b.head p₁)) y) ∨ _ at hd
    rw [← hbW]
    exact hd

end RetainedContactChart

end Lorentz.Transport
