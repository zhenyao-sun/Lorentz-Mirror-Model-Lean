module

public import Lorentz.Transport.ContactArcRegistration

@[expose] public section

namespace Lorentz.Transport

open Exposure Surgery Network Network.ExposedWire Network.PhysicalEnergy
open scoped Classical

variable {inside active : Finset Vertex}

theorem contactOutputPort_locations (ω : Config) (x : Vertex) (hx : x ∈ inside)
    (hnot : x ∉ active) (hopen : ContactOpenSpokes (active := active) ω x hx)
    (p : Pairing) (d : Direction) :
    let η := switch ω x p
    let port := contactOutputPort ω x hx hopen p d
    (exterior η).depart port = endVertex (contactOuterPort ω x hx hopen d) ∧
    (exterior η).arrive port = endVertex (contactOuterPort ω x hx hopen (p.mate d)) := by
  intro η port
  constructor
  · rw [depart_exterior, contactOutputPort_end]
  · rw [arrive_exterior, contactOutputPort_end, contact_outerPort_other_switch ω x hx hnot hopen]

theorem contactPortArc_mem_at_original_ends (ω : Config) (x : Vertex) (hx : x ∈ inside)
    (hnot : x ∉ active) (hopen : ContactOpenSpokes (active := active) ω x hx)
    (a c : Direction) (q : Fin 3) (hq : q ≠ 0) (P : Finset (Active inside active))
    (l r : Active inside active) (hl : l ∈ P) (hr : r ∈ P)
    (ha : endVertex (contactOuterPort ω x hx hopen a) = .inl l)
    (hb : endVertex (contactOuterPort ω x hx hopen ((ω x).mate a)) = .inl r) :
    (0,false) ∈ contactPortArc ω x hx hopen a c q P ∧
      (1,false) ∈ contactPortArc ω x hx hopen a c q P := by
  let p := contactPairingAt (ω x) a c q
  constructor
  · apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, l, hl, (contactOutputPort_locations ω x hx hnot hopen p a).1.trans ha⟩
  · apply Finset.mem_filter.mpr
    have h := (contactOutputPort_locations ω x hx hnot hopen p ((ω x).mate a)).1.trans hb
    refine ⟨Finset.mem_univ _, r, hr, ?_⟩
    simpa [affectedOutputDart, contactSecondTail, hq] using h

/-- The two fixed incoming starts are the reversals of the physical
wires as viewed from the old circuit endpoints. -/
noncomputable def contactIncoming (ω : Config) (x : Vertex) (hx : x ∈ inside)
    (hopen : ContactOpenSpokes (active := active) ω x hx)
    (a c : Direction) (q : Fin 3) (d : Direction) :
    Incidence (Wires inside active (switch ω x (contactPairingAt (ω x) a c q))) :=
  Exterior.reverseDart (contactOutputPort ω x hx hopen (contactPairingAt (ω x) a c q) d)

theorem contactIncoming_locations (ω : Config) (x : Vertex) (hx : x ∈ inside)
    (hnot : x ∉ active) (hopen : ContactOpenSpokes (active := active) ω x hx)
    (a c : Direction) (q : Fin 3) (d : Direction) :
    let η := switch ω x (contactPairingAt (ω x) a c q)
    let incoming := contactIncoming ω x hx hopen a c q d
    (exterior η).arrive incoming = endVertex (contactOuterPort ω x hx hopen d) ∧
    (exterior η).depart incoming =
      endVertex (contactOuterPort ω x hx hopen ((contactPairingAt (ω x) a c q).mate d)) := by
  intro η incoming
  obtain ⟨hd,ha⟩ := contactOutputPort_locations ω x hx hnot hopen (contactPairingAt (ω x) a c q) d
  refine ⟨?_,ha⟩
  change (exterior η).depart (Exterior.reverseDart (Exterior.reverseDart
    (contactOutputPort ω x hx hopen (contactPairingAt (ω x) a c q) d))) = _
  have hrev (i : Incidence (Wires inside active η)) :
      Exterior.reverseDart (Exterior.reverseDart i) = i := by
    rcases i with ⟨e,b⟩
    cases b <;> rfl
  rw [hrev]
  exact hd

theorem contactIncoming_steps (geo : PhysicalEnergy.Geometry) (axis : Bool) (ω : Config)
    (x : Vertex) (hx : x ∈ inside) (hnot : x ∉ active)
    (hopen : ContactOpenSpokes (active := active) ω x hx) (a c : Direction)
    (hne : a ≠ c) (hsep : (ω x).mate a ≠ c) (q : Fin 3) (hq : q ≠ 0) :
    let η := switch ω x (contactPairingAt (ω x) a c q)
    let u := minimizer geo axis η ∘ responseVertexLabel geo
    let p := contactFourPorts geo ω x hx hopen a c
    p.I q u = responseStep geo axis η (contactIncoming ω x hx hopen a c q a) ∧
      p.J q u = responseStep geo axis η (contactIncoming ω x hx hopen a c q ((ω x).mate a)) := by
  intro η u p
  obtain ⟨hl₁,hl₂⟩ := contactIncoming_locations ω x hx hnot hopen a c q a
  obtain ⟨hr₁,hr₂⟩ := contactIncoming_locations ω x hx hnot hopen a c q ((ω x).mate a)
  obtain ⟨h11,h12,h21,h22⟩ := contactPairingAt_ports (ω x) a c hne hsep
  change (exterior η).arrive (contactIncoming ω x hx hopen a c q a) = _ at hl₁
  change (exterior η).depart (contactIncoming ω x hx hopen a c q a) = _ at hl₂
  change (exterior η).arrive (contactIncoming ω x hx hopen a c q ((ω x).mate a)) = _ at hr₁
  change (exterior η).depart (contactIncoming ω x hx hopen a c q ((ω x).mate a)) = _ at hr₂
  unfold responseStep
  rw [hl₁, hl₂, hr₁, hr₂]
  have hqCases : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  rcases hqCases q with he | he | he
  · exact (hq he).elim
  · subst q
    rw [FourPorts.I_one, FourPorts.J_one, h11, h12]
    exact ⟨rfl, rfl⟩
  · subst q
    rw [FourPorts.I_two, FourPorts.J_two, h21, h22]
    exact ⟨rfl, rfl⟩

noncomputable def contactArcStarGap (geo : PhysicalEnergy.Geometry) (axis : Bool)
    (ω : Config) (P : Finset (Active inside active)) (l r : Active inside active) : ℝ :=
  (∑ k ∈ P, activeStar ω (minimizer geo axis ω) k) +
    (minimizer geo axis ω (.inl (.inl l)) - minimizer geo axis ω (.inl (.inl r))) ^ 2

/-- Both physical outputs control the original circuit's active star
sum, with the two actual endpoint drops and stopped-arc charges. -/
theorem contactArc_two_physical_outputs (geo : PhysicalEnergy.Geometry) (axis : Bool) (ω : Config)
    (x : Vertex) (hx : x ∈ inside) (hnot : x ∉ active) (hweak : 0 < geo.weak)
    (hopen : ContactOpenSpokes (active := active) ω x hx) (a c : Direction)
    (hne : a ≠ c) (hsep : (ω x).mate a ≠ c) (P : Finset (Active inside active))
    (l r : Active inside active) (hl : l ∈ P) (hr : r ∈ P)
    (ha : endVertex (contactOuterPort ω x hx hopen a) = .inl l)
    (hb : endVertex (contactOuterPort ω x hx hopen ((ω x).mate a)) = .inl r)
    (color₁ color₂ : ExposedVertex inside active → Fin 3)
    (arc₁ : PhysicalResponseArc (switch ω x (contactPairingAt (ω x) a c 1)) color₁)
    (arc₂ : PhysicalResponseArc (switch ω x (contactPairingAt (ω x) a c 2)) color₂)
    (hl₁ : arc₁.left = contactIncoming ω x hx hopen a c 1 a)
    (hr₁ : arc₁.right = contactIncoming ω x hx hopen a c 1 ((ω x).mate a))
    (hl₂ : arc₂.left = contactIncoming ω x hx hopen a c 2 a)
    (hr₂ : arc₂.right = contactIncoming ω x hx hopen a c 2 ((ω x).mate a)) :
    let η (q : Fin 3) := switch ω x (contactPairingAt (ω x) a c q)
    let Y := contactFoldLoad geo axis ω x hx hnot hweak hopen a c hne hsep P
    (∑ k ∈ P, activeStar ω (minimizer geo axis ω) k) ≤ 2656152 *
      (contactArcStarGap geo axis (η 1) P l r + contactArcStarGap geo axis (η 2) P l r +
        physicalArcResponse geo axis (η 1) hweak arc₁ Y +
        physicalArcResponse geo axis (η 2) hweak arc₂ Y) := by
  intro η Y
  let p := contactFourPorts geo ω x hx hopen a c
  let C := contactCommonNetwork geo axis ω x hx hopen
  let cArc := contactCommonArc geo ω x hx hopen P
  let portArc q := contactPortArc ω x hx hopen a c q P
  let u (q : Fin 3) : ResponseVertex geo inside active → ℝ :=
    minimizer geo axis (η q) ∘ responseVertexLabel geo
  let hG q := contactFourPorts_grounded geo axis ω x hx hnot hweak hopen a c hne hsep q
  let f q := unitVoltage (p.graph C q) (hG q) p.a p.b
  have hcommon : ∀ i ∈ cArc, (C i.1).weight = 1 := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
    rfl
  have hport q (hq : q ≠ 0) := contactPortArc_mem_at_original_ends ω x hx hnot hopen a c q hq P l r hl hr ha hb
  have h := p.two_output_arc C (u₀ := u 0) (u₁ := u 1) (u₂ := u 2) (f₁ := f 1) (f₂ := f 2)
    (contactFourPorts_harmonic geo axis ω x hx hnot hopen a c hne hsep 0)
    (contactFourPorts_harmonic geo axis ω x hx hnot hopen a c hne hsep 1)
    (contactFourPorts_harmonic geo axis ω x hx hnot hopen a c hne hsep 2)
    (contactCenteredVoltage_response geo axis ω x hx hnot hweak hopen a c hne hsep)
    (unitVoltage_isUnitCurrent (p.graph C 1) (hG 1) p.a p.b)
    (unitVoltage_isUnitCurrent (p.graph C 2) (hG 2) p.a p.b)
    cArc (portArc 0) (portArc 1) (portArc 2) hcommon
    (hport 1 (by decide)).1 (hport 1 (by decide)).2 (hport 2 (by decide)).1 (hport 2 (by decide)).2
  have hStar q : incidenceEnergy (p.graph C q) (FourPorts.arcIncidences cArc (portArc q)) (u q) =
      ∑ k ∈ P, activeStar (η q) (minimizer geo axis (η q)) k :=
    contactArc_energy_eq_stars geo axis ω x hx hnot hopen a c hne hsep q P _
  have hgap q : p.gap (u q) =
      minimizer geo axis (η q) (.inl (.inl l)) - minimizer geo axis (η q) (.inl (.inl r)) := by
    change minimizer geo axis (η q) (.inl (endVertex (contactOuterPort ω x hx hopen a))) -
      minimizer geo axis (η q) (.inl (endVertex (contactOuterPort ω x hx hopen ((ω x).mate a)))) = _
    rw [ha,hb]
  have hcharge (q : Fin 3) (hq : q ≠ 0) {color : ExposedVertex inside active → Fin 3}
      (arc : PhysicalResponseArc (η q) color)
      (hleft : arc.left = contactIncoming ω x hx hopen a c q a)
      (hright : arc.right = contactIncoming ω x hx hopen a c q ((ω x).mate a)) :
      responseCharge Y (variationEnergy (p.graph C q) (f q)) (p.I q (u q)) (p.J q (u q)) =
        physicalArcResponse geo axis (η q) hweak arc Y := by
    obtain ⟨hI,hJ⟩ := contactIncoming_steps geo axis ω x hx hnot hopen a c hne hsep q hq
    have hres : variationEnergy (p.graph C q) (f q) =
        responseResistance geo axis (η q) hweak ((exterior (η q)).arrive arc.left)
          ((exterior (η q)).arrive arc.right) := by
      rw [hleft, hright, (contactIncoming_locations ω x hx hnot hopen a c q a).1,
        (contactIncoming_locations ω x hx hnot hopen a c q ((ω x).mate a)).1]
      exact contactFourPorts_resistance geo axis ω x hx hnot hweak hopen a c hne hsep q p.a p.b
    unfold physicalArcResponse
    rw [hres, hleft, hright]
    exact congrArg₂ (responseCharge Y _) hI hJ
  have hzero : η 0 = ω := by
    change switch ω x (ω x) = ω
    funext y
    by_cases hy : y = x
    · subst y
      simp [switch]
    · simp [switch,hy]
  dsimp only at h
  change _ ≤ 2656152 * (_ + _ +
    responseCharge Y (variationEnergy (p.graph C 1) (f 1)) (p.I 1 (u 1)) (p.J 1 (u 1)) +
    responseCharge Y (variationEnergy (p.graph C 2) (f 2)) (p.I 2 (u 2)) (p.J 2 (u 2))) at h
  rw [hStar 0, hStar 1, hStar 2, hgap 1, hgap 2,
    hcharge 1 (by decide) arc₁ hl₁ hr₁, hcharge 2 (by decide) arc₂ hl₂ hr₂, hzero] at h
  exact h

end Lorentz.Transport
