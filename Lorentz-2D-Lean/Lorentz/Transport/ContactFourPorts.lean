module

public import Lorentz.Transport.ContactEnergy
public import Lorentz.NetworkFold

@[expose] public section

namespace Lorentz.Transport

open Exposure Surgery Network Network.ExposedWire Network.PhysicalEnergy

variable {inside active : Finset Vertex}

def contactPairingAt (old : Pairing) (a c : Direction) (q : Fin 3) : Pairing :=
  ![old, crossPairing old a (old.mate c), crossPairing old a c] q

theorem contactPairingAt_ports (old : Pairing) (a c : Direction)
    (hne : a ≠ c) (hsep : old.mate a ≠ c) :
    (contactPairingAt old a c 1).mate a = c ∧
    (contactPairingAt old a c 1).mate (old.mate a) = old.mate c ∧
    (contactPairingAt old a c 2).mate a = old.mate c ∧
    (contactPairingAt old a c 2).mate (old.mate a) = c := by
  cases old <;> cases a <;> cases c <;>
    simp_all [contactPairingAt, crossPairing, pairingFor, Pairing.mate, Direction.opposite]

theorem contactPairingAt_declared_switches (old : Pairing) (a c : Direction)
    (hne : a ≠ c) (hsep : old.mate a ≠ c) :
    contactPairingAt old a c 1 = crossPairing old c (old.mate a) ∧
      contactPairingAt old a c 2 = crossPairing old c a := by
  cases old <;> cases a <;> cases c <;>
    simp_all [contactPairingAt, crossPairing, pairingFor, Pairing.mate, Direction.opposite]

/-- Name the two ends of the circuit passage and then the two ends of
the other passage. Equal locations are permitted throughout. -/
noncomputable def contactFourPorts (geo : PhysicalEnergy.Geometry) (ω : Config) (x : Vertex)
    (hx : x ∈ inside) (hopen : ContactOpenSpokes (active := active) ω x hx)
    (a c : Direction) : FourPorts (ResponseVertex geo inside active) :=
  let loc (d : Direction) := Sum.inl (endVertex (contactOuterPort ω x hx hopen d))
  ⟨loc a, loc ((ω x).mate a), loc c, loc ((ω x).mate c)⟩

theorem contactFourPorts_energy (geo : PhysicalEnergy.Geometry) (axis : Bool)
    (ω : Config) (x : Vertex) (hx : x ∈ inside) (hnot : x ∉ active)
    (hopen : ContactOpenSpokes (active := active) ω x hx)
    (a c : Direction) (hne : a ≠ c) (hsep : (ω x).mate a ≠ c) (q : Fin 3)
    (u : ResponseVertex geo inside active → ℝ) :
    energy ((contactFourPorts geo ω x hx hopen a c).graph (contactCommonNetwork geo axis ω x hx hopen) q) u =
      energy (responseGraph geo axis (switch ω x (contactPairingAt (ω x) a c q))) u := by
  let old := ω x
  obtain ⟨h11,h12,h21,h22⟩ := contactPairingAt_ports old a c hne hsep
  let L (d : Direction) := u (.inl (endVertex (contactOuterPort ω x hx hopen d)))
  let En := energy (contactCommonNetwork geo axis ω x hx hopen) u
  fin_cases q
  · change energy ((contactFourPorts geo ω x hx hopen a c).graph
        (contactCommonNetwork geo axis ω x hx hopen) 0) u =
      energy (responseGraph geo axis (switch ω x (contactPairingAt old a c 0))) u
    rw [show contactPairingAt old a c 0 = old from rfl,
      contactOutput_energy geo axis ω x hx hnot hopen old a c hne hsep]
    unfold FourPorts.graph
    rw [energy_join]
    change En + _ = (En + (L a - L (old.mate a))^2) + (L c - L (old.mate c))^2
    have hE : energy ((contactFourPorts geo ω x hx hopen a c).wires 0) u =
        (L a - L (old.mate a))^2 + (L c - L (old.mate c))^2 := by
      simp [energy,Fin.sum_univ_two,FourPorts.wires,Wire.unit,Wire.step,Endpoint.label,contactFourPorts,L,old]
    rw [hE]
    ring
  · let p := contactPairingAt old a c 1
    have hb : a ≠ old.mate a := (old.mate_ne a).symm
    have hpb : p.mate a ≠ old.mate a := by
      rw [show p.mate a = c from h11]
      exact hsep.symm
    change _ = energy (responseGraph geo axis (switch ω x p)) u
    rw [contactOutput_energy geo axis ω x hx hnot hopen p a (old.mate a) hb hpb]
    unfold FourPorts.graph
    rw [energy_join]
    have hE : energy ((contactFourPorts geo ω x hx hopen a c).wires 1) u =
        (L a - L c)^2 + (L (old.mate a) - L (old.mate c))^2 := by
      simp [energy,Fin.sum_univ_two,FourPorts.wires,Wire.unit,Wire.step,Endpoint.label,contactFourPorts,L,old]
    change En + energy ((contactFourPorts geo ω x hx hopen a c).wires 1) u =
      En + (L a - L (p.mate a))^2 + (L (old.mate a) - L (p.mate (old.mate a)))^2
    rw [hE,show p.mate a = c from h11,show p.mate (old.mate a) = old.mate c from h12]
    ring
  · let p := contactPairingAt old a c 2
    have hb : a ≠ old.mate a := (old.mate_ne a).symm
    have hpb : p.mate a ≠ old.mate a := by
      rw [show p.mate a = old.mate c from h21]
      intro h
      exact hne (by simpa using (congrArg old.mate h).symm)
    change _ = energy (responseGraph geo axis (switch ω x p)) u
    rw [contactOutput_energy geo axis ω x hx hnot hopen p a (old.mate a) hb hpb]
    unfold FourPorts.graph
    rw [energy_join]
    have hE : energy ((contactFourPorts geo ω x hx hopen a c).wires 2) u =
        (L a - L (old.mate c))^2 + (L (old.mate a) - L c)^2 := by
      simp [energy,Fin.sum_univ_two,FourPorts.wires,Wire.unit,Wire.step,Endpoint.label,contactFourPorts,L,old]
    change En + energy ((contactFourPorts geo ω x hx hopen a c).wires 2) u =
      En + (L a - L (p.mate a))^2 + (L (old.mate a) - L (p.mate (old.mate a)))^2
    rw [hE,show p.mate a = old.mate c from h21,show p.mate (old.mate a) = c from h22]
    ring

private theorem responseVertexLabel_injective (geo : PhysicalEnergy.Geometry) :
    Function.Injective (responseVertexLabel (inside := inside) (active := active) geo) := by
  intro v w h
  rcases v with a | a <;> rcases w with b | b
  · exact congrArg Sum.inl (Sum.inl.inj h)
  · change (Sum.inl a : LabelVertex inside active) = Sum.inr b.val at h
    cases h
  · change (Sum.inr a.val : LabelVertex inside active) = Sum.inl b at h
    cases h
  · exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj h))

theorem responseGraph_minimizer_harmonic (geo : PhysicalEnergy.Geometry) (axis : Bool) (ω : Config) :
    IsHarmonic (responseGraph (inside := inside) (active := active) geo axis ω)
      (minimizer geo axis ω ∘ responseVertexLabel geo) := by
  classical
  apply (harmonic_iff_minimizes _ _).mpr
  intro v
  let lift (x : LabelVertex inside active) : ℝ :=
    if h : ∃ z, responseVertexLabel geo z = x then v h.choose else 0
  have hV : lift ∘ responseVertexLabel geo = v := by
    funext x
    have he : ∃ y, responseVertexLabel geo y = responseVertexLabel geo x := ⟨x,rfl⟩
    change (if h : ∃ z, responseVertexLabel geo z = responseVertexLabel geo x then v h.choose else 0) = _
    rw [dite_eq_left he]
    exact congrArg v (responseVertexLabel_injective geo he.choose_spec)
  rw [responseGraph_energy, ← hV, responseGraph_energy]
  exact (harmonic_iff_minimizes _ _).mp (minimizer_harmonic geo axis ω) lift

theorem contactFourPorts_harmonic (geo : PhysicalEnergy.Geometry) (axis : Bool)
    (ω : Config) (x : Vertex) (hx : x ∈ inside) (hnot : x ∉ active)
    (hopen : ContactOpenSpokes (active := active) ω x hx)
    (a c : Direction) (hne : a ≠ c) (hsep : (ω x).mate a ≠ c) (q : Fin 3) :
    let η := switch ω x (contactPairingAt (ω x) a c q)
    IsHarmonic ((contactFourPorts geo ω x hx hopen a c).graph (contactCommonNetwork geo axis ω x hx hopen) q)
      (minimizer geo axis η ∘ responseVertexLabel geo) := by
  intro η
  apply (harmonic_iff_minimizes _ _).mpr
  intro v
  rw [contactFourPorts_energy geo axis ω x hx hnot hopen a c hne hsep q,
    contactFourPorts_energy geo axis ω x hx hnot hopen a c hne hsep q]
  exact (harmonic_iff_minimizes _ _).mp (responseGraph_minimizer_harmonic geo axis η) v

private theorem networkVariations_of_energy_eq {V E F : Type*} [Fintype E] [Fintype F]
    (G : Graph V E) (H : Graph V F) (h : ∀ u, energy G u = energy H u) (u f : V → ℝ) :
    firstVariation G u f = firstVariation H u f ∧ variationEnergy G f = variationEnergy H f := by
  have h₁ := h (fun x ↦ u x + (1 : ℝ) * f x)
  have h₂ := h (fun x ↦ u x + (-1 : ℝ) * f x)
  rw [energy_perturb,energy_perturb,h u] at h₁ h₂
  constructor <;> linarith only [h₁,h₂]

private theorem contact_firstVariation_homogeneous {V I : Type*} [Fintype I]
    (A : Graph V I) (f g : V → ℝ) :
    firstVariation (homogeneous A) f g = form A f g := by
  unfold firstVariation form
  apply Finset.sum_congr rfl
  intro e _
  unfold homogeneous
  rcases A e with ⟨a,b,w,hw⟩
  cases a <;> cases b <;> rfl

private theorem networkForm_of_energy_eq {V E F : Type*} [Fintype E] [Fintype F]
    (G : Graph V E) (H : Graph V F) (h : ∀ u, energy G u = energy H u) (f g : V → ℝ) :
    form G f g = form H f g := by
  have hHom (u : V → ℝ) : energy (homogeneous G) u = energy (homogeneous H) u := by
    rw [energy_homogeneous,energy_homogeneous]
    exact (networkVariations_of_energy_eq G H h u u).2
  have hfirst := (networkVariations_of_energy_eq (homogeneous G) (homogeneous H) hHom f g).1
  exact (contact_firstVariation_homogeneous G f g).symm.trans
    (hfirst.trans (contact_firstVariation_homogeneous H f g))

theorem contactFourPorts_form (geo : PhysicalEnergy.Geometry) (axis : Bool)
    (ω : Config) (x : Vertex) (hx : x ∈ inside) (hnot : x ∉ active)
    (hopen : ContactOpenSpokes (active := active) ω x hx)
    (a c : Direction) (hne : a ≠ c) (hsep : (ω x).mate a ≠ c) (q : Fin 3)
    (u v : ResponseVertex geo inside active → ℝ) :
    form ((contactFourPorts geo ω x hx hopen a c).graph (contactCommonNetwork geo axis ω x hx hopen) q) u v =
      form (responseGraph geo axis (switch ω x (contactPairingAt (ω x) a c q))) u v :=
  networkForm_of_energy_eq _ _ (contactFourPorts_energy geo axis ω x hx hnot hopen a c hne hsep q) u v

theorem contactFourPorts_grounded (geo : PhysicalEnergy.Geometry) (axis : Bool)
    (ω : Config) (x : Vertex) (hx : x ∈ inside) (hnot : x ∉ active) (hweak : 0 < geo.weak)
    (hopen : ContactOpenSpokes (active := active) ω x hx)
    (a c : Direction) (hne : a ≠ c) (hsep : (ω x).mate a ≠ c) (q : Fin 3) :
    IsGrounded ((contactFourPorts geo ω x hx hopen a c).graph (contactCommonNetwork geo axis ω x hx hopen) q) := by
  intro f hf
  apply responseGraph_isGrounded geo axis (switch ω x (contactPairingAt (ω x) a c q)) hweak f
  rw [← form_self, ← contactFourPorts_form geo axis ω x hx hnot hopen a c hne hsep q, form_self]
  exact hf

theorem contactFourPorts_resistance (geo : PhysicalEnergy.Geometry) (axis : Bool)
    (ω : Config) (x : Vertex) (hx : x ∈ inside) (hnot : x ∉ active) (hweak : 0 < geo.weak)
    (hopen : ContactOpenSpokes (active := active) ω x hx)
    (a c : Direction) (hne : a ≠ c) (hsep : (ω x).mate a ≠ c) (q : Fin 3)
    (b d : ResponseVertex geo inside active) :
    let G := (contactFourPorts geo ω x hx hopen a c).graph (contactCommonNetwork geo axis ω x hx hopen) q
    let η := switch ω x (contactPairingAt (ω x) a c q)
    effectiveResistance G (contactFourPorts_grounded geo axis ω x hx hnot hweak hopen a c hne hsep q) b d =
      effectiveResistance (responseGraph geo axis η) (responseGraph_isGrounded geo axis η hweak) b d := by
  intro G η
  let hG := contactFourPorts_grounded geo axis ω x hx hnot hweak hopen a c hne hsep q
  let v := unitVoltage G hG b d
  have hv := unitVoltage_isUnitCurrent G hG b d
  have hvActual : IsUnitCurrent (responseGraph geo axis η) b d v := by
    intro f
    rw [← contactFourPorts_form geo axis ω x hx hnot hopen a c hne hsep q]
    exact hv f
  let A := responseGraph (inside := inside) (active := active) geo axis η
  let hA := responseGraph_isGrounded (inside := inside) (active := active) geo axis η hweak
  let u := unitVoltage A hA b d
  have hu := unitVoltage_isUnitCurrent A hA b d
  change variationEnergy G v = variationEnergy A u
  rw [hv.energy_eq,hu.energy_eq]
  exact (hu v).symm.trans ((form_symm A u v).trans (hvActual u))


end Lorentz.Transport
