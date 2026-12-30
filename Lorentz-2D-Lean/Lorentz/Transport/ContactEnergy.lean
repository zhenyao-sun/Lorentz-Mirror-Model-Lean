module

public import Lorentz.Transport.ContactWireList
public import Lorentz.Transport.ResponseGraph
public import Lorentz.NetworkFourPort

@[expose] public section

namespace Lorentz.Transport

open Exposure Surgery Network Network.ExposedWire Network.PhysicalEnergy

variable {inside active : Finset Vertex}

noncomputable instance contactWireEndFintype : Fintype (WireEnd inside active) := Fintype.ofFinite _

noncomputable def contactPenaltyCost (geo : PhysicalEnergy.Geometry) (axis : Bool)
    (u : ResponseVertex geo inside active → ℝ) (a : ExposedVertex inside active) : ℝ :=
  (responsePenalty geo axis a).weight * (responsePenalty geo axis a).step u ^ 2

noncomputable def contactStepSq (ω : Config) {geo : PhysicalEnergy.Geometry}
    (u : ResponseVertex geo inside active → ℝ) (e : Wires inside active ω) : ℝ :=
  (u (.inl (tailVertex ω e)) - u (.inl (headVertex ω e)))^2

/-- The terminal penalties are one per physical boundary leaf, regardless
of how those leaves are paired by the ordinary wires. -/
theorem physicalPenalty_sum_eq (geo : PhysicalEnergy.Geometry) (axis : Bool) (ω : Config)
    (u : ResponseVertex geo inside active → ℝ) :
    (∑ e : Wires inside active ω, (contactPenaltyCost geo axis u (tailVertex ω e) +
        contactPenaltyCost geo axis u (headVertex ω e))) =
      ∑ a : WireEnd inside active, contactPenaltyCost geo axis u (endVertex a) := by
  rw [← (endEquiv ω).sum_comp (fun a ↦ contactPenaltyCost geo axis u (endVertex a))]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro e _
  simp [Fintype.sum_bool,tailVertex,headVertex,exterior,add_comm]

abbrev ContactNetworkIndex (inside active : Finset Vertex) (geo : PhysicalEnergy.Geometry)
    (ω : Config) (x : Vertex) (hx : x ∈ inside) (hopen : ContactOpenSpokes (active := active) ω x hx) :=
  ((ContactCommonWire ω x hx hopen ⊕ WireEnd inside active) ⊕ GridWire geo inside) ⊕ Active inside active

/-- The common physical network includes the unchanged ordinary wires,
all of the terminal penalties, the coarse grid, and all active attachments. -/
noncomputable def contactCommonNetwork (geo : PhysicalEnergy.Geometry) (axis : Bool)
    (ω : Config) (x : Vertex) (hx : x ∈ inside)
    (hopen : ContactOpenSpokes (active := active) ω x hx) :
    Graph (ResponseVertex geo inside active) (ContactNetworkIndex inside active geo ω x hx hopen) :=
  let common : Graph (ResponseVertex geo inside active) (ContactCommonWire ω x hx hopen) :=
    fun a ↦ Wire.unit (.inl (tailVertex ω a.val)) (.inl (headVertex ω a.val))
  let pins : Graph (ResponseVertex geo inside active) (WireEnd inside active) :=
    fun a ↦ responsePenalty geo axis (endVertex a)
  ((common.join pins).join (responseGridWire geo axis)).join (responseConnection geo)

theorem contactCommonNetwork_energy (geo : PhysicalEnergy.Geometry) (axis : Bool)
    (ω : Config) (x : Vertex) (hx : x ∈ inside) (hopen : ContactOpenSpokes (active := active) ω x hx)
    (u : ResponseVertex geo inside active → ℝ) :
    energy (contactCommonNetwork geo axis ω x hx hopen) u =
      ((∑ a : ContactCommonWire ω x hx hopen, contactStepSq ω u a.val) +
        ∑ a : WireEnd inside active, contactPenaltyCost geo axis u (endVertex a)) +
        energy (responseGridWire geo axis) u + energy (responseConnection geo) u := by
  unfold contactCommonNetwork
  rw [energy_join,energy_join,energy_join]
  simp only [energy, contactPenaltyCost, Wire.unit, Wire.step, Endpoint.label, one_mul, contactStepSq]

/-- Reversing a wire orientation has no effect on its squared energy
step. A named physical incidence accounts for its wire exactly once. -/
theorem contactOutputPort_stepSq {geo : PhysicalEnergy.Geometry} (ω : Config) (x : Vertex) (hx : x ∈ inside)
    (hnot : x ∉ active) (hopen : ContactOpenSpokes (active := active) ω x hx) (p : Pairing) (d : Direction)
    (u : ResponseVertex geo inside active → ℝ) :
    contactStepSq (switch ω x p) u (contactOutputPort ω x hx hopen p d).1 =
      (u (.inl (endVertex (contactOuterPort ω x hx hopen d))) -
        u (.inl (endVertex (contactOuterPort ω x hx hopen (p.mate d)))))^2 := by
  let η := switch ω x p
  let inc := contactOutputPort ω x hx hopen p d
  have hd : (exterior η).depart inc = endVertex (contactOuterPort ω x hx hopen d) := by
    rw [depart_exterior, contactOutputPort_end]
  have ha : (exterior η).arrive inc = endVertex (contactOuterPort ω x hx hopen (p.mate d)) := by
    rw [arrive_exterior, contactOutputPort_end, contact_outerPort_other_switch ω x hx hnot hopen]
  change contactStepSq η u inc.1 = _
  rw [← hd, ← ha]
  rcases inc with ⟨a, side⟩
  cases side
  · rfl
  · change (u (.inl (tailVertex η a)) - u (.inl (headVertex η a)))^2 =
        (u (.inl (headVertex η a)) - u (.inl (tailVertex η a)))^2
    ring

/-- The physical minimization problem is exactly the common exterior
plus the two ordinary wires with their actual endpoint matching.
The equality holds for all labels and consequently for first variations. -/
theorem contactOutput_energy (geo : PhysicalEnergy.Geometry) (axis : Bool)
    (ω : Config) (x : Vertex) (hx : x ∈ inside) (hnot : x ∉ active)
    (hopen : ContactOpenSpokes (active := active) ω x hx) (p : Pairing)
    (d e : Direction) (hne : d ≠ e) (hsep : p.mate d ≠ e)
    (u : ResponseVertex geo inside active → ℝ) :
    energy (responseGraph geo axis (switch ω x p)) u =
      energy (contactCommonNetwork geo axis ω x hx hopen) u +
        (u (.inl (endVertex (contactOuterPort ω x hx hopen d))) -
          u (.inl (endVertex (contactOuterPort ω x hx hopen (p.mate d)))))^2 +
        (u (.inl (endVertex (contactOuterPort ω x hx hopen e))) -
          u (.inl (endVertex (contactOuterPort ω x hx hopen (p.mate e)))))^2 := by
  classical
  let η := switch ω x p
  let f := contactCommonWireOutput ω x hx hnot hopen p
  let affected := contactAffectedWires ω x hx hopen p
  let sq := contactStepSq η u
  have hsum : (∑ e' : Wires inside active η, sq e') =
      (∑ a : ContactCommonWire ω x hx hopen, contactStepSq ω u a.val) +
        (sq (contactOutputPort ω x hx hopen p d).1 + sq (contactOutputPort ω x hx hopen p e).1) := by
    have hparts := Finset.sum_sdiff (Finset.subset_univ affected) (f := sq)
    rw [← contactCommonWireOutput_range ω x hx hnot hopen p,Finset.sum_map] at hparts
    have hSq (a : ContactCommonWire ω x hx hopen) : sq (f a) = contactStepSq ω u a.val := by
      have htail := congrArg endVertex (contactCommonWireOutput_end ω x hx hnot hopen p a false)
      have hhead := congrArg endVertex (contactCommonWireOutput_end ω x hx hnot hopen p a true)
      change tailVertex η (f a) = tailVertex ω a.val at htail
      change headVertex η (f a) = headVertex ω a.val at hhead
      unfold sq contactStepSq
      rw [htail,hhead]
    change (∑ a : ContactCommonWire ω x hx hopen, sq (f a)) +
      (∑ e' ∈ affected, sq e') = _ at hparts
    rw [Finset.sum_congr rfl (fun a _ ↦ hSq a)] at hparts
    have hdistinct : (contactOutputPort ω x hx hopen p d).1 ≠ (contactOutputPort ω x hx hopen p e).1 := by
      intro h
      rcases (contactOutputPort_sameWire_iff ω x hx hnot hopen p d e).mp h with h' | h'
      · exact hne h'
      · exact hsep (by simpa using congrArg p.mate h')
    rw [show affected = {_ , _} from contactAffectedWires_eq_pair ω x hx hnot hopen p d e hne hsep,
      Finset.sum_insert (by simpa using hdistinct), Finset.sum_singleton] at hparts
    exact hparts.symm
  have hOrd : energy (responseOrdinaryBlock geo axis η) u =
      (∑ e' : Wires inside active η, sq e') + ∑ a : WireEnd inside active, contactPenaltyCost geo axis u (endVertex a) := by
    unfold energy
    rw [Fintype.sum_prod_type, ← physicalPenalty_sum_eq geo axis η u, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e' _
    simp only [Fin.sum_univ_three, responseOrdinaryBlock]
    norm_num
    simp only [sq, contactStepSq, contactPenaltyCost, Wire.unit, Wire.step, Endpoint.label, one_mul]
    ring
  rw [responseGraph, energy_join, energy_join, hOrd, hsum, contactCommonNetwork_energy]
  simp only [sq,η,contactOutputPort_stepSq _ _ _ hnot]
  ring

end Lorentz.Transport
