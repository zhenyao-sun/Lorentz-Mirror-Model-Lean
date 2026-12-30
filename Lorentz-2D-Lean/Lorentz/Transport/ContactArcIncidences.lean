module

public import Lorentz.Transport.ContactIncidenceSplit

@[expose] public section

namespace Lorentz.Transport

open Exposure Surgery Network Network.ExposedWire Network.PhysicalEnergy

variable {inside active : Finset Vertex}

def contactSecondTail (old : Pairing) (a c : Direction) (q : Fin 3) : Direction :=
  if q = 0 then c else old.mate a

theorem contactSecondTail_ne (old : Pairing) (a c : Direction) (hne : a ≠ c) (q : Fin 3) :
    a ≠ contactSecondTail old a c q := by
  unfold contactSecondTail
  split
  · exact hne
  · exact (old.mate_ne a).symm

theorem contactSecondTail_separated (old : Pairing) (a c : Direction)
    (hne : a ≠ c) (hsep : old.mate a ≠ c) (q : Fin 3) :
    (contactPairingAt old a c q).mate a ≠ contactSecondTail old a c q := by
  obtain ⟨h11,_,h21,_⟩ := contactPairingAt_ports old a c hne hsep
  fin_cases q
  · exact hsep
  · change (contactPairingAt old a c 1).mate a ≠ old.mate a
    rw [h11]
    exact hsep.symm
  · change (contactPairingAt old a c 2).mate a ≠ old.mate a
    rw [h21]
    intro he
    exact hne (by simpa using (congrArg old.mate he).symm)

/-- The two endpoint labels of a displayed wire in the four-port graph
agree with the two actual outer ports of its physical pairing. -/
theorem contactFourPorts_wire_labels (geo : PhysicalEnergy.Geometry) (ω : Config) (x : Vertex)
    (hx : x ∈ inside) (hopen : ContactOpenSpokes (active := active) ω x hx)
    (a c : Direction) (hne : a ≠ c) (hsep : (ω x).mate a ≠ c) (q : Fin 3) (j : Fin 2) :
    let old := ω x
    let d := if j = 0 then a else contactSecondTail old a c q
    let loc := fun k ↦ Sum.inl (endVertex (contactOuterPort ω x hx hopen k))
    (contactFourPorts geo ω x hx hopen a c).wires q j =
      Wire.unit (loc d) (loc ((contactPairingAt old a c q).mate d)) := by
  intro old d loc
  obtain ⟨h11,h12,h21,h22⟩ := contactPairingAt_ports old a c hne hsep
  fin_cases q <;> fin_cases j
  · rfl
  · rfl
  · change Wire.unit (loc a) (loc c) = Wire.unit (loc a) (loc ((contactPairingAt old a c 1).mate a))
    rw [h11]
  · change Wire.unit (loc (old.mate a)) (loc (old.mate c)) =
      Wire.unit (loc (old.mate a)) (loc ((contactPairingAt old a c 1).mate (old.mate a)))
    rw [h12]
  · change Wire.unit (loc a) (loc (old.mate c)) = Wire.unit (loc a) (loc ((contactPairingAt old a c 2).mate a))
    rw [h21]
  · change Wire.unit (loc (old.mate a)) (loc c) =
      Wire.unit (loc (old.mate a)) (loc ((contactPairingAt old a c 2).mate (old.mate a)))
    rw [h22]

/-- Include the two incidence classes in the full fixed-index four-port
network. Grid, terminal penalties and weak connections are excluded. -/
def fourPortOrdinaryIncidence (geo : PhysicalEnergy.Geometry) (ω : Config) (x : Vertex)
    (hx : x ∈ inside) (hopen : ContactOpenSpokes (active := active) ω x hx) :
    (Incidence (ContactCommonWire ω x hx hopen) ⊕ Incidence (Fin 2)) ↪
      Incidence (ContactNetworkIndex inside active geo ω x hx hopen ⊕ Fin 2) where
  toFun
  | .inl (e,b) => (.inl (.inl (.inl (.inl e))), b)
  | .inr (j,b) => (.inr j,b)
  inj' := by
    rintro (⟨e,b⟩ | ⟨e,b⟩) (⟨g,c⟩ | ⟨g,c⟩) h
    · have he := Sum.inl.inj (Sum.inl.inj (Sum.inl.inj (Sum.inl.inj (congrArg Prod.fst h))))
      have hb := congrArg Prod.snd h
      exact congrArg Sum.inl (Prod.ext he hb)
    · have he : (Sum.inl (.inl (.inl (.inl e))) : ContactNetworkIndex inside active geo ω x hx hopen ⊕ Fin 2) =
          Sum.inr g := congrArg Prod.fst h
      cases he
    · have he : (Sum.inr e : ContactNetworkIndex inside active geo ω x hx hopen ⊕ Fin 2) =
          Sum.inl (.inl (.inl (.inl g))) := congrArg Prod.fst h
      cases he
    · have he := Sum.inr.inj (congrArg Prod.fst h)
      have hb := congrArg Prod.snd h
      exact congrArg Sum.inr (Prod.ext he hb)

/-- In the finite four-port graph, the orientation of each displayed
ordinary incidence uses the actual departing and arriving vertex
of its physical switched wire. -/
theorem contactFourPorts_orientedEndpoints (geo : PhysicalEnergy.Geometry) (axis : Bool)
    (ω : Config) (x : Vertex) (hx : x ∈ inside) (hnot : x ∉ active)
    (hopen : ContactOpenSpokes (active := active) ω x hx) (a c : Direction)
    (hne : a ≠ c) (hsep : (ω x).mate a ≠ c) (q : Fin 3)
    (j : Incidence (ContactCommonWire ω x hx hopen) ⊕ Incidence (Fin 2)) :
    let old := ω x
    let p := contactPairingAt old a c q
    let η := switch ω x p
    let split := contactIncidenceSplit ω x hx hnot hopen p a (contactSecondTail old a c q)
      (contactSecondTail_ne old a c hne q) (contactSecondTail_separated old a c hne hsep q)
    let G := (contactFourPorts geo ω x hx hopen a c).graph (contactCommonNetwork geo axis ω x hx hopen) q
    let inc := fourPortOrdinaryIncidence geo ω x hx hopen j
    (G inc.1).weight = 1 ∧
      endpoint G inc = .free (.inl ((exterior η).depart (split j))) ∧
      endpoint G (Exterior.reverseDart inc) = .free (.inl ((exterior η).arrive (split j))) := by
  intro old p η split G inc
  rcases j with ⟨e,s⟩ | ⟨k,s⟩
  · have hG : G (.inl (.inl (.inl (.inl e)))) =
      Wire.unit (.inl (tailVertex ω e.val)) (.inl (headVertex ω e.val)) := rfl
    have hs₀ := contactCommonWireOutput_end ω x hx hnot hopen p e false
    have hs₁ := contactCommonWireOutput_end ω x hx hnot hopen p e true
    change endEquiv η (_,false) = _ at hs₀
    change endEquiv η (_,true) = _ at hs₁
    cases s <;> simp only [split, contactIncidenceSplit_common, commonOutputDart,
      Function.Embedding.coe_prodMap, Prod.map_apply, Function.Embedding.refl_apply,
      inc, fourPortOrdinaryIncidence, Function.Embedding.coeFn_mk, endpoint, Exterior.reverseDart,
      Bool.not_false, Bool.not_true, hG, Wire.unit,
      ite_true, Bool.false_eq_true, ite_false, Exterior.arrive, depart_exterior,
      hs₀, hs₁] <;> exact ⟨True.intro,rfl,rfl⟩
  · let d := if k = 0 then a else contactSecondTail old a c q
    let wire := contactOutputPort ω x hx hopen p d
    let za : ResponseVertex geo inside active := .inl (endVertex (contactOuterPort ω x hx hopen d))
    let zb : ResponseVertex geo inside active := .inl (endVertex (contactOuterPort ω x hx hopen (p.mate d)))
    have hG : G (.inr k) = Wire.unit za zb :=
      contactFourPorts_wire_labels geo ω x hx hopen a c hne hsep q k
    have hD : (.inl ((exterior η).depart wire) : ResponseVertex geo inside active) = za := by
      rw [depart_exterior]
      exact congrArg (fun z ↦ Sum.inl (endVertex z)) (contactOutputPort_end ω x hx hopen p d)
    have hA : (.inl ((exterior η).arrive wire) : ResponseVertex geo inside active) = zb := by
      rw [arrive_exterior, contactOutputPort_end, contact_outerPort_other_switch ω x hx hnot hopen]
    cases s
    · change (G (.inr k)).weight = 1 ∧ (G (.inr k)).tail =
        .free (.inl ((exterior η).depart wire)) ∧ (G (.inr k)).head = .free (.inl ((exterior η).arrive wire))
      rw [hG,hD,hA]
      exact ⟨rfl,rfl,rfl⟩
    · change (G (.inr k)).weight = 1 ∧ (G (.inr k)).head =
        .free (.inl ((exterior η).depart (Exterior.reverseDart wire))) ∧
          (G (.inr k)).tail = .free (.inl ((exterior η).arrive (Exterior.reverseDart wire)))
      rw [hG,Exterior.arrive_reverse]
      change 1 = 1 ∧ Endpoint.free zb = .free (.inl ((exterior η).arrive wire)) ∧
        Endpoint.free za = .free (.inl ((exterior η).depart wire))
      rw [hD,hA]
      exact ⟨rfl,rfl,rfl⟩

end Lorentz.Transport
