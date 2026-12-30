module

public import Lorentz.Transport.ContactArcIncidences
public import Lorentz.Transport.ResponseArc

@[expose] public section

namespace Lorentz.Transport

open Exposure Surgery Network Network.ExposedWire Network.PhysicalEnergy
open scoped Classical

variable {inside active : Finset Vertex}

noncomputable def contactCommonArc (geo : PhysicalEnergy.Geometry) (ω : Config)
    (x : Vertex) (hx : x ∈ inside) (hopen : ContactOpenSpokes (active := active) ω x hx)
    (P : Finset (Active inside active)) :
    Finset (Incidence (ContactNetworkIndex inside active geo ω x hx hopen)) :=
  ((Finset.univ : Finset (Incidence (ContactCommonWire ω x hx hopen))).filter fun i ↦
    ∃ z ∈ P, (exterior ω).depart (i.1.val,i.2) = .inl z).map
    ⟨fun i ↦ (.inl (.inl (.inl i.1)),i.2),by
      intro u v h
      have h₁ := congrArg (fun i : Incidence (ContactNetworkIndex inside active geo ω x hx hopen) ↦ i.1) h
      have h₂ := congrArg (fun i : Incidence (ContactNetworkIndex inside active geo ω x hx hopen) ↦ i.2) h
      exact Prod.ext (Sum.inl.inj (Sum.inl.inj (Sum.inl.inj h₁))) h₂⟩

noncomputable def contactPortArc (ω : Config) (x : Vertex) (hx : x ∈ inside)
    (hopen : ContactOpenSpokes (active := active) ω x hx) (a c : Direction) (q : Fin 3)
    (P : Finset (Active inside active)) : Finset (Incidence (Fin 2)) :=
  let p := contactPairingAt (ω x) a c q
  Finset.univ.filter fun i ↦ ∃ z ∈ P,
    (exterior (switch ω x p)).depart (affectedOutputDart ω x hx hopen p a
      (contactSecondTail (ω x) a c q) i) = .inl z

private theorem fourPort_departs (ω : Config)
    (x : Vertex) (hx : x ∈ inside) (hnot : x ∉ active)
    (hopen : ContactOpenSpokes (active := active) ω x hx) (p : Pairing) (a c : Direction)
    (hne : a ≠ c) (hsep : p.mate a ≠ c) (i : Incidence (ContactCommonWire ω x hx hopen)) :
    (exterior (switch ω x p)).depart ((contactIncidenceSplit ω x hx hnot hopen p a c hne hsep) (.inl i)) =
      (exterior ω).depart (i.1.val,i.2) := by
  rw [contactIncidenceSplit_common,depart_exterior,depart_exterior]
  exact congrArg endVertex (contactCommonWireOutput_end ω x hx hnot hopen p i.1 i.2)

private theorem contactArcIncidences_eq_map (geo : PhysicalEnergy.Geometry) (ω : Config)
    (x : Vertex) (hx : x ∈ inside) (hnot : x ∉ active)
    (hopen : ContactOpenSpokes (active := active) ω x hx) (a c : Direction)
    (hne : a ≠ c) (hsep : (ω x).mate a ≠ c) (q : Fin 3)
    (P : Finset (Active inside active)) :
    let p := contactPairingAt (ω x) a c q
    let split := contactIncidenceSplit ω x hx hnot hopen p a (contactSecondTail (ω x) a c q)
      (contactSecondTail_ne (ω x) a c hne q) (contactSecondTail_separated (ω x) a c hne hsep q)
    FourPorts.arcIncidences (contactCommonArc geo ω x hx hopen P) (contactPortArc ω x hx hopen a c q P) =
      ((activeArcIncidences (switch ω x p) P).map split.symm.toEmbedding).map
        (fourPortOrdinaryIncidence geo ω x hx hopen) := by
  intro p split
  ext i
  simp only [FourPorts.arcIncidences, contactCommonArc, contactPortArc, Finset.mem_disjUnion,
    Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, activeArcIncidences,
    Equiv.toEmbedding_apply]
  constructor
  · rintro (⟨_,⟨j,hj,rfl⟩,rfl⟩ | ⟨j,hj,rfl⟩)
    · refine ⟨.inl j,⟨split (.inl j),?_,split.symm_apply_apply _⟩,rfl⟩
      rw [fourPort_departs]
      exact hj
    · refine ⟨.inr j,⟨split (.inr j),?_,split.symm_apply_apply _⟩,rfl⟩
      rw [contactIncidenceSplit_affected]
      exact hj
  · rintro ⟨j,⟨k,hk,rfl⟩,rfl⟩
    have h := split.apply_symm_apply k
    rcases hj : split.symm k with j | j
    · rw [hj] at h
      subst k
      rw [fourPort_departs] at hk
      left
      exact ⟨_,⟨j,hk,rfl⟩,rfl⟩
    · rw [hj] at h
      subst k
      rw [contactIncidenceSplit_affected] at hk
      right
      exact ⟨j,hk,rfl⟩

private theorem directedStep_eq_endpoint {V E : Type*} (G : Graph V E)
    (u : V → ℝ) (i : Incidence E) :
    directedStep G u i = (endpoint G i).label u - (endpoint G (Exterior.reverseDart i)).label u := by
  rcases i with ⟨e,s⟩
  cases s <;> simp [directedStep, endpoint, Exterior.reverseDart, Wire.step] <;> ring

private theorem responseOrdinary_directedStep (geo : PhysicalEnergy.Geometry) (axis : Bool)
    (ω : Config) (i : Incidence (Wires inside active ω)) (u : ResponseVertex geo inside active → ℝ) :
    directedStep (responseGraph geo axis ω) u (responseOrdinaryWire geo ω i.1,i.2) =
      u (.inl ((exterior ω).depart i)) - u (.inl ((exterior ω).arrive i)) := by
  rcases i with ⟨e,s⟩
  unfold directedStep
  rw [responseGraph_ordinary]
  cases s <;> simp [Wire.unit,Wire.step,Endpoint.label,Exterior.depart,Exterior.arrive,
    Exterior.reverseDart] <;> ring

/-- The finite common and port incidence lists give exactly the sum of
ordinary active stars on the actual physical output. -/
theorem contactArc_energy_eq_stars (geo : PhysicalEnergy.Geometry) (axis : Bool) (ω : Config)
    (x : Vertex) (hx : x ∈ inside) (hnot : x ∉ active)
    (hopen : ContactOpenSpokes (active := active) ω x hx) (a c : Direction)
    (hne : a ≠ c) (hsep : (ω x).mate a ≠ c) (q : Fin 3) (P : Finset (Active inside active))
    (u : LabelVertex inside active → ℝ) :
    let p := contactPairingAt (ω x) a c q
    let G := (contactFourPorts geo ω x hx hopen a c).graph (contactCommonNetwork geo axis ω x hx hopen) q
    incidenceEnergy G (FourPorts.arcIncidences (contactCommonArc geo ω x hx hopen P)
        (contactPortArc ω x hx hopen a c q P)) (u ∘ responseVertexLabel geo) =
      ∑ k ∈ P, activeStar (switch ω x p) u k := by
  intro p G
  let η := switch ω x p
  let split := contactIncidenceSplit ω x hx hnot hopen p a (contactSecondTail (ω x) a c q)
    (contactSecondTail_ne (ω x) a c hne q) (contactSecondTail_separated (ω x) a c hne hsep q)
  rw [contactArcIncidences_eq_map geo ω x hx hnot hopen a c hne hsep q P,
    ← activeArc_responseEnergy_eq geo axis η P u]
  unfold incidenceEnergy activeArcResponseIncidences
  rw [Finset.sum_map,Finset.sum_map,Finset.sum_map]
  apply Finset.sum_congr rfl
  intro i _
  let j := split.symm i
  obtain ⟨_,hD,hA⟩ := contactFourPorts_orientedEndpoints geo axis ω x hx hnot hopen a c hne hsep q j
  have hsplit : (contactIncidenceSplit ω x hx hnot hopen p a (contactSecondTail (ω x) a c q)
      (contactSecondTail_ne (ω x) a c hne q) (contactSecondTail_separated (ω x) a c hne hsep q)) j = i :=
    split.apply_symm_apply i
  rw [hsplit] at hD hA
  change directedStep G (u ∘ responseVertexLabel geo)
      (fourPortOrdinaryIncidence geo ω x hx hopen j)^2 =
    (directedStep (responseGraph geo axis η) (u ∘ responseVertexLabel geo)
      (responseOrdinaryWire geo η i.1,i.2))^2
  rw [directedStep_eq_endpoint,hD,hA,responseOrdinary_directedStep]
  rfl

theorem contactArcIncidences_ports_and_heads (geo : PhysicalEnergy.Geometry) (axis : Bool) (ω : Config)
    (x : Vertex) (hx : x ∈ inside) (hnot : x ∉ active)
    (hopen : ContactOpenSpokes (active := active) ω x hx) (a c : Direction)
    (hne : a ≠ c) (hsep : (ω x).mate a ≠ c) (q : Fin 3) (P : Finset (Active inside active)) :
    let G := (contactFourPorts geo ω x hx hopen a c).graph (contactCommonNetwork geo axis ω x hx hopen) q
    ∀ i ∈ FourPorts.arcIncidences (contactCommonArc geo ω x hx hopen P)
      (contactPortArc ω x hx hopen a c q P), (G i.1).weight = 1 ∧
      ∃ k ∈ P, endpoint G i = .free (.inl (.inl k)) := by
  intro G i hi
  rw [contactArcIncidences_eq_map geo ω x hx hnot hopen a c hne hsep q P] at hi
  obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
  obtain ⟨z,hz,hjz⟩ := Finset.mem_map.mp hj
  have hp := (Finset.mem_filter.mp hz).2
  obtain ⟨w,hw,he⟩ := hp
  have hF := contactFourPorts_orientedEndpoints geo axis ω x hx hnot hopen a c hne hsep q j
  let split := contactIncidenceSplit ω x hx hnot hopen (contactPairingAt (ω x) a c q) a
    (contactSecondTail (ω x) a c q) (contactSecondTail_ne (ω x) a c hne q)
    (contactSecondTail_separated (ω x) a c hne hsep q)
  change split.symm z = j at hjz
  have hsplit : split j = z := by rw [← hjz, Equiv.apply_symm_apply]
  obtain ⟨hweight,hdepart,_⟩ := hF
  change endpoint G (fourPortOrdinaryIncidence geo ω x hx hopen j) =
    .free (.inl ((exterior (switch ω x (contactPairingAt (ω x) a c q))).depart (split j))) at hdepart
  rw [hsplit, he] at hdepart
  exact ⟨hweight,w,hw,hdepart⟩

/-- The physical fold voltage is chosen on the original grounded contact
graph with the actual four signed point loads. -/
noncomputable def contactCenteredVoltage (geo : PhysicalEnergy.Geometry) (axis : Bool) (ω : Config)
    (x : Vertex) (hx : x ∈ inside) (hnot : x ∉ active) (hweak : 0 < geo.weak)
    (hopen : ContactOpenSpokes (active := active) ω x hx) (a c : Direction)
    (hne : a ≠ c) (hsep : (ω x).mate a ≠ c) : ResponseVertex geo inside active → ℝ :=
  let p := contactFourPorts geo ω x hx hopen a c
  let G := p.graph (contactCommonNetwork geo axis ω x hx hopen) 0
  let hG := contactFourPorts_grounded geo axis ω x hx hnot hweak hopen a c hne hsep 0
  let load : (ResponseVertex geo inside active → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.proj (R := ℝ) (φ := fun _ : ResponseVertex geo inside active => ℝ) p.a +
    LinearMap.proj (R := ℝ) (φ := fun _ : ResponseVertex geo inside active => ℝ) p.b -
    LinearMap.proj (R := ℝ) (φ := fun _ : ResponseVertex geo inside active => ℝ) p.c -
    LinearMap.proj (R := ℝ) (φ := fun _ : ResponseVertex geo inside active => ℝ) p.d
  (exists_response G hG load).choose

theorem contactCenteredVoltage_response (geo : PhysicalEnergy.Geometry) (axis : Bool) (ω : Config)
    (x : Vertex) (hx : x ∈ inside) (hnot : x ∉ active) (hweak : 0 < geo.weak)
    (hopen : ContactOpenSpokes (active := active) ω x hx) (a c : Direction)
    (hne : a ≠ c) (hsep : (ω x).mate a ≠ c) :
    let p := contactFourPorts geo ω x hx hopen a c
    IsResponse (p.graph (contactCommonNetwork geo axis ω x hx hopen) 0) p.centeredLoad
      (contactCenteredVoltage geo axis ω x hx hnot hweak hopen a c hne hsep) := by
  intro p f
  let G := p.graph (contactCommonNetwork geo axis ω x hx hopen) 0
  let hG := contactFourPorts_grounded geo axis ω x hx hnot hweak hopen a c hne hsep 0
  let load : (ResponseVertex geo inside active → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.proj (R := ℝ) (φ := fun _ : ResponseVertex geo inside active => ℝ) p.a +
    LinearMap.proj (R := ℝ) (φ := fun _ : ResponseVertex geo inside active => ℝ) p.b -
    LinearMap.proj (R := ℝ) (φ := fun _ : ResponseVertex geo inside active => ℝ) p.c -
    LinearMap.proj (R := ℝ) (φ := fun _ : ResponseVertex geo inside active => ℝ) p.d
  change form G (contactCenteredVoltage geo axis ω x hx hnot hweak hopen a c hne hsep) f =
    p.centeredLoad f
  unfold contactCenteredVoltage
  simpa only [G, p, hG, load, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.proj_apply, FourPorts.centeredLoad] using (exists_response G hG load).choose_spec f

noncomputable def contactFoldLoad (geo : PhysicalEnergy.Geometry) (axis : Bool) (ω : Config)
    (x : Vertex) (hx : x ∈ inside) (hnot : x ∉ active) (hweak : 0 < geo.weak)
    (hopen : ContactOpenSpokes (active := active) ω x hx) (a c : Direction)
    (hne : a ≠ c) (hsep : (ω x).mate a ≠ c) (P : Finset (Active inside active)) : ℝ :=
  let p := contactFourPorts geo ω x hx hopen a c
  let G := p.graph (contactCommonNetwork geo axis ω x hx hopen) 0
  incidenceVariation G (FourPorts.arcIncidences (contactCommonArc geo ω x hx hopen P)
    (contactPortArc ω x hx hopen a c 0 P)) (contactCenteredVoltage geo axis ω x hx hnot hweak hopen a c hne hsep)

/-- The deterministic fold is witnessed in the actual stopped output
trace from either named active end. The trace supplies a visit index
for each head of the physical circuit arc. -/
theorem contactFoldLoad_physical_witness (geo : PhysicalEnergy.Geometry) (axis : Bool) (ω : Config)
    (x : Vertex) (hx : x ∈ inside) (hnot : x ∉ active) (hweak : 0 < geo.weak)
    (hopen : ContactOpenSpokes (active := active) ω x hx) (a c : Direction)
    (hne : a ≠ c) (hsep : (ω x).mate a ≠ c) (q : Fin 3) (P : Finset (Active inside active))
    (start : Active inside active) (hsP : start ∈ P)
    (hs : (.inl start : ExposedVertex inside active) = endVertex (contactOuterPort ω x hx hopen a) ∨
      (.inl start : ExposedVertex inside active) = endVertex (contactOuterPort ω x hx hopen ((ω x).mate a)))
    (incoming : Incidence (Wires inside active (switch ω x (contactPairingAt (ω x) a c q))))
    (color : ExposedVertex inside active → Fin 3) (length : ℕ)
    (hin : let η := switch ω x (contactPairingAt (ω x) a c q)
      (exterior η).arrive incoming = .inl start)
    (hcover : let η := switch ω x (contactPairingAt (ω x) a c q)
      ∀ w ∈ P, ∃ j ≤ length, responseArrival η incoming color j = .inl w) :
    let η := switch ω x (contactPairingAt (ω x) a c q)
    ∃ j ≤ length, contactFoldLoad geo axis ω x hx hnot hweak hopen a c hne hsep P ≤
      32 * (1 + responseResistance geo axis η hweak
        ((exterior η).arrive incoming) (responseArrival η incoming color j)) := by
  classical
  intro η
  let p := contactFourPorts geo ω x hx hopen a c
  let C := contactCommonNetwork geo axis ω x hx hopen
  let S := FourPorts.arcIncidences (contactCommonArc geo ω x hx hopen P) (contactPortArc ω x hx hopen a c 0 P)
  let Q := P.image (fun a ↦ (.inl (.inl a) : ResponseVertex geo inside active))
  let w₀ : ResponseVertex geo inside active := .inl (.inl start)
  have hS (i : Incidence (_ ⊕ Fin 2)) (hi : i ∈ S) :=
    contactArcIncidences_ports_and_heads geo axis ω x hx hnot hopen a c hne hsep 0 P i hi
  have hw : w₀ = p.a ∨ w₀ = p.b :=
    hs.imp (congrArg Sum.inl) (congrArg Sum.inl)
  obtain ⟨w,hwQ,hfold⟩ := p.fold_arc_le C
    (contactFourPorts_grounded geo axis ω x hx hnot hweak hopen a c hne hsep 0)
    (contactFourPorts_grounded geo axis ω x hx hnot hweak hopen a c hne hsep q)
    (contactCenteredVoltage_response geo axis ω x hx hnot hweak hopen a c hne hsep)
    S (fun i hi ↦ (hS i hi).1) Q (Finset.mem_image_of_mem _ hsP) hw (fun i hi ↦ by
      obtain ⟨z,hz,he⟩ := (hS i hi).2
      exact ⟨.inl (.inl z),Finset.mem_image_of_mem _ hz,he⟩)
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hwQ
  obtain ⟨j,hj,harrival⟩ := hcover z hz
  refine ⟨j,hj,?_⟩
  rw [contactFourPorts_resistance geo axis ω x hx hnot hweak hopen a c hne hsep q] at hfold
  rw [hin,harrival]
  exact hfold


end Lorentz.Transport
