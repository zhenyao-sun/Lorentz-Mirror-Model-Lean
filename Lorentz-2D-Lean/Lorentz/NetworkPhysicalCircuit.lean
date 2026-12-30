module

public import Lorentz.NetworkForest
public import Lorentz.NetworkPhysicalTrace

@[expose] public section

namespace Lorentz.Network.Exterior.RootForest

open Lorentz.Exposure

variable [Fintype E] [DecidableEq E] [DecidableEq V] {G : Exterior V E}
    (F : RootForest G) {inside active : Finset Vertex} (ω : Config)

/-- Interpret the ordinary edge names and the four removed spokes in
the same exposed graph. Each name carries its forward orientation. -/
structure PhysicalNames where
  vertex : Option V ↪ ExposedVertex inside active
  dart : E ⊕ Fin 4 → Incidence (ExposedWire.Wires inside active ω)
  names_injective : Function.Injective (fun e => (dart e).1)
  depart_eq : ∀ e, (ExposedWire.exterior ω).depart (dart e) = vertex (F.circuitWireEnds e).1
  arrive_eq : ∀ e, (ExposedWire.exterior ω).arrive (dart e) = vertex (F.circuitWireEnds e).2

namespace PhysicalNames

variable {F ω} (P : PhysicalNames (inside := inside) (active := active) F ω)

noncomputable def wireId (e : E ⊕ Fin 4) : Finset (WireEnd inside active) :=
  (ExposedWire.endEquiv ω (P.dart e)).wireId ω

omit [DecidableEq E] in
theorem wireId_injective : Function.Injective P.wireId := by
  intro e f h
  apply P.names_injective
  exact (ExposedWire.same_wireId_iff ω (P.dart e) (P.dart f)).mpr h

noncomputable def support {r : ℕ} (e : F.cross r) : Finset (Finset (WireEnd inside active)) :=
  (F.crossCircuitSupport e).image P.wireId

theorem support_card {r : ℕ} (e : F.cross r) :
    (P.support e).card = F.depth (G.tail e.val) + F.depth (G.head e.val) + 3 := by
  unfold support
  rw [Finset.card_image_of_injective _ P.wireId_injective, F.crossCircuitSupport_card]

theorem support_injective (r : ℕ) : Function.Injective (P.support (r := r)) := by
  intro e f h
  apply F.crossCircuitSupport_injective r
  exact Finset.image_injective P.wireId_injective h

/-- Adjacency along the physical wire set, retaining parallel edges
and the complete endpoint ID of every wire. -/
def Linked (S : Finset (Finset (WireEnd inside active))) (a b : ExposedVertex inside active) : Prop :=
  ∃ d : Incidence (ExposedWire.Wires inside active ω),
    (ExposedWire.endEquiv ω d).wireId ω ∈ S ∧
      (ExposedWire.exterior ω).depart d = a ∧ (ExposedWire.exterior ω).arrive d = b

theorem linked_map {r : ℕ} (e : F.cross r) {a b : Option V}
    (h : F.Linked (F.crossCircuitSupport e) a b) :
    Linked (ω := ω) (P.support e) (P.vertex a) (P.vertex b) := by
  obtain ⟨j, hj, h⟩ := h
  have hm : P.wireId j ∈ P.support e := Finset.mem_image_of_mem _ hj
  rcases h with h | h
  · exact ⟨P.dart j, hm, by rw [P.depart_eq, h], by rw [P.arrive_eq, h]⟩
  · let d := Exterior.reverseDart (P.dart j)
    have hsame : (ExposedWire.endEquiv ω d).wireId ω = P.wireId j :=
      (ExposedWire.same_wireId_iff ω d (P.dart j)).mp rfl
    refine ⟨d, hsame.symm ▸ hm, ?_, ?_⟩
    · change (ExposedWire.exterior ω).arrive (P.dart j) = _
      rw [P.arrive_eq, h]
    · change (ExposedWire.exterior ω).arrive (Exterior.reverseDart (P.dart j)) = _
      rw [Exterior.arrive_reverse, P.depart_eq, h]

/-- The image of the forest circuit is a closed chain in the actual
exposed graph, whose active projection visits distinct vertices. -/
theorem physical_closed_chain {r : ℕ} (e : F.cross r) :
    ((F.crossCircuitVertices e).map P.vertex ++ [P.vertex none]).IsChain
      (Linked (ω := ω) (P.support e)) ∧ ((F.crossCircuitVertices e).map P.vertex).Nodup := by
  constructor
  · change ((F.crossCircuitVertices e).map P.vertex ++ ([none] : List (Option V)).map P.vertex).IsChain _
    rw [← List.map_append, List.isChain_map]
    exact (F.crossCircuit_isClosedChain e).imp (fun _ _ h => P.linked_map e h)
  · exact List.Nodup.map P.vertex.injective (F.crossCircuitVertices_nodup e)

noncomputable def family (r : ℕ) : Finset (Finset (Finset (WireEnd inside active))) :=
  (F.cross r).attach.image P.support

theorem circuit_charge_eq_physical_sum (r : ℕ) :
    (∑ s ∈ F.crossCircuitFamily r, (1 / 3 : ℝ) ^ s.card) =
      ∑ s ∈ P.family r, (1 / 3 : ℝ) ^ s.card := by
  rw [← F.cross_charge_eq_circuit_sum]
  unfold family
  rw [Finset.sum_image (P.support_injective r).injOn]
  simp_rw [P.support_card]
  exact (Finset.sum_attach _ _).symm

end PhysicalNames
end Lorentz.Network.Exterior.RootForest

namespace Lorentz.Network

open Lorentz.Adaptive

/-- Exactly one third for each imposed color of a fixed finite record.
This is a counting result on a frozen uniform color space. -/
theorem uniform_fixed_colors_probability [Fintype V] [DecidableEq V]
    (sites : Finset V) (ref : V → Fin 3) :
    (∑ x : V → Fin 3, eventWeight (AgreeOn sites ref x) 1) /
      (Fintype.card (V → Fin 3) : ℝ) = (1 / 3 : ℝ) ^ sites.card := by
  classical
  let A := {x : V → Fin 3 // AgreeOn sites ref x}
  let B := {v : V // v ∉ sites}
  let e : A ≃ (B → Fin 3) :=
    { toFun := fun x v => x.val v.val
      invFun := fun x => ⟨fun v => if h : v ∈ sites then ref v else x ⟨v, h⟩, by
        intro v hv
        simp only [dite_eq_left hv]⟩
      left_inv := by
        intro x
        apply Subtype.ext
        funext v
        dsimp only
        split
        · exact x.property v ‹_›
        · rfl
      right_inv := by
        intro x
        funext v
        dsimp only
        rw [dite_eq_right v.property] }
  have hB : Fintype.card B = Fintype.card V - sites.card := by
    unfold B
    rw [Fintype.card_subtype_compl, Fintype.card_subtype]
    simp
  have hA : Fintype.card A = 3 ^ (Fintype.card V - sites.card) := by
    rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, hB]
  have hcount : (∑ x : V → Fin 3, eventWeight (AgreeOn sites ref x) 1) =
      (Fintype.card A : ℝ) := by
    rw [show Fintype.card A =
      (Finset.univ.filter (fun x => AgreeOn sites ref x)).card from Fintype.card_subtype _]
    simp only [eventWeight, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hcount, hA, Fintype.card_fun, Fintype.card_fin]
  push_cast
  have he : Fintype.card V = (Fintype.card V - sites.card) + sites.card :=
    (Nat.sub_add_cancel (Finset.card_le_univ _)).symm
  nth_rw 2 [he]
  rw [pow_add, one_div, inv_pow]
  field_simp

end Lorentz.Network

namespace Lorentz.Network.ExposedWire

open Lorentz.Exposure Function

variable {inside active : Finset Vertex} {ω η : Config}

/-- If an exposed wire's incoming dart is paired into the next
wire, the physical successor reaches that next outward dart after
a positive number of bonds, including the entire inactive segment. -/
theorem positive_iterate_of_wire_pair
    (hagree : ∀ x ∈ spliceInterior inside active, ω x = η x)
    {a b : WireEnd inside active}
    (hpair : successor η (a.lastDart ω) = b.dart) :
    ∃ n : ℕ, 0 < n ∧ (successor η)^[n] a.dart = b.dart := by
  have hlast : a.lastDart η = a.lastDart ω := by
    have he := congrArg WireEnd.dart (other_agree_inactive a hagree).symm
    change (a.lastDart η).reverse = (a.lastDart ω).reverse at he
    simpa only [Dart.reverse_reverse] using congrArg Dart.reverse he
  rw [← hlast] at hpair
  unfold WireEnd.lastDart at hpair
  split at hpair
  · rename_i h
    let a' : CutStub (spliceInterior inside active) := ⟨a.dart, h, a.atStop⟩
    exact ⟨a'.exitIndex η + 1, Nat.succ_pos _, by rwa [iterate_succ_apply']⟩
  · exact ⟨1, by decide, hpair⟩

/-- A cyclic list of paired exposed wires yields a genuine periodic
lattice dart. This proof uses the actual length of every spliced wire. -/
theorem periodic_of_cyclic_wire_pairs
    (hagree : ∀ x ∈ spliceInterior inside active, ω x = η x)
    (a : WireEnd inside active) (tail : List (WireEnd inside active))
    (h : ((a :: tail) ++ [a]).IsChain
      (fun p q => successor η (p.lastDart ω) = q.dart)) :
    Periodic η a.dart := by
  have hrun (p q : WireEnd inside active) (t : List (WireEnd inside active))
      (ht : ((p :: t) ++ [q]).IsChain
        (fun p q => successor η (p.lastDart ω) = q.dart)) :
      ∃ n : ℕ, 0 < n ∧ (successor η)^[n] p.dart = q.dart := by
    induction t generalizing p with
    | nil =>
      exact positive_iterate_of_wire_pair hagree (List.isChain_cons_cons.mp ht).1
    | cons r t ih =>
      have hs := List.isChain_cons_cons.mp ht
      obtain ⟨i, hi₀, hi⟩ := positive_iterate_of_wire_pair hagree hs.1
      obtain ⟨j, hj₀, hj⟩ := ih r hs.2
      refine ⟨j + i, by omega, ?_⟩
      rw [iterate_add_apply, hi, hj]
  exact hrun a a tail h

/-- Explicit cyclic indexing, including the wrap at the last index. -/
def cycleNext (i : Fin k) : Fin k :=
  ⟨(i.val + 1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

theorem cycleNext_val (i : Fin k) :
    (cycleNext i).val = if i.val + 1 < k then i.val + 1 else 0 := by
  change (i.val + 1) % k = _
  have hi := i.isLt
  split
  · exact Nat.mod_eq_of_lt ‹_›
  · rw [show i.val + 1 = k by omega, Nat.mod_self]

theorem cycleNext_twice_ne {k : ℕ} (hk : 3 ≤ k) (i : Fin k) :
    cycleNext (cycleNext i) ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  have hi := i.isLt
  simp only [cycleNext_val] at hv
  split at hv <;> split at hv <;> omega

theorem cycleNext_at_mod {k j : ℕ} (hk : 0 < k) :
    cycleNext (⟨j % k, Nat.mod_lt _ hk⟩ : Fin k) =
      ⟨(j + 1) % k, Nat.mod_lt _ hk⟩ := by
  apply Fin.ext
  change (j % k + 1) % k = (j + 1) % k
  by_cases h : k = 1
  · subst k
    simp
  · have he := Nat.add_mod j 1 k
    rw [Nat.mod_eq_of_lt (show 1 < k by omega)] at he
    exact he.symm

theorem cycleNext_surjective {k : ℕ} (hk : 3 ≤ k) : Function.Surjective (@cycleNext k) := by
  intro j
  by_cases hj : j.val = 0
  · refine ⟨⟨k - 1, by omega⟩, ?_⟩
    apply Fin.ext
    rw [cycleNext_val]
    change (if k - 1 + 1 < k then k - 1 + 1 else 0) = j.val
    split <;> omega
  · refine ⟨⟨j.val - 1, by have := j.isLt; omega⟩, ?_⟩
    apply Fin.ext
    rw [cycleNext_val]
    change (if j.val - 1 + 1 < k then j.val - 1 + 1 else 0) = j.val
    have := j.isLt
    split <;> omega

/-- Fill exactly the active sites from the finite uniform color
space. Extra entries at boundary leaves are unused. -/
def fillActive (inside active : Finset Vertex) (ω : Config)
    (colors : ExposedVertex inside active → Fin 3) : Config :=
  fun x => if h : x ∈ inside ∩ active then pairingColor (colors (.inl ⟨x, h⟩)) else ω x

theorem fillActive_agree_inactive (ω : Config) (colors : ExposedVertex inside active → Fin 3) :
    ∀ x ∈ spliceInterior inside active, ω x = fillActive inside active ω colors x := by
  intro x hx
  unfold fillActive
  have hn : x ∉ inside ∩ active := fun h => (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mp h).2
  rw [dite_eq_right hn]

/-- The data of an actual cyclic named walk, before selecting the
matched pairing at each arrival. Its vertex sequence is simple. -/
structure SimpleWireCycle (ω : Config) (k : ℕ) where
  dart : Fin k → Incidence (ExposedWire.Wires inside active ω)
  head_injective : Function.Injective (fun i => (ExposedWire.exterior ω).arrive (dart i))
  closes : ∀ i, (ExposedWire.exterior ω).arrive (dart i) =
    (ExposedWire.exterior ω).depart (dart (cycleNext i))

namespace SimpleWireCycle

variable {k : ℕ} (C : SimpleWireCycle (inside := inside) (active := active) ω k)

theorem no_reverse (hk : 3 ≤ k) (i : Fin k) :
    C.dart (cycleNext i) ≠ Exterior.reverseDart (C.dart i) := by
  intro h
  have he : (ExposedWire.exterior ω).depart (C.dart (cycleNext (cycleNext i))) =
      (ExposedWire.exterior ω).depart (C.dart i) := by
    rw [← C.closes, h, Exterior.arrive_reverse]
  have hs : Function.Injective (fun i => (ExposedWire.exterior ω).depart (C.dart (cycleNext i))) := by
    intro a b hab
    exact C.head_injective ((C.closes a).trans (hab.trans (C.closes b).symm))
  obtain ⟨j, hj⟩ := cycleNext_surjective hk i
  have heq := hs (show (ExposedWire.exterior ω).depart (C.dart (cycleNext (cycleNext i))) =
        (ExposedWire.exterior ω).depart (C.dart (cycleNext j)) by rwa [hj])
  have hi : cycleNext (cycleNext i) = i := by rw [heq, hj]
  exact cycleNext_twice_ne hk i hi

theorem depart_injective (hk : 3 ≤ k) :
    Function.Injective (fun i => (ExposedWire.exterior ω).depart (C.dart i)) := by
  intro i j h
  obtain ⟨a, ha⟩ := cycleNext_surjective hk i
  obtain ⟨b, hb⟩ := cycleNext_surjective hk j
  have he := C.head_injective (show (ExposedWire.exterior ω).arrive (C.dart a) =
    (ExposedWire.exterior ω).arrive (C.dart b) by rwa [C.closes, C.closes, ha, hb])
  exact ha.symm.trans (he ▸ hb)

theorem wireId_injective (hk : 3 ≤ k) :
    Function.Injective (fun i => (endEquiv ω (C.dart i)).wireId ω) := by
  intro i j h
  have he : C.dart i = C.dart j ∨ C.dart i = Exterior.reverseDart (C.dart j) := by
    -- Retain the typed equality of names while distinguishing the Boolean directions.
    rw [WireEnd.wireId_eq_iff, ← endEquiv_reverse, (endEquiv ω).injective.eq_iff,
      (endEquiv ω).injective.eq_iff] at h
    exact h
  rcases he with he | he
  · exact C.head_injective (congrArg ((exterior ω).arrive) he)
  · have hd := congrArg ((exterior ω).depart) he
    change (exterior ω).depart (C.dart i) = (exterior ω).arrive (C.dart j) at hd
    rw [C.closes j] at hd
    have hij := C.depart_injective hk hd
    exact (C.no_reverse hk j (hij ▸ he)).elim

noncomputable def incoming (i : Fin k) : WireEnd inside active :=
  (endEquiv ω (C.dart i)).other ω

noncomputable def outgoing (i : Fin k) : WireEnd inside active :=
  endEquiv ω (C.dart (cycleNext i))

theorem endVertex_eq (i : Fin k) : endVertex (C.incoming i) = endVertex (C.outgoing i) := by
  rw [incoming, outgoing, ← arrive_exterior, ← depart_exterior]
  exact C.closes i

theorem incoming_ne_outgoing (hrev : ∀ i, C.dart (cycleNext i) ≠ Exterior.reverseDart (C.dart i)) (i : Fin k) : C.incoming i ≠ C.outgoing i := by
  intro h
  apply hrev i
  apply (endEquiv ω).injective
  rw [endEquiv_reverse]
  exact h.symm

theorem incoming_inside (hrev : ∀ i, C.dart (cycleNext i) ≠ Exterior.reverseDart (C.dart i)) (i : Fin k) : (C.incoming i).dart.tail ∈ inside := by
  by_contra h
  have he := (C.endVertex_eq i).symm
  have hb : endVertex (C.incoming i) = .inr ⟨C.incoming i, h⟩ := by
    unfold endVertex
    rw [dite_eq_right h]
  rw [hb] at he
  exact C.incoming_ne_outgoing hrev i ((endVertex_eq_inr_iff _ _).mp he).symm

theorem same_tail (hrev : ∀ i, C.dart (cycleNext i) ≠ Exterior.reverseDart (C.dart i)) (i : Fin k) :
    (C.incoming i).dart.tail = (C.outgoing i).dart.tail := by
  have h := C.endVertex_eq i
  rw [endVertex, dite_eq_left (C.incoming_inside hrev i)] at h
  exact ((endVertex_eq_inl_iff _ _).mp h.symm).symm

theorem incoming_tail_injective (hrev : ∀ i, C.dart (cycleNext i) ≠ Exterior.reverseDart (C.dart i)) :
    Function.Injective (fun i => (C.incoming i).dart.tail) := by
  intro i j h
  apply C.head_injective
  change (exterior ω).arrive (C.dart i) = (exterior ω).arrive (C.dart j)
  rw [arrive_exterior, arrive_exterior]
  change endVertex (C.incoming i) = endVertex (C.incoming j)
  have hj : endVertex (C.incoming j) = .inl (activeLocation (C.incoming j) (C.incoming_inside hrev j)) := by
    unfold endVertex
    rw [dite_eq_left (C.incoming_inside hrev j)]
  rw [hj]
  exact (endVertex_eq_inl_iff _ _).mpr h

/-- At every visit the circuit prescribes the unique pairing which
connects the incoming incidence to the chosen outgoing incidence. -/
theorem exists_pairing (hrev : ∀ i, C.dart (cycleNext i) ≠ Exterior.reverseDart (C.dart i)) (i : Fin k) :
    ∃ p : Pairing, p.mate (C.incoming i).dart.direction = (C.outgoing i).dart.direction := by
  have hn : (C.outgoing i).dart.direction ≠ (C.incoming i).dart.direction := by
    intro h
    apply C.incoming_ne_outgoing hrev i
    exact WireEnd.dart_injective (Dart.ext (C.same_tail hrev i) h.symm)
  obtain ⟨c, hc⟩ := (pairingColor_mate_range _ _).mpr hn
  exact ⟨pairingColor c, hc⟩

/-- Changing just the distinct active arrivals realizes this cycle in
the physical completion. No inactive pairing changes. -/
theorem exists_realizing_completion (hrev : ∀ i, C.dart (cycleNext i) ≠ Exterior.reverseDart (C.dart i)) :
    ∃ η : Config, (∀ x ∈ spliceInterior inside active, ω x = η x) ∧
      ∀ i, successor η ((endEquiv ω (C.dart i)).lastDart ω) =
        (endEquiv ω (C.dart (cycleNext i))).dart := by
  classical
  choose p hp using C.exists_pairing hrev
  let site := fun i => (C.incoming i).dart.tail
  let η : Config := fun x => if h : ∃ i, site i = x then p h.choose else ω x
  have hinj := C.incoming_tail_injective hrev
  have hη (i : Fin k) : η (site i) = p i := by
    have hex : ∃ j, site j = site i := ⟨i, rfl⟩
    unfold η
    rw [dite_eq_left hex, hinj hex.choose_spec]
  refine ⟨η, ?_, ?_⟩
  · intro x hx
    have hn : ¬∃ i, site i = x := by
      rintro ⟨i, rfl⟩
      exact (C.incoming i).atStop hx
    rw [show η x = ω x by simp [η, hn]]
  · intro i
    apply Dart.ext
    · exact C.same_tail hrev i
    · change (η (site i)).mate (C.incoming i).dart.direction = (C.outgoing i).dart.direction
      rw [hη, hp]

/-- Unrolling the named walk through its inactive wire segments gives
a periodic physical dart at every marked departure. -/
theorem periodic_of_realization {η : Config} (hk₀ : 0 < k)
    (ha : ∀ x ∈ spliceInterior inside active, ω x = η x)
    (hp : ∀ i, successor η ((endEquiv ω (C.dart i)).lastDart ω) =
        (endEquiv ω (C.dart (cycleNext i))).dart) :
    Periodic η (endEquiv ω (C.dart (⟨0, by omega⟩ : Fin k))).dart := by
  let d := fun i => (endEquiv ω (C.dart (⟨i % k, Nat.mod_lt _ hk₀⟩ : Fin k))).dart
  have hstep (j : ℕ) : ∃ n, 0 < n ∧ (successor η)^[n] (d j) = d (j + 1) := by
    apply positive_iterate_of_wire_pair ha
    rw [← cycleNext_at_mod hk₀]
    exact hp _
  have hrun (j : ℕ) : ∃ n, (j > 0 → n > 0) ∧ (successor η)^[n] (d 0) = d j := by
    induction j with
    | zero => exact ⟨0, fun h => (Nat.lt_irrefl _ h).elim, rfl⟩
    | succ j ih =>
      obtain ⟨n, _, hn⟩ := ih
      obtain ⟨m, hm, he⟩ := hstep j
      exact ⟨m + n, fun _ => by omega, by rw [iterate_add_apply, hn, he]⟩
  obtain ⟨n, hn, h⟩ := hrun k
  refine ⟨n, hn hk₀, ?_⟩
  simpa [d, Nat.zero_mod, Nat.mod_self] using h

/-- The actual paired traversal of the prescribed oriented circuit. -/
def Realizes (η : Config) : Prop :=
  ∀ i, successor η ((endEquiv ω (C.dart i)).lastDart ω) =
    (endEquiv ω (C.dart (cycleNext i))).dart

/-- For a frozen exposed graph with uniformly filled active sites, the
probability of following the chosen circuit is exactly 3 to the minus
number of its active visits. -/
theorem uniform_realization_probability_of_nonbacktracking (hrev : ∀ i, C.dart (cycleNext i) ≠ Exterior.reverseDart (C.dart i)) :
    (∑ colors : ExposedVertex inside active → Fin 3,
      eventWeight (C.Realizes (fillActive inside active ω colors)) 1) /
        (Fintype.card (ExposedVertex inside active → Fin 3) : ℝ) = (1 / 3 : ℝ) ^ k := by
  classical
  obtain ⟨η, _, hη⟩ := C.exists_realizing_completion hrev
  let site := fun i => (C.incoming i).dart.tail
  let activeSite (i) := activeLocation (C.incoming i) (C.incoming_inside hrev i)
  let vertex (i) : ExposedVertex inside active := .inl (activeSite i)
  let sites : Finset (ExposedVertex inside active) := Finset.univ.image vertex
  let ref : ExposedVertex inside active → Fin 3 := completionColors η
  have hinj : Function.Injective vertex := by
    intro a b h
    exact C.incoming_tail_injective hrev (congrArg Subtype.val (Sum.inl.inj h))
  have hcard : sites.card = k := by
    unfold sites
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hfill (colors : ExposedVertex inside active → Fin 3) (i : Fin k) :
      fillActive inside active ω colors (site i) = pairingColor (colors (vertex i)) := by
    unfold fillActive
    exact dite_eq_left (activeSite i).property
  have href (i : Fin k) : pairingColor (ref (vertex i)) = η (site i) :=
    pairingColorEquiv.apply_symm_apply _
  have hequiv (colors : ExposedVertex inside active → Fin 3) :
      C.Realizes (fillActive inside active ω colors) ↔ Lorentz.Adaptive.AgreeOn sites ref colors := by
    constructor
    · intro h v hv
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
      have hd := congrArg Dart.direction ((hη i).trans (h i).symm)
      change (η (site i)).mate (C.incoming i).dart.direction =
        (fillActive inside active ω colors (site i)).mate (C.incoming i).dart.direction at hd
      rw [← href i, hfill] at hd
      exact pairingColor_mate_injective _ hd
    · intro h i
      have hv := h (vertex i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      have hc : fillActive inside active ω colors (site i) = η (site i) := by
        rw [hfill, ← hv, href]
      have hsame : successor (fillActive inside active ω colors) ((endEquiv ω (C.dart i)).lastDart ω) =
          successor η ((endEquiv ω (C.dart i)).lastDart ω) := by
        apply Dart.ext
        · rfl
        · change (fillActive inside active ω colors (site i)).mate (C.incoming i).dart.direction =
            (η (site i)).mate (C.incoming i).dart.direction
          rw [hc]
      exact hsame.trans (hη i)
  simp_rw [hequiv]
  rw [uniform_fixed_colors_probability, hcard]


theorem uniform_realization_probability (hk : 3 ≤ k) :
    (∑ colors : ExposedVertex inside active → Fin 3,
      eventWeight (C.Realizes (fillActive inside active ω colors)) 1) /
        (Fintype.card (ExposedVertex inside active → Fin 3) : ℝ) = (1 / 3 : ℝ) ^ k :=
  C.uniform_realization_probability_of_nonbacktracking (C.no_reverse hk)

end SimpleWireCycle

/-- A loop already closes at its sole active visit. -/
def loopCycle (d : Incidence (Wires inside active ω))
    (h : (exterior ω).arrive d = (exterior ω).depart d) :
    SimpleWireCycle (inside := inside) (active := active) ω 1 where
  dart _ := d
  head_injective := fun _ _ _ => Subsingleton.elim _ _
  closes _ := h

theorem loop_probability (d : Incidence (Wires inside active ω))
    (h : (exterior ω).arrive d = (exterior ω).depart d) :
    (∑ colors : ExposedVertex inside active → Fin 3,
      eventWeight ((loopCycle d h).Realizes (fillActive inside active ω colors)) 1) /
        (Fintype.card (ExposedVertex inside active → Fin 3) : ℝ) = 1 / 3 := by
  rw [← pow_one (1 / 3 : ℝ)]
  apply (loopCycle d h).uniform_realization_probability_of_nonbacktracking
  intro _ hd
  have he := congrArg Prod.snd hd
  rcases d with ⟨e, b⟩
  cases b <;> contradiction

/-- Use two physically different wires with the same two distinct
endpoints, crossing the second in reverse. -/
def parallelCycle (d e : Incidence (Wires inside active ω))
    (ht : (exterior ω).depart d = (exterior ω).depart e)
    (hh : (exterior ω).arrive d = (exterior ω).arrive e)
    (hne : (exterior ω).arrive d ≠ (exterior ω).depart d) :
    SimpleWireCycle (inside := inside) (active := active) ω 2 where
  dart := ![d, Exterior.reverseDart e]
  head_injective := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      simp [Exterior.arrive_reverse, ← ht, hne, Ne.symm hne] at h ⊢
  closes := by
    intro i
    fin_cases i
    · exact hh
    · change (exterior ω).arrive (Exterior.reverseDart e) = (exterior ω).depart d
      rw [Exterior.arrive_reverse, ht]

theorem parallel_probability (d e : Incidence (Wires inside active ω))
    (ht : (exterior ω).depart d = (exterior ω).depart e)
    (hh : (exterior ω).arrive d = (exterior ω).arrive e)
    (hne : (exterior ω).arrive d ≠ (exterior ω).depart d) (hw : d.1 ≠ e.1) :
    (∑ colors : ExposedVertex inside active → Fin 3,
      eventWeight ((parallelCycle d e ht hh hne).Realizes (fillActive inside active ω colors)) 1) /
        (Fintype.card (ExposedVertex inside active → Fin 3) : ℝ) = 1 / 9 := by
  rw [show (1 / 9 : ℝ) = (1 / 3) ^ 2 by norm_num]
  apply (parallelCycle d e ht hh hne).uniform_realization_probability_of_nonbacktracking
  intro i hi
  have he := congrArg Prod.fst hi
  fin_cases i
  · exact hw he.symm
  · exact hw he

theorem loop_periodic (d : Incidence (Wires inside active ω))
    (h : (exterior ω).arrive d = (exterior ω).depart d)
    (colors : ExposedVertex inside active → Fin 3)
    (hreal : (loopCycle d h).Realizes (fillActive inside active ω colors)) :
    Periodic (fillActive inside active ω colors) (endEquiv ω d).dart :=
  (loopCycle d h).periodic_of_realization (by decide) (fillActive_agree_inactive ω colors) hreal

theorem parallel_periodic (d e : Incidence (Wires inside active ω))
    (ht : (exterior ω).depart d = (exterior ω).depart e)
    (hh : (exterior ω).arrive d = (exterior ω).arrive e)
    (hne : (exterior ω).arrive d ≠ (exterior ω).depart d)
    (colors : ExposedVertex inside active → Fin 3)
    (hreal : (parallelCycle d e ht hh hne).Realizes (fillActive inside active ω colors)) :
    Periodic (fillActive inside active ω colors) (endEquiv ω d).dart := by
  have hp := (parallelCycle d e ht hh hne).periodic_of_realization (by decide)
    (fillActive_agree_inactive ω colors) hreal
  simpa [parallelCycle] using hp

end Lorentz.Network.ExposedWire

namespace Lorentz.Network.Exterior.RootForest.PhysicalNames

open Lorentz.Exposure Lorentz.Network.ExposedWire

variable [Fintype E] [DecidableEq E] [DecidableEq V] {G : Exterior V E}
    {F : RootForest G} {inside active : Finset Vertex} {ω : Config}
    (P : PhysicalNames (inside := inside) (active := active) F ω)

omit [DecidableEq E] in
private theorem ParentPath.vertex_length {a b : V} {es : List E} {vs : List V}
    (p : ParentPath F a b es vs) : vs.length = es.length + 1 := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [List.length_cons, ih]

theorem vertex_count_eq_support_card {r : ℕ} (e : F.cross r) :
    ((F.crossCircuitVertices e).map P.vertex).length = (P.support e).card := by
  rw [P.support_card]
  simp only [List.length_map, crossCircuitVertices, List.length_cons, List.length_append,
    List.length_reverse, ParentPath.vertex_length ((F.crossTail e).path),
    ParentPath.vertex_length ((F.crossHead e).path), (F.crossTail e).length_edges,
    (F.crossHead e).length_edges]
  omega

private theorem cyclic_step_of_closed_list {A : Type*} {R : A → A → Prop}
    (l : List A) (first : A) (hfirst : l.head? = some first)
    (h : (l ++ [first]).IsChain R) (i : Fin l.length) :
    R (l.get i) (l.get (cycleNext i)) := by
  have hi := i.isLt
  have hi' : i.val + 1 < (l ++ [first]).length := by simp [hi]
  have hstep := (List.isChain_iff_getElem.mp h) i.val hi'
  rw [List.getElem_append_left hi] at hstep
  by_cases hnext : i.val + 1 < l.length
  · rw [List.getElem_append_left hnext] at hstep
    have he : (cycleNext i).val = i.val + 1 := by simp [cycleNext_val, hnext]
    simpa only [List.get_eq_getElem, he] using hstep
  · have hwrap : i.val + 1 = l.length := by omega
    have hlast : (l ++ [first])[i.val + 1] = first := by
      rw [List.getElem_append_right (by omega)]
      simp only [hwrap, Nat.sub_self, List.getElem_cons_zero]
    rw [hlast] at hstep
    have he : (cycleNext i).val = 0 := by simp [cycleNext_val, hnext]
    have hf : l[0] = first := by
      cases l with
      | nil => simp at hi
      | cons a as => exact Option.some.inj hfirst
    simpa only [List.get_eq_getElem, he, hf] using hstep

/-- Pick orientations along the actual closed chain of named physical
wires. Every chosen edge is in the charged physical support. -/
theorem exists_simple_wire_cycle {r : ℕ} (e : F.cross r) :
    ∃ C : SimpleWireCycle (inside := inside) (active := active) ω
        ((F.crossCircuitVertices e).map P.vertex).length,
      (ExposedWire.exterior ω).depart (C.dart ⟨0, by simp [crossCircuitVertices]⟩) = P.vertex none ∧
      ∀ i, (endEquiv ω (C.dart i)).wireId ω ∈ P.support e := by
  classical
  let L := (F.crossCircuitVertices e).map P.vertex
  obtain ⟨hc, hn⟩ := P.physical_closed_chain e
  have hf : L.head? = some (P.vertex none) := rfl
  have hs (i : Fin L.length) : Linked (ω := ω) (P.support e) (L.get i) (L.get (cycleNext i)) :=
    cyclic_step_of_closed_list L (P.vertex none) hf hc i
  choose d hd hstart hend using hs
  have hinj : Function.Injective (@cycleNext L.length) := by
    intro a b h
    have hv := congrArg Fin.val h
    have ha := a.isLt
    have hb := b.isLt
    apply Fin.ext
    simp only [cycleNext_val] at hv
    split at hv <;> split at hv <;> omega
  refine ⟨⟨d, ?_, ?_⟩, hstart _, hd⟩
  · intro i j he
    apply hinj
    apply hn.injective_get
    exact (hend i).symm.trans (he.trans (hend j))
  · intro i
    exact (hend i).trans (hstart (cycleNext i)).symm

/-- The directed realization uses exactly the wire identifiers charged
by the forest comparison, with neither multiplicity nor omission. -/
theorem exists_simple_wire_cycle_exact {r : ℕ} (e : F.cross r) :
    ∃ C : SimpleWireCycle (inside := inside) (active := active) ω
        ((F.crossCircuitVertices e).map P.vertex).length,
      (ExposedWire.exterior ω).depart (C.dart ⟨0, by simp [crossCircuitVertices]⟩) = P.vertex none ∧
      (Finset.univ.image (fun i => (endEquiv ω (C.dart i)).wireId ω)) = P.support e := by
  obtain ⟨C, hd, hm⟩ := P.exists_simple_wire_cycle e
  have hk : 3 ≤ ((F.crossCircuitVertices e).map P.vertex).length := by
    rw [P.vertex_count_eq_support_card, P.support_card]
    omega
  refine ⟨C, hd, Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro w hw
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
    exact hm i
  · rw [Finset.card_image_of_injective _ (C.wireId_injective hk),
      Finset.card_univ, Fintype.card_fin, P.vertex_count_eq_support_card]

/-- Each charged forest support is realized by some physical completion
that leaves every inactive pairing fixed. The periodic dart starts at
the switched vertex. The random exposure law is a separate input. -/
theorem exists_periodic_at_switch {r : ℕ} (e : F.cross r) :
    ∃ η : Config, (∀ x ∈ spliceInterior inside active, ω x = η x) ∧
      ∃ d : Incidence (ExposedWire.Wires inside active ω),
        (ExposedWire.exterior ω).depart d = P.vertex none ∧
        (endEquiv ω d).wireId ω ∈ P.support e ∧ Periodic η (endEquiv ω d).dart := by
  obtain ⟨C, hd, hs⟩ := P.exists_simple_wire_cycle e
  have hk : 3 ≤ ((F.crossCircuitVertices e).map P.vertex).length := by
    rw [P.vertex_count_eq_support_card, P.support_card]
    omega
  obtain ⟨η, hη, hclosed⟩ := C.exists_realizing_completion (C.no_reverse hk)
  exact ⟨η, hη, C.dart ⟨0, by omega⟩, hd, hs _, C.periodic_of_realization (by omega) hη hclosed⟩

/-- The directed representative of a charged physical circuit. -/
noncomputable def crossCycle {r : ℕ} (e : F.cross r) :
    SimpleWireCycle (inside := inside) (active := active) ω
      ((F.crossCircuitVertices e).map P.vertex).length :=
  (P.exists_simple_wire_cycle_exact e).choose

theorem crossCycle_wireIds {r : ℕ} (e : F.cross r) :
    (Finset.univ.image (fun i => (endEquiv ω ((P.crossCycle e).dart i)).wireId ω)) =
      P.support e := (P.exists_simple_wire_cycle_exact e).choose_spec.2

theorem crossCycle_periodic {r : ℕ} (e : F.cross r)
    (colors : ExposedVertex inside active → Fin 3)
    (h : (P.crossCycle e).Realizes (fillActive inside active ω colors)) :
    ∃ d : Incidence (Wires inside active ω),
      (exterior ω).depart d = P.vertex none ∧
      (endEquiv ω d).wireId ω ∈ P.support e ∧
      Periodic (fillActive inside active ω colors) (endEquiv ω d).dart := by
  have hk : 3 ≤ ((F.crossCircuitVertices e).map P.vertex).length := by
    rw [P.vertex_count_eq_support_card, P.support_card]
    omega
  let i : Fin ((F.crossCircuitVertices e).map P.vertex).length := ⟨0, by omega⟩
  refine ⟨(P.crossCycle e).dart i, (P.exists_simple_wire_cycle_exact e).choose_spec.1, ?_, ?_⟩
  · rw [← P.crossCycle_wireIds e]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  · exact (P.crossCycle e).periodic_of_realization (by omega) (fillActive_agree_inactive ω colors) h

/-- The finite circuit charge from the exterior drift is exactly the
expected number of its named physical circuits realized by uniformly
completing the frozen exposed graph. -/
theorem circuit_charge_expectation (r : ℕ) :
    (∑ s ∈ F.crossCircuitFamily r, (1 / 3 : ℝ) ^ s.card) =
      (∑ colors : ExposedVertex inside active → Fin 3,
        ∑ e : F.cross r, eventWeight ((P.crossCycle e).Realizes (fillActive inside active ω colors)) 1) /
      (Fintype.card (ExposedVertex inside active → Fin 3) : ℝ) := by
  classical
  rw [Finset.sum_comm, Finset.sum_div, P.circuit_charge_eq_physical_sum]
  unfold family
  rw [Finset.sum_image (P.support_injective r).injOn]
  apply Finset.sum_congr rfl
  intro e _
  have hk : 3 ≤ ((F.crossCircuitVertices e).map P.vertex).length := by
    rw [P.vertex_count_eq_support_card, P.support_card]
    omega
  rw [(P.crossCycle e).uniform_realization_probability hk, P.vertex_count_eq_support_card]

end Lorentz.Network.Exterior.RootForest.PhysicalNames

namespace Lorentz.Network.ExposedWire

open Lorentz.Exposure

variable {inside active : Finset Vertex} (ω : Config)
    (x : {v : Vertex // v ∈ inside ∩ active})

abbrev RemainingVertex :=
  {v : ExposedVertex inside active // v ≠ Sum.inl x}

abbrev RemainingWire :=
  {e : Wires inside active ω //
    (exterior ω).tail e ≠ Sum.inl x ∧ (exterior ω).head e ≠ Sum.inl x}

/-- Delete the actual four physical spokes and retain every remaining
named wire, preserving loops and parallel edges elsewhere. -/
noncomputable def removedExterior :
    Exterior (RemainingVertex x) (RemainingWire ω x) :=
  { tail := fun e => ⟨(exterior ω).tail e.val, e.property.1⟩
    head := fun e => ⟨(exterior ω).head e.val, e.property.2⟩ }

def directionOfPort : Fin 4 → Direction := ![.east, .west, .north, .south]

theorem directionOfPort_bijective : Function.Bijective directionOfPort := by decide

noncomputable def directionIndex : Fin 4 ≃ Direction :=
  Equiv.ofBijective directionOfPort directionOfPort_bijective

theorem direction_partner (p : Fin 3) (i : Fin 4) :
    directionIndex (partner p i) = (pairingColor p).mate (directionIndex i) := by
  change directionOfPort (partner p i) = (pairingColor p).mate (directionOfPort i)
  revert p i
  decide

noncomputable def spoke (i : Fin 4) : Incidence (Wires inside active ω) :=
  (endEquiv ω).symm (activeEnd x (directionIndex i))

theorem depart_spoke (i : Fin 4) : (exterior ω).depart (spoke ω x i) = .inl x := by
  rw [spoke, depart_exterior, Equiv.apply_symm_apply, endVertex_eq_inl_iff]
  rfl

theorem spoke_injective : Function.Injective (spoke ω x) := by
  intro i j he
  apply directionIndex.injective
  exact congrArg (fun a : WireEnd inside active => a.dart.direction)
    ((endEquiv ω).symm.injective he)

theorem spoke_wire_injective
    (hloop : ∀ i, (exterior ω).arrive (spoke ω x i) ≠ .inl x) :
    Function.Injective (fun i => (spoke ω x i).1) := by
  intro a b h
  have he := ((same_wireId_iff ω (spoke ω x a) (spoke ω x b)).mp h)
  rw [WireEnd.wireId_eq_iff, ← endEquiv_reverse, (endEquiv ω).injective.eq_iff,
    (endEquiv ω).injective.eq_iff] at he
  rcases he with he | he
  · exact spoke_injective ω x he
  · have ha := congrArg ((exterior ω).depart) he
    change (exterior ω).depart (spoke ω x a) = (exterior ω).arrive (spoke ω x b) at ha
    rw [depart_spoke] at ha
    exact (hloop b ha.symm).elim

/-- Four distinct neighbors, the case which uses the nearest-root
forest. Loop and parallel-neighbor cases use their short circuits. -/
noncomputable def switchRoots
    (hloop : ∀ i, (exterior ω).arrive (spoke ω x i) ≠ .inl x)
    (hroot : Function.Injective (fun i => (exterior ω).arrive (spoke ω x i))) :
    Fin 4 ↪ RemainingVertex x where
  toFun i := ⟨(exterior ω).arrive (spoke ω x i), hloop i⟩
  inj' := fun _ _ h => hroot (congrArg Subtype.val h)

/-- Translate the exterior forest's orientations and the four deleted
spokes back to their actual physical wire ends. -/
noncomputable def physicalNamesOfOrientedRemoval
    (depth : RemainingVertex x → ℕ)
    (F : ((removedExterior ω x).orientAway depth).RootForest)
    (hloop : ∀ i, (exterior ω).arrive (spoke ω x i) ≠ .inl x)
    (hroot : Function.Injective (fun i => (exterior ω).arrive (spoke ω x i)))
    (hF : F.root = switchRoots ω x hloop hroot) :
    F.PhysicalNames (inside := inside) (active := active) ω := by
  let v : Option (RemainingVertex x) → ExposedVertex inside active :=
    fun t => t.elim (.inl x) Subtype.val
  let d : RemainingWire ω x ⊕ Fin 4 → Incidence (Wires inside active ω) :=
    fun j => match j with
    | .inl e => (e.val, decide
        (depth ((removedExterior ω x).head e) < depth ((removedExterior ω x).tail e)))
    | .inr i => spoke ω x i
  have hv : Function.Injective v := by
    intro a b h
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some b => exact (b.property h.symm).elim
    | some a =>
      cases b with
      | none => exact (a.property h).elim
      | some b => exact congrArg some (Subtype.ext h)
  have hspoke (i : Fin 4) : (spoke ω x i).1 ∉
      Set.range (fun e : RemainingWire ω x => e.val) := by
    rintro ⟨e, he⟩
    have hd := depart_spoke ω x i
    cases hb : (spoke ω x i).2
    · exact e.property.1 (by simpa only [Exterior.depart, hb, Bool.false_eq_true, ite_false, he] using hd)
    · exact e.property.2 (by simpa only [Exterior.depart, hb, ite_true, he] using hd)
  refine ⟨⟨v, hv⟩, d, ?_, ?_, ?_⟩
  · rintro (e | i) (f | j) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact (hspoke j ⟨e, h⟩).elim
    · exact (hspoke i ⟨f, h.symm⟩).elim
    · exact congrArg Sum.inr (spoke_wire_injective ω x hloop h)
  · rintro (e | i)
    · dsimp only [d, v, Function.Embedding.coeFn_mk, Exterior.RootForest.circuitWireEnds,
        Option.elim_some]
      by_cases h : depth ((removedExterior ω x).tail e) ≤ depth ((removedExterior ω x).head e)
      · simp [Exterior.orientAway, h, not_lt_of_ge h, Exterior.depart]
        rfl
      · simp [Exterior.orientAway, h, lt_of_not_ge h, Exterior.depart]
        rfl
    · exact depart_spoke ω x i
  · rintro (e | i)
    · dsimp only [d, v, Function.Embedding.coeFn_mk, Exterior.RootForest.circuitWireEnds,
        Option.elim_some]
      by_cases h : depth ((removedExterior ω x).tail e) ≤ depth ((removedExterior ω x).head e)
      · simp [Exterior.orientAway, h, not_lt_of_ge h, Exterior.depart, Exterior.arrive,
          Exterior.reverseDart]
        rfl
      · simp [Exterior.orientAway, h, lt_of_not_ge h, Exterior.depart, Exterior.arrive,
          Exterior.reverseDart]
        rfl
    · change (exterior ω).arrive (spoke ω x i) = (F.root i).val
      rw [hF]
      rfl

/-- Identify the surviving boundary leaves, each carrying its terminal
penalty even when its spoke was just removed. -/
noncomputable def survivingTerminals : Finset (RemainingVertex x) :=
  Finset.univ.filter (fun v => v.val.isRight)

private theorem degreeAt_card [Fintype E] [DecidableEq V] (G : Exterior V E) (v : V) :
    G.degree v = Fintype.card {d : Incidence E // G.depart d = v} := by
  let equivalence : {d : Incidence E // G.depart d = v} ≃
      {e : E // G.tail e = v} ⊕ {e : E // G.head e = v} :=
    { toFun := fun d => if h : d.val.2 then
        .inr ⟨d.val.1, by simpa [Exterior.depart, h] using d.property⟩
      else .inl ⟨d.val.1, by simpa [Exterior.depart, h] using d.property⟩
      invFun := fun e => match e with
        | .inl e => ⟨(e.val, false), e.property⟩
        | .inr e => ⟨(e.val, true), e.property⟩
      left_inv := by
        rintro ⟨⟨e, b⟩, h⟩
        cases b <;> rfl
      right_inv := by intro e; cases e <;> rfl }
  rw [Fintype.card_congr equivalence, Fintype.card_sum, Fintype.card_subtype, Fintype.card_subtype]
  rfl

noncomputable def survivingEnd (v : RemainingVertex x) :
    {d : Incidence (RemainingWire ω x) // (removedExterior ω x).depart d = v} ↪
      {d : Incidence (Wires inside active ω) // (exterior ω).depart d = v.val} where
  toFun d := ⟨(d.val.1.val, d.val.2), by
    have he := congrArg Subtype.val d.property
    rcases d with ⟨⟨e, b⟩, h⟩
    cases b <;> exact he⟩
  inj' := by
    intro a b h
    have he := congrArg Subtype.val h
    have hfst : a.val.1.val = b.val.1.val := congrArg Prod.fst he
    have hsnd : a.val.2 = b.val.2 := congrArg (fun d : Incidence (Wires inside active ω) => d.2) he
    exact Subtype.ext (Prod.ext (Subtype.ext hfst) hsnd)

theorem remaining_degree_le (v : RemainingVertex x) :
    (removedExterior ω x).degree v ≤ (exterior ω).degree v.val := by
  rw [degreeAt_card, degreeAt_card]
  exact Fintype.card_le_of_injective _ (survivingEnd ω x v).injective

theorem root_degree_lt
    (hloop : ∀ i, (exterior ω).arrive (spoke ω x i) ≠ .inl x)
    (hroot : Function.Injective (fun i => (exterior ω).arrive (spoke ω x i))) (i : Fin 4) :
    (removedExterior ω x).degree (switchRoots ω x hloop hroot i) <
      (exterior ω).degree (switchRoots ω x hloop hroot i).val := by
  let v := switchRoots ω x hloop hroot i
  rw [degreeAt_card, degreeAt_card]
  let d : {d : Incidence (Wires inside active ω) // (exterior ω).depart d = v.val} :=
    ⟨Exterior.reverseDart (spoke ω x i), rfl⟩
  apply Fintype.card_lt_of_injective_of_notMem (survivingEnd ω x v) (survivingEnd ω x v).injective (b := d)
  rintro ⟨j, h⟩
  have he : j.val.1.val = (spoke ω x i).1 := congrArg (fun a => a.val.1) h
  have hdepart := depart_spoke ω x i
  cases hb : (spoke ω x i).2
  · exact j.val.1.property.1 (by
      simpa only [Exterior.depart, hb, Bool.false_eq_true, ite_false, he] using hdepart)
  · exact j.val.1.property.2 (by simpa only [Exterior.depart, hb, ite_true, he] using hdepart)

theorem physical_exterior_slot_capacity
    (hloop : ∀ i, (exterior ω).arrive (spoke ω x i) ≠ .inl x)
    (hroot : Function.Injective (fun i => (exterior ω).arrive (spoke ω x i)))
    (v : RemainingVertex x) :
    (removedExterior ω x).degree v + (if v ∈ survivingTerminals x then 3 else 0) ≤
      if v ∈ Finset.univ.map (switchRoots ω x hloop hroot) then 3 else 4 := by
  have hd := remaining_degree_le ω x v
  have hterm : v ∈ survivingTerminals x ↔ v.val.isRight = true := by
    unfold survivingTerminals
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  simp only [hterm]
  by_cases hr : v ∈ Finset.univ.map (switchRoots ω x hloop hroot)
  · obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hr
    have ht := root_degree_lt ω x hloop hroot i
    rw [hi] at ht
    rw [ite_eq_left hr]
    cases hv : v.val with
    | inl z =>
      rw [hv, active_degree] at ht
      simp only [Sum.isRight, Bool.false_eq_true, ite_false, add_zero]
      exact Nat.le_of_lt_succ ht
    | inr z =>
      rw [hv, boundary_degree] at ht
      simp only [Sum.isRight, ite_true]
      omega
  · rw [ite_eq_right hr]
    cases hv : v.val with
    | inl z =>
      rw [hv, active_degree] at hd
      simpa [hv] using hd
    | inr z =>
      rw [hv, boundary_degree] at hd
      simp
      omega

/-- Build the actual nearest-root forest for four distinct nonloop
spokes of the frozen physical exposed graph. -/
noncomputable def physicalForest
    (hloop : ∀ i, (exterior ω).arrive (spoke ω x i) ≠ .inl x)
    (hroot : Function.Injective (fun i => (exterior ω).arrive (spoke ω x i))) :=
  (removedExterior ω x).nearestRootForest (switchRoots ω x hloop hroot)
    (survivingTerminals x) (physical_exterior_slot_capacity ω x hloop hroot)

noncomputable def physicalForestNames
    (hloop : ∀ i, (exterior ω).arrive (spoke ω x i) ≠ .inl x)
    (hroot : Function.Injective (fun i => (exterior ω).arrive (spoke ω x i))) :
    (physicalForest ω x hloop hroot).PhysicalNames (inside := inside) (active := active) ω :=
  physicalNamesOfOrientedRemoval ω x _ _ hloop hroot rfl

/-- Centered-switch drift in the actual exposed graph, with the
coefficient written as the expected number of realized short physical
circuits under uniform completion of this frozen graph. -/
theorem physical_forest_switch_drift
    (hloop : ∀ i, (exterior ω).arrive (spoke ω x i) ≠ .inl x)
    (hroot : Function.Injective (fun i => (exterior ω).arrive (spoke ω x i)))
    (r : ℕ) (u : ExposedVertex inside active → ℝ) :
    let F := physicalForest ω x hloop hroot
    let P := physicalForestNames ω x hloop hroot
    let old := fun v : RemainingVertex x => u v.val
    let ports := fun i => u ((exterior ω).arrive (spoke ω x i))
    let f := centered ports
    let η := fun p => F.perturb r (switchShift f p)
    let v := fun p w => old w + η p w
    let c := (∑ colors : ExposedVertex inside active → Fin 3, ∑ e : F.cross r,
      eventWeight ((P.crossCycle e).Realizes (fillActive inside active ω colors)) 1) /
        (Fintype.card (ExposedVertex inside active → Fin 3) : ℝ)
    uniformMean (fun p => pairedEnergy (fun i => v p (F.root i)) p +
      (∑ e, (((removedExterior ω x).orientAway
        ((removedExterior ω x).nearestDepth (switchRoots ω x hloop hroot))).wireSq (v p) e -
        ((removedExterior ω x).orientAway
        ((removedExterior ω x).nearestDepth (switchRoots ω x hloop hroot))).wireSq old e)) +
      2 * (∑ w ∈ F.terminal, η p w ^ 2) - (∑ i, (ports i - u (.inl x)) ^ 2)) ≤
        (4 * c + (1 / 8 : ℝ) * (1 / 3 : ℝ) ^ r) * centeredStar f -
          4 * (meanFour ports - u (.inl x)) ^ 2 := by
  let F := physicalForest ω x hloop hroot
  let P := physicalForestNames ω x hloop hroot
  let old := fun v : RemainingVertex x => u v.val
  have h := F.centered_switch_forest_drift r old (u (.inl x))
  dsimp only at h
  rw [P.circuit_charge_expectation] at h
  exact h

end Lorentz.Network.ExposedWire
