module

public import Lorentz.Transport.OutputEnergy
public import Lorentz.NetworkResistanceTail

@[expose] public section

namespace Lorentz.Transport

open Exposure Network Network.ExposedWire Network.PhysicalEnergy

variable {inside active : Finset Vertex}

/-- The vertices used by the physical energy consist of the named
ordinary endpoints and the finitely many occupied coarse cells. -/
abbrev ResponseVertex (geo : Geometry) (inside active : Finset Vertex) :=
  ExposedVertex inside active ⊕ ↥(cells geo inside)

def responseVertexLabel (geo : Geometry) :
    ResponseVertex geo inside active → LabelVertex inside active :=
  Sum.map id Subtype.val

noncomputable def responseGridWire (geo : Geometry) (axis : Bool) (k : GridWire geo inside) :
    Wire (ResponseVertex geo inside active) :=
  let value := PhysicalGrid.midpoint axis (position geo axis geo.origin)
    ((geo.mesh : ℝ) / geo.side) k.val
  let C := cells geo inside
  if h : k.val.1 ∈ C then
    if h' : PhysicalGrid.head k.val ∈ C then Wire.unit (.inr ⟨k.val.1, h⟩)
      (.inr ⟨PhysicalGrid.head k.val, h'⟩)
    else ⟨.free (.inr ⟨k.val.1, h⟩), .fixed value, 1, zero_le_one⟩
  else if h' : PhysicalGrid.head k.val ∈ C then
    ⟨.fixed value, .free (.inr ⟨PhysicalGrid.head k.val, h'⟩), 1, zero_le_one⟩
  else ⟨.fixed 0, .fixed 0, 0, le_rfl⟩

noncomputable def responsePenalty (geo : Geometry) (axis : Bool) :
    ExposedVertex inside active → Wire (ResponseVertex geo inside active)
  | .inl _ => ⟨.fixed 0, .fixed 0, 0, le_rfl⟩
  | .inr a => ⟨.free (.inl (.inr a)), .fixed (terminalPosition geo axis a.val), 2, by norm_num⟩

noncomputable def responseOrdinaryBlock (geo : Geometry) (axis : Bool) (ω : Config) :
    Graph (ResponseVertex geo inside active) (Wires inside active ω × Fin 3) :=
  fun (e, i) => if i = 0 then Wire.unit (.inl (tailVertex ω e)) (.inl (headVertex ω e))
    else if i = 1 then responsePenalty geo axis (tailVertex ω e)
    else responsePenalty geo axis (headVertex ω e)

theorem activeCell_mem (geo : Geometry) (a : Active inside active) :
    PhysicalGrid.cellOf geo.origin geo.mesh a.val ∈ cells geo inside :=
  Finset.mem_image_of_mem _ (Finset.mem_inter.mp a.property).1

noncomputable def responseConnection (geo : Geometry) :
    Graph (ResponseVertex geo inside active) (Active inside active) :=
  fun a => ⟨.free (.inl (.inl a)),
    .free (.inr ⟨PhysicalGrid.cellOf geo.origin geo.mesh a.val, activeCell_mem geo a⟩),
    geo.weak, geo.weak_nonneg⟩

/-- The actual physical response network, with the same soft terminals,
ordinary wires, grid pins, and weak connections as the energy minimizer. -/
noncomputable def responseGraph (geo : Geometry) (axis : Bool) (ω : Config) :
    Graph (ResponseVertex geo inside active) (WireIndex geo inside active ω) :=
  ((responseOrdinaryBlock geo axis ω).join (responseGridWire geo axis)).join (responseConnection geo)

def responseOrdinaryWire (geo : Geometry) (ω : Config) :
    Wires inside active ω ↪ WireIndex geo inside active ω :=
  ⟨fun e => .inl (.inl (e, 0)), fun _ _ h => congrArg Prod.fst (Sum.inl.inj (Sum.inl.inj h))⟩

theorem responseGraph_ordinary (geo : Geometry) (axis : Bool) (ω : Config) (e : Wires inside active ω) :
    responseGraph geo axis ω (responseOrdinaryWire geo ω e) =
      Wire.unit (.inl ((exterior ω).tail e)) (.inl ((exterior ω).head e)) := by
  change responseOrdinaryBlock geo axis ω (e, 0) = _
  simp [responseOrdinaryBlock, tailVertex, headVertex]

theorem responseGraph_map (geo : Geometry) (axis : Bool) (ω : Config)
    (e : WireIndex geo inside active ω) :
    mapWire (responseVertexLabel geo) (responseGraph geo axis ω e) = graph geo axis ω e := by
  rcases e with (⟨w,j⟩ | k) | a
  · simp only [responseGraph, graph, Graph.join, Sum.elim_inl, responseOrdinaryBlock, ordinaryBlock]
    split
    · rfl
    · split
      · cases tailVertex ω w <;> rfl
      · cases headVertex ω w <;> rfl
  · simp only [responseGraph, graph, Graph.join, Sum.elim_inl, Sum.elim_inr, responseGridWire,
      grid, PhysicalGrid.coarseWire]
    split
    · split <;> rfl
    · split <;> rfl
  · rfl

theorem responseGraph_energy (geo : Geometry) (axis : Bool) (ω : Config)
    (u : LabelVertex inside active → ℝ) :
    energy (responseGraph geo axis ω) (u ∘ responseVertexLabel geo) = energy (graph geo axis ω) u := by
  apply Finset.sum_congr rfl
  intro e _
  have hstep := mapWire_step (responseVertexLabel geo) (responseGraph geo axis ω e) u
  rw [responseGraph_map] at hstep
  have hw := congrArg Wire.weight (responseGraph_map geo axis ω e)
  rw [← hstep, ← hw]
  rfl

private def eastResponseKey (geo : Geometry) (k : ↥(cells geo inside)) : GridWire geo inside :=
  ⟨(k.val, false), Finset.mem_biUnion.mpr ⟨k.val, k.property, by simp [incidentKeys]⟩⟩

private theorem responseGrid_groundReach (geo : Geometry) (axis : Bool) (ω : Config)
    (k : ↥(cells geo inside)) : GroundReach (responseGraph (active := active) geo axis ω) (.free (.inr k)) := by
  classical
  let B : ℤ := ((cells geo inside).sup fun x ↦ x.1.natAbs : ℕ)
  let dist (p : ↥(cells geo inside)) : ℕ := (B - p.val.1).toNat
  have hh (p : ↥(cells geo inside)) : p.val.1 ≤ B := by
    have hsup := Finset.le_sup (f := fun x : Vertex ↦ x.1.natAbs) p.property
    have hcast : (p.val.1.natAbs : ℤ) ≤ B := Int.ofNat_le.mpr hsup
    exact Int.le_natAbs.trans hcast
  generalize hn : dist k = n
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    let e := eastResponseKey geo k
    let x := PhysicalGrid.head e.val
    let j : WireIndex geo inside active ω := .inl (.inr e)
    have he : e.val.1 ∈ cells geo inside := k.property
    change dist k = n at hn
    by_cases hx : x ∈ cells geo inside
    · let k' : ↥(cells geo inside) := ⟨x, hx⟩
      have hx₁ : x.1 = k.val.1 + 1 := rfl
      have hlt : dist k' < n := by
        have hb := hh k'
        change x.1 ≤ B at hb
        unfold dist at hn ⊢
        change (B - x.1).toNat < n
        rw [hx₁] at hb ⊢
        omega
      have hj : responseGraph geo axis ω j = Wire.unit (.inr k) (.inr k') := by
        simp only [j, responseGraph, Graph.join, Sum.elim_inl, Sum.elim_inr, responseGridWire,
          dite_eq_left he, show PhysicalGrid.head e.val ∈ cells geo inside from hx]
        rfl
      have hreach := ih _ hlt k' rfl
      have htail := GroundReach.tail j (show 0 < (responseGraph geo axis ω j).weight from by
        rw [hj]; exact zero_lt_one) (show GroundReach (responseGraph geo axis ω)
          (responseGraph geo axis ω j).head from by rw [hj]; exact hreach)
      rw [hj] at htail
      exact htail
    · let g := PhysicalGrid.midpoint axis (position geo axis geo.origin) ((geo.mesh : ℝ) / geo.side) e.val
      have hj : responseGraph geo axis ω j =
          ⟨.free (.inr k), .fixed g, 1, zero_le_one⟩ := by
        simp only [j, responseGraph, Graph.join, Sum.elim_inl, Sum.elim_inr, responseGridWire,
          dite_eq_left he, dite_eq_right (show PhysicalGrid.head e.val ∉ cells geo inside from hx)]
        rfl
      have htail := GroundReach.tail j (show 0 < (responseGraph geo axis ω j).weight from by
        rw [hj]; exact zero_lt_one) (show GroundReach (responseGraph geo axis ω)
          (responseGraph geo axis ω j).head from by rw [hj]; exact GroundReach.fixed g)
      rw [hj] at htail
      exact htail

/-- Every physical response vertex reaches a fixed pin. This includes
cells in any component, active sites attached by their positive weak
connection, and each boundary terminal with its own soft pin. -/
theorem responseGraph_isGrounded (geo : Geometry) (axis : Bool) (ω : Config) (hweak : 0 < geo.weak) :
    IsGrounded (responseGraph (inside := inside) (active := active) geo axis ω) := by
  apply isGrounded_of_groundReach
  rintro ((a | a) | k)
  · let i : WireIndex geo inside active ω := .inr a
    exact GroundReach.tail i hweak
      (responseGrid_groundReach geo axis ω ⟨_, activeCell_mem geo a⟩)
  · obtain ⟨e, h⟩ := (endEquiv ω).surjective a.val
    rcases e with ⟨e, side⟩
    let i : ℕ := if side then 2 else 1
    have hi : i < 3 := by cases side <;> decide
    let k : WireIndex geo inside active ω := .inl (.inl (e, ⟨i, hi⟩))
    have hend : endVertex a.val = (.inr a : ExposedVertex inside active) :=
      (endVertex_eq_inr_iff a.val a).2 rfl
    have hk : responseGraph geo axis ω k = responsePenalty geo axis (.inr a) := by
      cases side
      · have ht : tailVertex ω e = (.inr a : ExposedVertex inside active) :=
          (congrArg endVertex h).trans hend
        simp [k, i, responseGraph, Graph.join, responseOrdinaryBlock, ht]
      · have ht : headVertex ω e = (.inr a : ExposedVertex inside active) :=
          (congrArg endVertex h).trans hend
        simp [k, i, responseGraph, Graph.join, responseOrdinaryBlock, ht]
    have hp : GroundReach (responseGraph geo axis ω) (responseGraph geo axis ω k).head := by
      rw [hk]
      exact GroundReach.fixed _
    have ht := GroundReach.tail k (show 0 < (responseGraph geo axis ω k).weight from by
      rw [hk]; simp [responsePenalty]) hp
    rw [hk] at ht
    exact ht
  · exact responseGrid_groundReach geo axis ω k

/-- Unit current from the fixed arrival of one named ordinary incidence
to ground in the finite physical response graph. -/
noncomputable def responseGroundVoltage (geo : Geometry) (axis : Bool) (ω : Config) (hweak : 0 < geo.weak)
    (d : Incidence (Wires inside active ω)) : ResponseVertex geo inside active → ℝ :=
  (exists_groundCurrent (responseGraph geo axis ω) (responseGraph_isGrounded geo axis ω hweak)
    (.inl ((exterior ω).arrive d))).choose

theorem responseGroundVoltage_isResponse (geo : Geometry) (axis : Bool) (ω : Config)
    (hweak : 0 < geo.weak) (d : Incidence (Wires inside active ω)) :
    IsResponse (responseGraph geo axis ω) (fun g => g (.inl ((exterior ω).arrive d)))
      (responseGroundVoltage geo axis ω hweak d) :=
  (exists_groundCurrent (responseGraph geo axis ω) (responseGraph_isGrounded geo axis ω hweak)
    (.inl ((exterior ω).arrive d))).choose_spec

/-- The start cost uses the actual minimizing labels and is charged only
at active arrivals. Terminal-to-terminal wires do not enter this budget. -/
noncomputable def responseStartCost (geo : Geometry) (axis : Bool) (ω : Config)
    (d : Incidence (Wires inside active ω)) : ℝ :=
  if ((exterior ω).arrive d).isLeft then stepSq ω (minimizer geo axis ω) d.1 else 0

theorem responseStartCost_nonneg (geo : Geometry) (axis : Bool) (ω : Config)
    (d : Incidence (Wires inside active ω)) : 0 ≤ responseStartCost geo axis ω d := by
  unfold responseStartCost stepSq
  split <;> positivity

theorem responseStartCost_sum_le (geo : Geometry) (axis : Bool) (ω : Config) :
    (∑ d : Incidence (Wires inside active ω), responseStartCost geo axis ω d) ≤
      2 * subtracted (inside := inside) (active := active) geo axis ω (minimizer geo axis ω) := by
  let u := minimizer (inside := inside) (active := active) geo axis ω
  have hwire (e : Wires inside active ω) :
      responseStartCost geo axis ω (e, false) + responseStartCost geo axis ω (e, true) ≤
        2 * (wireCost geo axis ω u e - wireConstant geo axis ω e) := by
    have hn := wire_remainder_nonneg geo axis ω u e
    change (if (headVertex ω e).isLeft then stepSq ω u e else 0) +
      (if (tailVertex ω e).isLeft then stepSq ω u e else 0) ≤ _
    unfold stepSq wireCost wireConstant at *
    generalize tailVertex ω e = a at *
    generalize headVertex ω e = b at *
    have ha := penaltyCost_nonneg geo axis u a
    have hb := penaltyCost_nonneg geo axis u b
    have hs := sq_nonneg (u (.inl a) - u (.inl b))
    cases a <;> cases b <;>
      simp only [Sum.isLeft, Bool.false_eq_true, ite_true, ite_false, isolatedConstant, sub_zero] at * <;>
      linarith
  rw [Fintype.sum_prod_type, subtracted_eq]
  simp only [Fintype.sum_bool, add_comm (responseStartCost geo axis ω (_, true))]
  have hsum := Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) ↦ hwire e
  rw [← Finset.mul_sum] at hsum
  linarith only [hsum, energy_nonneg (grid geo axis) u, energy_nonneg (connection geo) u]

/-- The start is fixed before any active pairing is read. The event is the
full physical named-wire exploration used to dominate selected arc charges. -/
def physicalResponseEvent (geo : Geometry) (axis : Bool) (ω : Config)
    (hweak : 0 < geo.weak) (d : Incidence (Wires inside active ω)) (n : ℕ) (z : ℝ)
    (color : ExposedVertex inside active → Fin 3) : Prop :=
  (portTrace ω).largeIncidenceEvent (responseGraph geo axis ω) Sum.inl
    (responseGraph_isGrounded geo axis ω hweak) ⟨d, ∅⟩ n z
    (responseGroundVoltage geo axis ω hweak d) color

open Lorentz.Adaptive in
theorem physicalResponseEvent_tail (geo : Geometry) (axis : Bool) (ω : Config)
    (hweak : 0 < geo.weak) (d : Incidence (Wires inside active ω)) (n k : ℕ) (z : ℝ)
    (hk : 4 * k ≤ z / 512) :
    let mass := fun _ : ExposedVertex inside active → Fin 3 ↦
      (Fintype.card (ExposedVertex inside active → Fin 3) : ℝ)⁻¹
    weightedMean mass (fun color ↦ eventWeight (physicalResponseEvent geo axis ω hweak d n z color) 1) ≤
      2 * (1 / 3 : ℝ) ^ k := by
  intro mass
  have hcard : 0 < (Fintype.card (ExposedVertex inside active → Fin 3) : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨fun _ ↦ 0⟩)
  exact (portTrace ω).incidence_bin_tail (responseGraph geo axis ω)
    (responseOrdinaryWire geo ω) Sum.inl
    (fun e ↦ by rw [responseGraph_ordinary]; rfl)
    (fun e ↦ by rw [responseGraph_ordinary]; rfl)
    (fun e ↦ by rw [responseGraph_ordinary]; rfl)
    (responseGraph_isGrounded geo axis ω hweak) ⟨d, ∅⟩ n k z hk
    (responseGroundVoltage geo axis ω hweak d) (responseGroundVoltage_isResponse geo axis ω hweak d)
    mass (fun _ ↦ inv_nonneg.mpr hcard.le) (by simp [mass, nsmul_eq_mul])
    (fun _ _ _ ↦ rfl)

end Lorentz.Transport
