module

public import Lorentz.NetworkEnergyEndpoints
public import Lorentz.NetworkEnergyCrossings

@[expose] public section

namespace Lorentz.Network.PhysicalEnergy

open Lorentz.Exposure ExposedWire Function

variable {inside active : Finset Vertex}

noncomputable def spacing (geo : Geometry) : ℝ := (geo.mesh : ℝ) / geo.side

theorem spacing_nonneg (geo : Geometry) : 0 ≤ spacing geo :=
  div_nonneg (by exact_mod_cast geo.mesh_pos.le) geo.side_pos.le

private theorem terminal_midpoint_reverse (a : Dart) : a.reverse.point (1 / 2) = a.point (1 / 2) := by
  change (1 - 1 / 2 : ℝ) • a.head.toPoint + (1 / 2 : ℝ) • a.reverse.head.toPoint = _
  rw [Dart.head_reverse]
  simp only [Dart.point, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
  rw [add_comm]

theorem wire_first_mem (a : WireEnd inside active) (ω : Config) :
    a.dart ∈ a.trace ω := by
  unfold WireEnd.trace
  split
  · rename_i h
    let s : CutStub (spliceInterior inside active) := ⟨a.dart, h, a.atStop⟩
    change a.dart ∈ s.trace ω
    have hn : 0 < (s.trace ω).length := by simp
    have he := s.trace_getElem ω 0 hn
    rw [iterate_zero, id_eq] at he
    have hm := List.getElem_mem hn
    rw [he] at hm
    exact hm
  · simp

theorem wire_last_mem (a : WireEnd inside active) (ω : Config) :
    a.lastDart ω ∈ a.trace ω := by
  by_cases h : a.dart.head ∈ spliceInterior inside active
  · let s : CutStub (spliceInterior inside active) := ⟨a.dart, h, a.atStop⟩
    unfold WireEnd.trace WireEnd.lastDart
    rw [dite_eq_left h, dite_eq_left h]
    change (successor ω)^[s.exitIndex ω] a.dart ∈ s.trace ω
    have hn : s.exitIndex ω < (s.trace ω).length := by simp
    exact (s.trace_getElem ω _ hn) ▸ List.getElem_mem hn
  · simp [WireEnd.trace, WireEnd.lastDart, h]

private theorem prescribedEnd_first (geo : Geometry) (axis : Bool) (a : WireEnd inside active) :
    prescribedEnd geo axis a = coordinate axis
      (a.dart.point (if a.dart.tail ∈ inside then 0 else 1 / 2)) / geo.side := by
  by_cases h : a.dart.tail ∈ inside
  · simp [prescribedEnd, h, Dart.point, position]
  · simp [prescribedEnd, h, terminalPosition]

private theorem prescribedEnd_last (geo : Geometry) (axis : Bool) (ω : Config)
    (a : WireEnd inside active) :
    prescribedEnd geo axis (a.other ω) = coordinate axis
      ((a.lastDart ω).point (if (a.other ω).dart.tail ∈ inside then 1 else 1 / 2)) / geo.side := by
  by_cases h : (a.other ω).dart.tail ∈ inside
  · rw [prescribedEnd, ite_eq_left h, ite_eq_left h]
    change position geo axis (a.lastDart ω).head = _
    simp [Dart.point, position]
  · rw [prescribedEnd, ite_eq_right h, ite_eq_right h, terminalPosition]
    change coordinate axis ((a.lastDart ω).reverse.point (1 / 2)) / geo.side = _
    rw [terminal_midpoint_reverse]

private theorem coordinate_gap_sq (axis : Bool) (a b : Point) :
    (coordinate axis a - coordinate axis b) ^ 2 ≤ euclideanDistance a b ^ 2 := by
  unfold euclideanDistance
  rw [Real.sq_sqrt (by positivity)]
  cases axis <;> simp only [coordinate, Bool.false_eq_true, ite_false, ite_true] <;>
    nlinarith only [sq_nonneg (a.1 - b.1), sq_nonneg (a.2 - b.2)]

/-- A wire of physical diameter at most t costs at most the squared
normalized diameter in each coordinate, after terminal minimization. -/
theorem trial_wire_cost_le_diameter (geo : Geometry) (axis : Bool) (ω : Config)
    (e : Wires inside active ω) {t : ℝ} (_ht : 0 ≤ t)
    (hspan : diameterAtMost t ((endEquiv ω (e, false)).trace ω)) :
    wireCost geo axis ω (trial geo axis ω) e - wireConstant geo axis ω e ≤ (t / geo.side) ^ 2 := by
  let a := endEquiv ω (e, false)
  let b := a.other ω
  let s : ℝ := if a.dart.tail ∈ inside then 0 else 1 / 2
  let z : ℝ := if b.dart.tail ∈ inside then 1 else 1 / 2
  have hs : s ∈ Set.Icc (0 : ℝ) 1 := by unfold s; split <;> norm_num
  have hz : z ∈ Set.Icc (0 : ℝ) 1 := by unfold z; split <;> norm_num
  have he := hspan a.dart (wire_first_mem a ω) (a.lastDart ω) (wire_last_mem a ω) s hs z hz
  have he₀ : 0 ≤ euclideanDistance (a.dart.point s) ((a.lastDart ω).point z) := Real.sqrt_nonneg _
  have hm := (coordinate_gap_sq axis (a.dart.point s) ((a.lastDart ω).point z)).trans
    (pow_le_pow_left₀ he₀ he 2)
  have hgap : (prescribedEnd geo axis a - prescribedEnd geo axis b) ^ 2 ≤ (t / geo.side) ^ 2 := by
    rw [prescribedEnd_first, prescribedEnd_last, ← sub_div, div_pow, div_pow]
    exact div_le_div_of_nonneg_right hm (sq_nonneg _)
  rw [trial_wire_remainder]
  by_cases h : a.dart.tail ∈ inside ∨ b.dart.tail ∈ inside
  · change (if a.dart.tail ∈ inside ∨ b.dart.tail ∈ inside then _ else _) ≤ _
    rwa [ite_eq_left h]
  · obtain ⟨ha, hb⟩ := not_or.mp h
    change (if a.dart.tail ∈ inside ∨ b.dart.tail ∈ inside then _ else _) ≤ _
    rw [ite_eq_right h]
    simp only [prescribedEnd, ite_eq_right ha, ite_eq_right hb] at hgap
    split <;> nlinarith only [hgap, sq_nonneg (t / geo.side),
      sq_nonneg (terminalPosition geo axis a - terminalPosition geo axis b)]

/-- A wire with neither end active is free in the trial energy unless
it is an opposite terminal pair. -/
theorem trial_wire_zero_of_nonOpposite_terminal (geo : Geometry) (axis : Bool) (ω : Config)
    (e : Wires inside active ω)
    (ha : (endEquiv ω (e, false)).dart.tail ∉ inside)
    (hb : ((endEquiv ω (e, false)).other ω).dart.tail ∉ inside)
    (ho : ¬ opposite ((endEquiv ω (e, false))) ((endEquiv ω (e, false)).other ω)) :
    wireCost geo axis ω (trial geo axis ω) e - wireConstant geo axis ω e = 0 := by
  simp [trial_wire_remainder, ha, hb, ho]

theorem grid_trial_le (geo : Geometry) (axis : Bool) (ω : Config) :
    energy (grid (active := active) geo axis) (trial (inside := inside) geo axis ω) ≤
      ((keys geo inside).card : ℝ) * (spacing geo) ^ 2 := by
  unfold energy
  have hcard : Fintype.card (GridWire geo inside) = (keys geo inside).card := Fintype.card_coe _
  rw [← hcard, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro k _
  rw [grid, mapWire_step]
  change (PhysicalGrid.coarseWire (cells geo inside) axis (position geo axis geo.origin)
    (spacing geo) k.val).weight *
      (PhysicalGrid.coarseWire (cells geo inside) axis (position geo axis geo.origin)
        (spacing geo) k.val).step (midpointLabel geo axis) ^ 2 ≤ _
  have h := PhysicalGrid.center_step axis (position geo axis geo.origin) (spacing geo) k.val
  change midpointLabel geo axis (PhysicalGrid.head k.val) - midpointLabel geo axis k.val.1 = _ at h
  have hsq : (midpointLabel geo axis k.val.1 - midpointLabel geo axis (PhysicalGrid.head k.val)) ^ 2
      ≤ spacing geo ^ 2 := by
    rw [show midpointLabel geo axis k.val.1 - midpointLabel geo axis (PhysicalGrid.head k.val) =
      -(if axis = k.val.2 then spacing geo else 0) by linarith only [h]]
    split <;> norm_num
    positivity
  by_cases ha : k.val.1 ∈ cells geo inside <;> by_cases hb : PhysicalGrid.head k.val ∈ cells geo inside <;>
    simp only [PhysicalGrid.coarseWire, ha, hb, ite_true, ite_false, Wire.unit, Wire.step, Endpoint.label,
      one_mul, zero_mul]
  · exact hsq
  · change (midpointLabel geo axis k.val.1 -
      (midpointLabel geo axis k.val.1 + midpointLabel geo axis (PhysicalGrid.head k.val)) / 2) ^ 2 ≤ _
    nlinarith only [hsq, sq_nonneg (spacing geo)]
  · change ((midpointLabel geo axis k.val.1 + midpointLabel geo axis (PhysicalGrid.head k.val)) / 2 -
      midpointLabel geo axis (PhysicalGrid.head k.val)) ^ 2 ≤ _
    nlinarith only [hsq, sq_nonneg (spacing geo)]
  · positivity

theorem connection_trial_le (geo : Geometry) (axis : Bool) (ω : Config) :
    energy (connection (inside := inside) (active := active) geo) (trial geo axis ω) ≤
      ((inside ∩ active).card : ℝ) * (geo.weak * (spacing geo / 2) ^ 2) := by
  unfold energy
  have hcard : Fintype.card (Active inside active) = (inside ∩ active).card := Fintype.card_coe _
  rw [← hcard, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro a _
  change geo.weak * (position geo axis a.val -
    midpointLabel geo axis (PhysicalGrid.cellOf geo.origin geo.mesh a.val)) ^ 2 ≤ _
  have h : |position geo axis a.val -
      midpointLabel geo axis (PhysicalGrid.cellOf geo.origin geo.mesh a.val)| ≤ spacing geo / 2 := by
    cases axis
    · exact PhysicalGrid.scaled_cell_center_error geo.mesh_pos geo.side_pos geo.origin.1 a.val.1
    · exact PhysicalGrid.scaled_cell_center_error geo.mesh_pos geo.side_pos geo.origin.2 a.val.2
  apply mul_le_mul_of_nonneg_left _ geo.weak_nonneg
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

/-- Every dart of the contracted wire touches the cut square, including
the first and last crossing darts. -/
theorem wire_dart_touches_inside (a : WireEnd inside active) (ω : Config)
    {d : Dart} (hd : d ∈ a.trace ω) : d.tail ∈ inside ∨ d.head ∈ inside := by
  unfold WireEnd.trace at hd
  split at hd
  · rename_i h
    let s : CutStub (spliceInterior inside active) := ⟨a.dart, h, a.atStop⟩
    change d ∈ s.trace ω at hd
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hd
    rw [s.trace_getElem ω j hj] at he
    subst d
    by_cases h₀ : j = 0
    · subst j
      simpa using a.crossesOrInside
    · have hjs : j = (j - 1) + 1 := by omega
      have hlen : j - 1 < s.exitIndex ω := by
        rw [CutStub.trace_length] at hj
        omega
      left
      rw [hjs, iterate_succ_apply', successor_tail]
      exact (Finset.mem_sdiff.mp (s.head_before_exitIndex ω hlen)).1
  · have he := List.mem_singleton.mp hd
    exact he.symm ▸ a.crossesOrInside

/-- Full, untrimmed wire diameter has a uniform cap on the actual
lattice square. The extra boundary bond lengths fit in the factor three. -/
theorem wire_diameter_cap {c : Vertex} {r : ℕ} {active : Finset Vertex}
    (a : WireEnd (square c r) active) (ω : Config) :
    diameterAtMost (3 * (2 * (r : ℝ) + 1)) (a.trace ω) := by
  have hpoint (d : Dart) (hd : d ∈ a.trace ω) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      (c.1 : ℝ) - r - 1 ≤ (d.point t).1 ∧ (d.point t).1 ≤ (c.1 : ℝ) + r + 1 ∧
        (c.2 : ℝ) - r - 1 ≤ (d.point t).2 ∧ (d.point t).2 ≤ (c.2 : ℝ) + r + 1 := by
    have htouch := wire_dart_touches_inside a ω hd
    have hEnds :
        (c.1 : ℝ) - r - 1 ≤ d.tail.1 ∧ (d.tail.1 : ℝ) ≤ (c.1 : ℝ) + r + 1 ∧
        (c.2 : ℝ) - r - 1 ≤ d.tail.2 ∧ (d.tail.2 : ℝ) ≤ (c.2 : ℝ) + r + 1 ∧
        (c.1 : ℝ) - r - 1 ≤ d.head.1 ∧ (d.head.1 : ℝ) ≤ (c.1 : ℝ) + r + 1 ∧
        (c.2 : ℝ) - r - 1 ≤ d.head.2 ∧ (d.head.2 : ℝ) ≤ (c.2 : ℝ) + r + 1 := by
      have he : (c.1 - r - 1 : ℤ) ≤ d.tail.1 ∧ d.tail.1 ≤ c.1 + r + 1 ∧
          (c.2 - r - 1 : ℤ) ≤ d.tail.2 ∧ d.tail.2 ≤ c.2 + r + 1 ∧
          (c.1 - r - 1 : ℤ) ≤ d.head.1 ∧ d.head.1 ≤ c.1 + r + 1 ∧
          (c.2 - r - 1 : ℤ) ≤ d.head.2 ∧ d.head.2 ≤ c.2 + r + 1 := by
        simp only [mem_square] at htouch
        cases hdirection : d.direction <;>
          simp only [Dart.head, hdirection, Direction.step, Prod.fst_add, Prod.snd_add] at htouch ⊢ <;> omega
      exact_mod_cast he
    have ht' : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    rcases hEnds with ⟨a₀, a₁, b₀, b₁, c₀, c₁, d₀, d₁⟩
    simp only [Dart.point, Vertex.toPoint, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]
    refine ⟨?_, ?_, ?_, ?_⟩
    · nlinarith only [mul_le_mul_of_nonneg_left a₀ ht', mul_le_mul_of_nonneg_left c₀ ht.1]
    · nlinarith only [mul_le_mul_of_nonneg_left a₁ ht', mul_le_mul_of_nonneg_left c₁ ht.1]
    · nlinarith only [mul_le_mul_of_nonneg_left b₀ ht', mul_le_mul_of_nonneg_left d₀ ht.1]
    · nlinarith only [mul_le_mul_of_nonneg_left b₁ ht', mul_le_mul_of_nonneg_left d₁ ht.1]
  intro e he f hf s hs t ht
  have hp := hpoint e he s hs
  have hq := hpoint f hf t ht
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hx : |(e.point s).1 - (f.point t).1| ≤ 2 * ((r : ℝ) + 1) := abs_le.mpr
    ⟨by linarith [hp.1, hq.2.1], by linarith [hp.2.1, hq.1]⟩
  have hy : |(e.point s).2 - (f.point t).2| ≤ 2 * ((r : ℝ) + 1) := abs_le.mpr
    ⟨by linarith [hp.2.2.1, hq.2.2.2], by linarith [hp.2.2.2, hq.2.2.1]⟩
  have hx' := pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hy' := pow_le_pow_left₀ (abs_nonneg _) hy 2
  rw [sq_abs] at hx' hy'
  unfold euclideanDistance
  rw [Real.sqrt_le_iff]
  constructor
  · positivity
  · nlinarith only [hx', hy', hr, sq_nonneg (r : ℝ)]

/-- Count the named wires that can have a nonzero short-wire trial
charge through one of their active ends. -/
noncomputable def activeWires (inside active : Finset Vertex) (ω : Config) :
    Finset (Wires inside active ω) :=
  Finset.univ.filter fun e =>
    (endEquiv ω (e, false)).dart.tail ∈ inside ∨ (endEquiv ω (e, true)).dart.tail ∈ inside

theorem activeWires_card_le (inside active : Finset Vertex) (ω : Config) :
    (activeWires inside active ω).card ≤ 4 * (inside ∩ active).card := by
  classical
  let d (e : activeWires inside active ω) : WireEnd inside active :=
    endEquiv ω (e.val, decide ((endEquiv ω (e.val, false)).dart.tail ∉ inside))
  have hd (e : activeWires inside active ω) : (d e).dart.tail ∈ inside := by
    have he := (Finset.mem_filter.mp e.property).2
    by_cases ht : (endEquiv ω (e.val, false)).dart.tail ∈ inside
    · simp [d, ht]
    · simpa [d, ht] using he.resolve_left ht
  let f (e : activeWires inside active ω) : Active inside active × Direction :=
    (activeLocation (d e) (hd e), (d e).dart.direction)
  have hinj : Function.Injective f := by
    intro a b he
    have hD : d a = d b := WireEnd.dart_injective (Dart.ext
      (congrArg (fun p : Active inside active × Direction => p.1.val) he)
      (congrArg Prod.snd he))
    have he' := (endEquiv ω).injective hD
    exact Subtype.ext (congrArg Prod.fst he')
  have hc := Fintype.card_le_of_injective f hinj
  simpa only [Fintype.card_coe, Fintype.card_prod, show Fintype.card Direction = 4 by decide,
    Nat.mul_comm] using hc

/-- Count physical named wires above the diameter threshold, once
per wire rather than once for each possible entering stub. -/
noncomputable def longWireCount (inside active : Finset Vertex) (ω : Config) (t : ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter fun e : Wires inside active ω =>
    ¬ diameterAtMost t ((endEquiv ω (e, false)).trace ω)).card

noncomputable def diameterScale (short : ℝ) (j : ℕ) : ℝ := short * (2 : ℝ) ^ j

theorem exists_diameterScale_ge {short : ℝ} (hshort : 0 < short) (bound : ℝ) :
    ∃ N : ℕ, bound ≤ diameterScale short N := by
  obtain ⟨N, hN⟩ := exists_nat_gt (bound / short)
  have hpow : (N : ℝ) ≤ (2 : ℝ)^N := by exact_mod_cast N.lt_two_pow_self.le
  refine ⟨N, ?_⟩
  rw [diameterScale, mul_comm]
  exact (div_le_iff₀ hshort).mp (hN.le.trans hpow)

noncomputable def dyadicCost (geo : Geometry) (short : ℝ) (j : ℕ) : ℝ :=
  min 9 ((diameterScale short (j + 1) / geo.side) ^ 2)

theorem dyadicCost_nonneg (geo : Geometry) (short : ℝ) (j : ℕ) :
    0 ≤ dyadicCost geo short j := le_min (by norm_num) (sq_nonneg _)

/-- A short terminal-terminal wire cannot be an opposite crossing.
Consequently such a wire contributes zero after the initial minimization
and the isolated-pair subtraction. -/
theorem short_trial_zero {c : Vertex} {r : ℕ} {active : Finset Vertex}
    (geo : Geometry) (hside : geo.side = 2 * (r : ℝ) + 1) (ω : Config)
    (e : Wires (square c r) active ω) {t : ℝ} (ht : 0 ≤ t) (hsmall : t ≤ geo.side / 2)
    (hspan : diameterAtMost t ((endEquiv ω (e, false)).trace ω))
    (he : e ∉ activeWires (square c r) active ω) (axis : Bool) :
    wireCost geo axis ω (trial geo axis ω) e - wireConstant geo axis ω e = 0 := by
  classical
  let a := endEquiv ω (e, false)
  let b := a.other ω
  have hb' : b = endEquiv ω (e, true) := by
    rw [show (e, true) = Exterior.reverseDart (e, false) by rfl, endEquiv_reverse]
  have hnot : ¬(a.dart.tail ∈ square c r ∨ b.dart.tail ∈ square c r) := by
    intro h
    exact he (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [← hb']⟩)
  obtain ⟨ha, hb⟩ := not_or.mp hnot
  have hn : ¬ opposite a b := by
    intro ho
    have hcost := trial_wire_cost_le_diameter geo (normalAxis a.dart.direction) ω e ht hspan
    rw [trial_wire_remainder] at hcost
    change (if a.dart.tail ∈ square c r ∨ b.dart.tail ∈ square c r then _
      else if opposite a b then _ else _) ≤ _ at hcost
    rw [ite_eq_right hnot, ite_eq_left ho, opposite_terminal_gap geo hside a b ha hb ho] at hcost
    have hs : t / geo.side ≤ 1 / 2 := (div_le_iff₀ geo.side_pos).mpr (by linarith)
    have hs' := pow_le_pow_left₀ (div_nonneg ht geo.side_pos.le) hs 2
    linarith only [hcost, hs']
  exact trial_wire_zero_of_nonOpposite_terminal geo axis ω e ha hb hn

/-- Actual initial trial energy, split into active-ended short wires
and the dyadic tail of named physical wire counts. The bin sum can
stop at any scale covering the entire square. -/
theorem energy_start_pointwise {c : Vertex} {r : ℕ} (active : Finset Vertex) (ω : Config)
    (geo : Geometry) (hside : geo.side = 2 * (r : ℝ) + 1)
    (short : ℝ) (hshort : 0 < short) (hsmall : short ≤ geo.side / 2)
    (N : ℕ) (hcap : 3 * geo.side ≤ diameterScale short N) :
    D (inside := square c r) (active := active) geo ω ≤
      2 * ((keys geo (square c r)).card * (spacing geo) ^ 2 +
        ((square c r ∩ active).card : ℝ) *
          (geo.weak * (spacing geo / 2) ^ 2 + 4 * (short / geo.side) ^ 2) +
        ∑ j ∈ Finset.range N, (longWireCount (square c r) active ω (diameterScale short j) : ℝ) *
          dyadicCost geo short j) := by
  classical
  let W := Wires (square c r) active ω
  let diam (e : W) (t : ℝ) := diameterAtMost t ((endEquiv ω (e, false)).trace ω)
  let cost (axis : Bool) (e : W) :=
    wireCost geo axis ω (trial geo axis ω) e - wireConstant geo axis ω e
  let shortCost (e : W) := if e ∈ activeWires (square c r) active ω then (short / geo.side) ^ 2 else 0
  let tailCost (j : ℕ) (e : W) := if ¬ diam e (diameterScale short j) then dyadicCost geo short j else 0
  have hscale (j : ℕ) : 0 ≤ diameterScale short j := by unfold diameterScale; positivity
  have hd (e : W) : diam e (3 * geo.side) := by
    rw [hside]
    exact wire_diameter_cap _ _
  have heach (axis : Bool) (e : W) :
      cost axis e ≤ shortCost e + ∑ j ∈ Finset.range N, tailCost j e := by
    have hn : 0 ≤ ∑ j ∈ Finset.range N, tailCost j e := Finset.sum_nonneg fun j _ => by
      unfold tailCost
      split
      · exact dyadicCost_nonneg _ _ _
      · exact le_rfl
    by_cases htest : diam e short
    · apply le_trans _ (le_add_of_nonneg_right hn)
      unfold shortCost
      split
      · exact trial_wire_cost_le_diameter geo axis ω e hshort.le htest
      · rename_i he
        rw [show cost axis e = 0 from short_trial_zero geo hside ω e hshort.le hsmall htest he axis]
    · have hex : ∃ j, diam e (diameterScale short j) := ⟨N, fun p hp q hq a ha b hb =>
        ((hd e) p hp q hq a ha b hb).trans hcap⟩
      let j := Nat.find hex
      have hj := Nat.find_spec hex
      have hjN : j ≤ N := Nat.find_min' hex (fun p hp q hq a ha b hb =>
        ((hd e) p hp q hq a ha b hb).trans hcap)
      have hj₀ : 0 < j := by
        by_contra! hh
        have he : j = 0 := by omega
        change diam e (diameterScale short j) at hj
        rw [he] at hj
        exact htest (by simpa [diameterScale] using hj)
      have hj' : j - 1 < j := by omega
      have htail : ¬ diam e (diameterScale short (j - 1)) := Nat.find_min hex hj'
      have hs₀ : 0 ≤ shortCost e := by unfold shortCost; split <;> positivity
      have hc1 := trial_wire_cost_le_diameter geo axis ω e (hscale j) hj
      have hc2 := trial_wire_cost_le_diameter geo axis ω e
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) geo.side_pos.le) (hd e)
      rw [mul_div_cancel_right₀ 3 geo.side_pos.ne'] at hc2
      have hmin : cost axis e ≤ dyadicCost geo short (j - 1) := by
        unfold dyadicCost
        rw [show j - 1 + 1 = j by omega]
        exact le_min (by change _ - _ ≤ _; linarith only [hc2]) hc1
      have hkey : tailCost (j - 1) e = dyadicCost geo short (j - 1) := ite_eq_left htail
      rw [← hkey] at hmin
      apply hmin.trans
      have htail₀ (k : ℕ) : 0 ≤ tailCost k e := by
        unfold tailCost
        split
        · exact dyadicCost_nonneg _ _ _
        · exact le_rfl
      have hh : tailCost (j - 1) e ≤ ∑ k ∈ Finset.range N, tailCost k e :=
        Finset.single_le_sum (fun k _ => htail₀ k) (Finset.mem_range.mpr (by omega))
      exact hh.trans (le_add_of_nonneg_left hs₀)
  have hsSum : (∑ e, shortCost e) ≤ 4 * ((square c r ∩ active).card : ℝ) * (short / geo.side) ^ 2 := by
    unfold shortCost
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : (↑((activeWires (square c r) active ω).card) : ℝ) ≤
        4 * ((square c r ∩ active).card : ℝ) := by exact_mod_cast activeWires_card_le (square c r) active ω
    have hf : Finset.univ.filter (fun e => e ∈ activeWires (square c r) active ω) =
        activeWires (square c r) active ω := by ext e; simp
    rw [hf]
    exact mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
  have htSum (j : ℕ) : (∑ e, tailCost j e) =
      (longWireCount (square c r) active ω (diameterScale short j) : ℝ) * dyadicCost geo short j := by
    unfold tailCost longWireCount
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  let B := (keys geo (square c r)).card * spacing geo ^ 2 +
    ((square c r ∩ active).card : ℝ) *
      (geo.weak * (spacing geo / 2) ^ 2 + 4 * (short / geo.side) ^ 2) +
    ∑ j ∈ Finset.range N, (longWireCount (square c r) active ω (diameterScale short j) : ℝ) *
      dyadicCost geo short j
  have haxis (axis : Bool) : subtracted geo axis ω
      (minimizer (inside := square c r) (active := active) geo axis ω) ≤ B := by
    apply (minimizer_le geo axis ω (trial geo axis ω)).trans
    rw [subtracted_eq]
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset W)) (fun e _ => heach axis e)
    rw [Finset.sum_add_distrib, Finset.sum_comm, show (∑ j ∈ Finset.range N, ∑ e, tailCost j e) =
      ∑ j ∈ Finset.range N, (longWireCount (square c r) active ω (diameterScale short j) : ℝ) *
        dyadicCost geo short j from Finset.sum_congr rfl (fun j _ => htSum j)] at hsum
    have hgrid := grid_trial_le (inside := square c r) (active := active) geo axis ω
    have hconn := connection_trial_le (inside := square c r) (active := active) geo axis ω
    dsimp only [B]
    linarith only [hsum, hsSum, hgrid, hconn]
  change D (inside := square c r) (active := active) geo ω ≤ 2 * B
  unfold D
  simpa only [Fintype.sum_bool, two_mul] using add_le_add (haxis true) (haxis false)

private theorem cellCoord_mono (geo : Geometry) (origin : ℤ) :
    Monotone (PhysicalGrid.cellCoord origin geo.mesh) := by
  intro a b h
  by_contra! hn
  have hstep : PhysicalGrid.cellCoord origin geo.mesh b + 1 ≤
      PhysicalGrid.cellCoord origin geo.mesh a := by omega
  have hm := mul_le_mul_of_nonneg_left hstep geo.mesh_pos.le
  have ha := PhysicalGrid.cellCoord_interval geo.mesh_pos origin a
  have hb := PhysicalGrid.cellCoord_interval geo.mesh_pos origin b
  linarith only [hm, ha.1, hb.2, h]

/-- The scaled-position trial on the whole square spends bounded
coarse energy. A partial boundary cell costs at most one extra column
on each side. -/
theorem coarse_square_budget (c : Vertex) (r : ℕ) (geo : Geometry)
    (hside : geo.side = 2 * (r : ℝ) + 1) (hmesh : (geo.mesh : ℝ) ≤ geo.side) :
    ((keys geo (square c r)).card : ℝ) * (spacing geo) ^ 2 ≤ 36 := by
  let J (origin center : ℤ) := Finset.Icc (PhysicalGrid.cellCoord origin geo.mesh (center - r))
    (PhysicalGrid.cellCoord origin geo.mesh (center + r))
  have hj (origin center : ℤ) : ((J origin center).card : ℝ) * spacing geo ≤ 3 := by
    let lo := PhysicalGrid.cellCoord origin geo.mesh (center - r)
    let hi := PhysicalGrid.cellCoord origin geo.mesh (center + r)
    have hle : lo ≤ hi := cellCoord_mono geo origin (by omega)
    have ha := PhysicalGrid.cellCoord_interval geo.mesh_pos origin (center - r)
    have hb := PhysicalGrid.cellCoord_interval geo.mesh_pos origin (center + r)
    have hspan : geo.mesh * (hi + 1 - lo) ≤ 2 * (r : ℤ) + 2 * geo.mesh := by
      dsimp only [lo, hi]
      nlinarith only [ha.2, hb.1]
    have hspan' : ((geo.mesh : ℝ) * ((hi : ℝ) + 1 - lo)) ≤ 2 * (r : ℝ) + 2 * (geo.mesh : ℝ) := by
      exact_mod_cast hspan
    have hcard : ((J origin center).card : ℝ) = (hi : ℝ) + 1 - lo := by
      exact_mod_cast (Int.card_Icc_of_le (a := lo) (b := hi) (by omega))
    rw [hcard, spacing, ← mul_div_assoc]
    apply (div_le_iff₀ geo.side_pos).mpr
    nlinarith only [hspan', hmesh, hside]
  have hsub : cells geo (square c r) ⊆ J geo.origin.1 c.1 ×ˢ J geo.origin.2 c.2 := by
    intro z hz
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨h₁, h₂, h₃, h₄⟩ := (mem_square c v r).mp hv
    exact Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨cellCoord_mono geo _ h₁, cellCoord_mono geo _ h₂⟩,
        Finset.mem_Icc.mpr ⟨cellCoord_mono geo _ h₃, cellCoord_mono geo _ h₄⟩⟩
  have hcard : (keys geo (square c r)).card ≤
      4 * ((J geo.origin.1 c.1).card * (J geo.origin.2 c.2).card) := by
    calc
      _ ≤ ∑ v ∈ cells geo (square c r), (incidentKeys v).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ cells geo (square c r), 4 := Finset.sum_le_sum fun v _ => by
        unfold incidentKeys
        calc
          _ ≤ 1 + ({(v, true), ((v.1 - 1, v.2), false), ((v.1, v.2 - 1), true)} :
            Finset PhysicalGrid.Key).card := by
            have hh := Finset.card_insert_le (v, false)
              ({(v, true), ((v.1 - 1, v.2), false), ((v.1, v.2 - 1), true)} : Finset PhysicalGrid.Key)
            omega
          _ ≤ 1 + (1 + ({((v.1 - 1, v.2), false), ((v.1, v.2 - 1), true)} :
            Finset PhysicalGrid.Key).card) := by
            have hh := Finset.card_insert_le (v, true)
              ({((v.1 - 1, v.2), false), ((v.1, v.2 - 1), true)} : Finset PhysicalGrid.Key)
            omega
          _ ≤ 4 := by
            have h := Finset.card_insert_le ((v.1 - 1, v.2), false)
              ({((v.1, v.2 - 1), true)} : Finset PhysicalGrid.Key)
            simp only [Finset.card_singleton] at h
            omega
      _ ≤ _ := by
        simp only [Finset.sum_const, nsmul_eq_mul, Nat.mul_comm 4]
        rw [← Finset.card_product]
        exact Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
  have hcard' : ((keys geo (square c r)).card : ℝ) ≤
      4 * (((J geo.origin.1 c.1).card : ℝ) * ((J geo.origin.2 c.2).card : ℝ)) := by exact_mod_cast hcard
  have hm := mul_le_mul (hj geo.origin.1 c.1) (hj geo.origin.2 c.2)
    (mul_nonneg (Nat.cast_nonneg _) (spacing_nonneg geo)) (by norm_num : (0 : ℝ) ≤ 3)
  nlinarith only [mul_le_mul_of_nonneg_right hcard' (sq_nonneg (spacing geo)), hm]

end Lorentz.Network.PhysicalEnergy
