module

public import Lorentz.NetworkPhysicalGrid
public import Lorentz.NetworkPhysicalCircuit
public import Lorentz.Transport

@[expose] public section

namespace Lorentz.Network.PhysicalEnergy

open Lorentz.Exposure ExposedWire

structure Geometry where
  origin : Vertex
  mesh : ℤ
  side : ℝ
  weak : ℝ
  mesh_pos : 0 < mesh
  side_pos : 0 < side
  weak_nonneg : 0 ≤ weak

abbrev LabelVertex (inside active : Finset Vertex) := ExposedVertex inside active ⊕ Vertex

abbrev Active (inside active : Finset Vertex) := {v : Vertex // v ∈ inside ∩ active}

noncomputable def coordinate (axis : Bool) (p : Point) : ℝ := if axis then p.2 else p.1

noncomputable def position (geo : Geometry) (axis : Bool) (v : Vertex) : ℝ :=
  coordinate axis v.toPoint / geo.side

/-- A cut lies at the midpoint of each crossing bond. -/
noncomputable def terminalPosition (geo : Geometry) (axis : Bool)
    (a : WireEnd inside active) : ℝ := coordinate axis (a.dart.point (1 / 2)) / geo.side

def cells (geo : Geometry) (inside : Finset Vertex) : Finset Vertex :=
  inside.image (PhysicalGrid.cellOf geo.origin geo.mesh)

def incidentKeys (c : Vertex) : Finset PhysicalGrid.Key :=
  {(c, false), (c, true), ((c.1 - 1, c.2), false), ((c.1, c.2 - 1), true)}

def keys (geo : Geometry) (inside : Finset Vertex) : Finset PhysicalGrid.Key :=
  (cells geo inside).biUnion incidentKeys

abbrev GridWire (geo : Geometry) (inside : Finset Vertex) :=
  {k : PhysicalGrid.Key // k ∈ keys geo inside}

def mapEndpoint (f : V → W) : Endpoint V → Endpoint W
  | .free v => .free (f v)
  | .fixed g => .fixed g

def mapWire (f : V → W) (e : Wire V) : Wire W :=
  ⟨mapEndpoint f e.tail, mapEndpoint f e.head, e.weight, e.weight_nonneg⟩

theorem mapWire_step (f : V → W) (e : Wire V) (u : W → ℝ) :
    (mapWire f e).step u = e.step (u ∘ f) := by
  rcases e with ⟨a, b, w, hw⟩
  cases a <;> cases b <;> rfl

variable {inside active : Finset Vertex}

noncomputable def grid (geo : Geometry) (axis : Bool) :
    Graph (LabelVertex inside active) (GridWire geo inside) :=
  fun k => mapWire Sum.inr (PhysicalGrid.coarseWire (cells geo inside) axis
    (position geo axis geo.origin) ((geo.mesh : ℝ) / geo.side) k.val)

noncomputable def connection (geo : Geometry) :
    Graph (LabelVertex inside active) (Active inside active) :=
  fun a => ⟨.free (.inl (.inl a)), .free (.inr (PhysicalGrid.cellOf geo.origin geo.mesh a.val)),
    geo.weak, geo.weak_nonneg⟩

noncomputable def penalty (geo : Geometry) (axis : Bool) :
    ExposedVertex inside active → Wire (LabelVertex inside active)
  | .inl _ => ⟨.fixed 0, .fixed 0, 0, le_rfl⟩
  | .inr a => ⟨.free (.inl (.inr a)), .fixed (terminalPosition geo axis a.val), 2, by norm_num⟩

noncomputable def tailVertex (ω : Config) (e : Wires inside active ω) : ExposedVertex inside active :=
  (exterior ω).tail e

noncomputable def headVertex (ω : Config) (e : Wires inside active ω) : ExposedVertex inside active :=
  (exterior ω).head e

/-- One ordinary wire with its two endpoint penalties, padded by zero
at each active end. Each physical boundary leaf is incident to one wire. -/
noncomputable def ordinaryBlock (geo : Geometry) (axis : Bool) (ω : Config) :
    Graph (LabelVertex inside active) (Wires inside active ω × Fin 3) :=
  fun (e, i) => if i = 0 then Wire.unit (.inl (tailVertex ω e)) (.inl (headVertex ω e))
    else if i = 1 then penalty geo axis (tailVertex ω e) else penalty geo axis (headVertex ω e)

abbrev WireIndex (geo : Geometry) (inside active : Finset Vertex) (ω : Config) :=
  ((Wires inside active ω × Fin 3) ⊕ GridWire geo inside) ⊕ Active inside active

noncomputable def graph (geo : Geometry) (axis : Bool) (ω : Config) :
    Graph (LabelVertex inside active) (WireIndex geo inside active ω) :=
  ((ordinaryBlock geo axis ω).join (grid geo axis)).join (connection geo)

noncomputable def penaltyCost (geo : Geometry) (axis : Bool) (u : LabelVertex inside active → ℝ)
    (v : ExposedVertex inside active) : ℝ :=
  match v with
  | .inl _ => 0
  | .inr a => 2 * (u (.inl (.inr a)) - terminalPosition geo axis a.val) ^ 2

theorem penaltyCost_nonneg (geo : Geometry) (axis : Bool) (u : LabelVertex inside active → ℝ)
    (v : ExposedVertex inside active) : 0 ≤ penaltyCost geo axis u v := by
  cases v <;> simp [penaltyCost, sq_nonneg]

noncomputable def wireCost (geo : Geometry) (axis : Bool) (ω : Config)
    (u : LabelVertex inside active → ℝ) (e : Wires inside active ω) : ℝ :=
  (u (.inl (tailVertex ω e)) - u (.inl (headVertex ω e))) ^ 2 +
    penaltyCost geo axis u (tailVertex ω e) + penaltyCost geo axis u (headVertex ω e)

theorem energy_eq_wireCost (geo : Geometry) (axis : Bool) (ω : Config)
    (u : LabelVertex inside active → ℝ) :
    energy (graph geo axis ω) u = (∑ e, wireCost geo axis ω u e) +
      energy (grid geo axis) u + energy (connection geo) u := by
  rw [graph, energy_join, energy_join]
  congr 2
  unfold energy
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro e _
  simp only [Fin.sum_univ_three, ordinaryBlock]
  norm_num
  have h (v : ExposedVertex inside active) :
      (penalty geo axis v).weight * (penalty geo axis v).step u ^ 2 = penaltyCost geo axis u v := by
    cases v <;> simp [penalty, penaltyCost, Wire.step, Endpoint.label]
  rw [h, h]
  simp [Wire.unit, Wire.step, Endpoint.label, wireCost]

/-- The terminal side is its inward lattice direction. The opposite
pairs retain the full energy of their isolated wire. -/
def opposite (a b : WireEnd inside active) : Prop :=
  a.dart.direction.opposite = b.dart.direction

instance (a b : WireEnd inside active) : Decidable (opposite a b) :=
  inferInstanceAs (Decidable (a.dart.direction.opposite = b.dart.direction))

noncomputable def isolatedConstant (geo : Geometry) (axis : Bool)
    (v w : ExposedVertex inside active) : ℝ :=
  match v, w with
  | .inr a, .inr b => if opposite a.val b.val then 0
      else (terminalPosition geo axis a.val - terminalPosition geo axis b.val) ^ 2 / 2
  | _, _ => 0

noncomputable def wireConstant (geo : Geometry) (axis : Bool) (ω : Config)
    (e : Wires inside active ω) : ℝ :=
  isolatedConstant geo axis (tailVertex ω e) (headVertex ω e)

theorem isolatedConstant_nonneg (geo : Geometry) (axis : Bool)
    (a b : ExposedVertex inside active) : 0 ≤ isolatedConstant geo axis a b := by
  cases a <;> cases b <;> simp only [isolatedConstant]
  all_goals first | exact le_rfl | split <;> positivity

theorem wire_remainder_nonneg (geo : Geometry) (axis : Bool) (ω : Config)
    (u : LabelVertex inside active → ℝ) (e : Wires inside active ω) :
    0 ≤ wireCost geo axis ω u e - wireConstant geo axis ω e := by
  unfold wireCost wireConstant
  generalize tailVertex ω e = a
  generalize headVertex ω e = b
  have ha := penaltyCost_nonneg geo axis u a
  have hb := penaltyCost_nonneg geo axis u b
  have hn := sq_nonneg (u (.inl a) - u (.inl b))
  cases a <;> cases b <;> simp only [isolatedConstant]
  all_goals try linarith only [ha, hb, hn]
  rename_i a b
  split
  · linarith only [ha, hb, sq_nonneg (u (.inl (.inr a)) - u (.inl (.inr b)))]
  · exact sub_nonneg.mpr (Lorentz.Transport.isolatedTerminalPair_energy_ge
      (u (.inl (.inr a))) (u (.inl (.inr b)))
      (terminalPosition geo axis a.val) (terminalPosition geo axis b.val))

noncomputable def subtracted (geo : Geometry) (axis : Bool) (ω : Config)
    (u : LabelVertex inside active → ℝ) : ℝ :=
  energy (graph geo axis ω) u - ∑ e : Wires inside active ω, wireConstant geo axis ω e

theorem subtracted_eq (geo : Geometry) (axis : Bool) (ω : Config)
    (u : LabelVertex inside active → ℝ) :
    subtracted geo axis ω u = (∑ e, (wireCost geo axis ω u e - wireConstant geo axis ω e)) +
      energy (grid geo axis) u + energy (connection geo) u := by
  rw [subtracted, energy_eq_wireCost, Finset.sum_sub_distrib]
  ring

theorem subtracted_nonneg (geo : Geometry) (axis : Bool) (ω : Config)
    (u : LabelVertex inside active → ℝ) : 0 ≤ subtracted geo axis ω u := by
  rw [subtracted_eq]
  exact add_nonneg (add_nonneg (Finset.sum_nonneg fun e _ => wire_remainder_nonneg geo axis ω u e)
    (energy_nonneg _ _)) (energy_nonneg _ _)

noncomputable def minimizer (geo : Geometry) (axis : Bool) (ω : Config) :
    LabelVertex inside active → ℝ := (exists_harmonic (graph geo axis ω)).choose

theorem minimizer_harmonic (geo : Geometry) (axis : Bool) (ω : Config) :
    IsHarmonic (graph (inside := inside) (active := active) geo axis ω) (minimizer geo axis ω) :=
  (exists_harmonic (graph geo axis ω)).choose_spec

theorem minimizer_le (geo : Geometry) (axis : Bool) (ω : Config)
    (u : LabelVertex inside active → ℝ) :
    subtracted (inside := inside) (active := active) geo axis ω (minimizer geo axis ω) ≤ subtracted geo axis ω u := by
  have h := energy_sub_minimum _ (minimizer_harmonic (inside := inside) (active := active) geo axis ω) u
  have h₀ : 0 ≤ variationEnergy (graph geo axis ω) (fun x => u x - minimizer geo axis ω x) :=
    variationEnergy_nonneg _ _
  unfold subtracted
  linarith only [h, h₀]

/-- The two-coordinate subtracted energy and its positive offset. -/
noncomputable def D (geo : Geometry) (ω : Config) : ℝ :=
  ∑ axis : Bool, subtracted (inside := inside) (active := active) geo axis ω (minimizer geo axis ω)

noncomputable def F (geo : Geometry) (ω : Config) : ℝ :=
  1 + D (inside := inside) (active := active) geo ω

theorem D_nonneg (geo : Geometry) (ω : Config) : 0 ≤ D (inside := inside) (active := active) geo ω :=
  Finset.sum_nonneg fun axis _ => subtracted_nonneg (inside := inside) (active := active) geo axis ω _

theorem one_le_F (geo : Geometry) (ω : Config) : 1 ≤ F (inside := inside) (active := active) geo ω :=
  le_add_of_nonneg_right (D_nonneg geo ω)

noncomputable def stepSq (ω : Config) (u : LabelVertex inside active → ℝ)
    (e : Wires inside active ω) : ℝ :=
  (u (.inl (tailVertex ω e)) - u (.inl (headVertex ω e))) ^ 2

/-- Ordinary star at an active head, with loops counted twice. -/
noncomputable def activeStar (ω : Config) (u : LabelVertex inside active → ℝ)
    (a : Active inside active) : ℝ :=
  ∑ e, ((if tailVertex ω e = .inl a then stepSq ω u e else 0) +
        (if headVertex ω e = .inl a then stepSq ω u e else 0))

private theorem sum_active_end (v : ExposedVertex inside active) (q : ℝ) :
    (∑ a : Active inside active, if v = .inl a then q else 0) =
      if v.isLeft then q else 0 := by
  cases v with
  | inl a => simp [Sum.inl.injEq]
  | inr a => simp

theorem activeStars_le_subtracted (geo : Geometry) (axis : Bool) (ω : Config)
    (u : LabelVertex inside active → ℝ) :
    (∑ a, activeStar ω u a) ≤ 2 * subtracted geo axis ω u := by
  unfold activeStar
  rw [Finset.sum_comm, subtracted_eq]
  calc
    _ ≤ 2 * ∑ e, (wireCost geo axis ω u e - wireConstant geo axis ω e) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro e _
      rw [Finset.sum_add_distrib, sum_active_end, sum_active_end]
      have h := wire_remainder_nonneg geo axis ω u e
      unfold wireCost wireConstant stepSq at *
      generalize tailVertex ω e = a at *
      generalize headVertex ω e = b at *
      have ha := penaltyCost_nonneg geo axis u a
      have hb := penaltyCost_nonneg geo axis u b
      have hn := sq_nonneg (u (.inl a) - u (.inl b))
      cases a <;> cases b <;> simp only [Sum.isLeft, Bool.false_eq_true, ite_true, ite_false, isolatedConstant, sub_zero] at * <;>
        linarith
    _ ≤ _ := by
      linarith only [energy_nonneg (grid geo axis) u, energy_nonneg (connection geo) u]

noncomputable def H (geo : Geometry) (ω : Config) (a : Active inside active) : ℝ :=
  ∑ axis : Bool, activeStar ω (minimizer geo axis ω) a

theorem sum_H_le_two_D (geo : Geometry) (ω : Config) :
    (∑ a : Active inside active, H geo ω a) ≤ 2 * D (inside := inside) (active := active) geo ω := by
  unfold H D
  rw [Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_le_sum fun axis _ => activeStars_le_subtracted geo axis ω _

noncomputable def midpointLabel (geo : Geometry) (axis : Bool) (z : Vertex) : ℝ :=
  PhysicalGrid.center axis (position geo axis geo.origin) ((geo.mesh : ℝ) / geo.side) z

/-- Scaled positions on active and coarse vertices. Each isolated
terminal pair is already minimized before evaluating the trial energy. -/
noncomputable def trial (geo : Geometry) (axis : Bool) (ω : Config) :
    LabelVertex inside active → ℝ
  | .inl (.inl a) => position geo axis a.val
  | .inl (.inr a) =>
    let b := a.val.other ω
    let g := terminalPosition geo axis a.val
    if b.dart.tail ∈ inside then g else (3 * g + terminalPosition geo axis b) / 4
  | .inr z => midpointLabel geo axis z

noncomputable def prescribedEnd (geo : Geometry) (axis : Bool) (a : WireEnd inside active) : ℝ :=
  if a.dart.tail ∈ inside then position geo axis a.dart.tail else terminalPosition geo axis a

theorem trial_active_end (geo : Geometry) (axis : Bool) (ω : Config)
    (a : WireEnd inside active) (h : a.dart.tail ∈ inside) :
    trial geo axis ω (.inl (endVertex a)) = prescribedEnd geo axis a := by
  simp only [endVertex, dite_eq_left h, trial, prescribedEnd, ite_eq_left h]
  rfl

theorem trial_terminal_mixed (geo : Geometry) (axis : Bool) (ω : Config)
    (a : WireEnd inside active) (ha : a.dart.tail ∉ inside) (hb : (a.other ω).dart.tail ∈ inside) :
    trial geo axis ω (.inl (endVertex a)) = prescribedEnd geo axis a := by
  simp [endVertex, ha, trial, hb, prescribedEnd]

theorem trial_terminal_pair (geo : Geometry) (axis : Bool) (ω : Config)
    (a : WireEnd inside active) (ha : a.dart.tail ∉ inside) (hb : (a.other ω).dart.tail ∉ inside) :
    trial geo axis ω (.inl (endVertex a)) =
      (3 * terminalPosition geo axis a + terminalPosition geo axis (a.other ω)) / 4 := by
  simp [endVertex, ha, trial, hb]

theorem penaltyCost_trial_mixed (geo : Geometry) (axis : Bool) (ω : Config)
    (a : WireEnd inside active) (h : a.dart.tail ∈ inside ∨ (a.other ω).dart.tail ∈ inside) :
    penaltyCost geo axis (trial geo axis ω) (endVertex a) = 0 := by
  by_cases ha : a.dart.tail ∈ inside
  · simp [endVertex, ha, penaltyCost]
  · have hb := h.resolve_left ha
    simp [endVertex, ha, penaltyCost, trial, hb]

/-- The complete squaring cost of a wire after the initial trial.
Non-opposite isolated terminal pairs vanish from the subtracted energy. -/
theorem trial_wire_remainder (geo : Geometry) (axis : Bool) (ω : Config)
    (e : Wires inside active ω) :
    let a := endEquiv ω (e, false)
    let b := a.other ω
    wireCost geo axis ω (trial geo axis ω) e - wireConstant geo axis ω e =
      if a.dart.tail ∈ inside ∨ b.dart.tail ∈ inside then
        (prescribedEnd geo axis a - prescribedEnd geo axis b) ^ 2
      else if opposite a b then (terminalPosition geo axis a - terminalPosition geo axis b) ^ 2 / 2
      else 0 := by
  let a := endEquiv ω (e, false)
  let b := a.other ω
  have hb : b.other ω = a := WireEnd.other_other a ω
  have hat : tailVertex ω e = endVertex a := rfl
  have hbt : headVertex ω e = endVertex b := by
    change endVertex (endEquiv ω (e, true)) = endVertex b
    rw [show (e, true) = Exterior.reverseDart (e, false) by rfl, endEquiv_reverse]
  change _ = if a.dart.tail ∈ inside ∨ b.dart.tail ∈ inside then
    (prescribedEnd geo axis a - prescribedEnd geo axis b) ^ 2
    else if opposite a b then (terminalPosition geo axis a - terminalPosition geo axis b) ^ 2 / 2 else 0
  rw [wireCost, wireConstant, hat, hbt]
  by_cases h₁ : a.dart.tail ∈ inside ∨ b.dart.tail ∈ inside
  · have h₂ : b.dart.tail ∈ inside ∨ (b.other ω).dart.tail ∈ inside := by
      rw [hb]
      exact h₁.symm
    rw [ite_eq_left h₁, penaltyCost_trial_mixed geo axis ω a h₁, penaltyCost_trial_mixed geo axis ω b h₂]
    have hv (d : WireEnd inside active) (h : d.dart.tail ∈ inside ∨ (d.other ω).dart.tail ∈ inside) :
        trial geo axis ω (.inl (endVertex d)) = prescribedEnd geo axis d := by
      by_cases hd : d.dart.tail ∈ inside
      · exact trial_active_end geo axis ω d hd
      · exact trial_terminal_mixed geo axis ω d hd (h.resolve_left hd)
    rw [hv a h₁, hv b h₂]
    rcases h₁ with ha | hbb
    · simp [endVertex, ha, isolatedConstant]
    · by_cases ha : a.dart.tail ∈ inside <;> simp [endVertex, ha, hbb, isolatedConstant]
  · obtain ⟨ha, hc⟩ := not_or.mp h₁
    have he : (b.other ω).dart.tail ∉ inside := hb.symm ▸ ha
    have huu := trial_terminal_pair geo axis ω a ha hc
    have hvv := trial_terminal_pair geo axis ω b hc he
    change trial geo axis ω (.inl (endVertex a)) = _ at huu
    change trial geo axis ω (.inl (endVertex b)) = _ at hvv
    rw [hb] at hvv
    have hp (d : WireEnd inside active) (hd : d.dart.tail ∉ inside) :
        penaltyCost geo axis (trial geo axis ω) (endVertex d) =
          2 * (trial geo axis ω (.inl (endVertex d)) - terminalPosition geo axis d) ^ 2 := by
      simp [endVertex, hd, penaltyCost]
    rw [ite_eq_right h₁, hp a ha, hp b hc, huu, hvv]
    change _ + _ + _ - isolatedConstant geo axis (endVertex a) (endVertex b) = _
    simp only [endVertex, dite_eq_right ha, dite_eq_right hc, isolatedConstant]
    by_cases ho : opposite a b <;> simp only [ho, ite_true, ite_false] <;> ring

end Lorentz.Network.PhysicalEnergy
