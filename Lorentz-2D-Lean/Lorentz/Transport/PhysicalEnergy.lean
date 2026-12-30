module

public import Lorentz.NetworkEnergyEndpoints
public import Lorentz.NetworkVoltage

@[expose] public section

namespace Lorentz.Transport

open Network Network.PhysicalEnergy Lorentz.Exposure ExposedWire

variable {inside active : Finset Vertex}

/-- The value pinned at the midpoint of a cut bond, in a single coordinate. -/
noncomputable def resamplingBoundaryLabel (geo : Geometry) (axis : Bool) (d : Dart) : ℝ :=
  coordinate axis (d.point (1 / 2)) / geo.side

noncomputable def physicalResamplingCoarse (geo : Geometry) (axis : Bool) :
    Graph Vertex (GridWire geo inside) :=
  fun k => PhysicalGrid.coarseWire (cells geo inside) axis
    (position geo axis geo.origin) ((geo.mesh : ℝ) / geo.side) k.val

/-- The common reduced graph using the very same coarse grid and weak
connection conductance as the physical energy. -/
noncomputable def physicalResamplingGraph (geo : Geometry) (axis : Bool) (ω : Config) :=
  (fullResamplingBase (physicalResamplingCoarse (inside := inside) geo axis)
    (fun v : inside => PhysicalGrid.cellOf geo.origin geo.mesh v.val) geo.weak geo.weak_nonneg).join
    (fun k : reducedResamplingKeys inside active ω =>
      reducedResamplingWire inside (resamplingBoundaryLabel geo axis) k.val)

def resamplingActivePoint (a : Active inside active) : inside :=
  ⟨a.val, (Finset.mem_inter.mp a.property).1⟩

/-- The physical labels complete a common label by analytically minimizing
at the terminal leaves. Dummy vertices have no physical counterpart. -/
noncomputable def completePhysicalLabel (geo : Geometry) (axis : Bool) (ω : Config)
    (u : Vertex ⊕ inside → ℝ) : LabelVertex inside active → ℝ
  | .inr z => u (.inl z)
  | .inl (.inl a) => u (.inr (resamplingActivePoint a))
  | .inl (.inr a) =>
    let b := a.val.other ω
    let g := resamplingBoundaryLabel geo axis a.val.dart
    if hb : b.dart.tail ∈ inside then (u (.inr ⟨b.dart.tail, hb⟩) + 2 * g) / 3
    else (3 * g + resamplingBoundaryLabel geo axis b.dart) / 4

/-- Restriction to the common graph, with zero-cost connections at dummy sites. -/
noncomputable def commonPhysicalLabel (geo : Geometry) (u : LabelVertex inside active → ℝ) :
    Vertex ⊕ inside → ℝ
  | .inl z => u (.inr z)
  | .inr a => if ha : a.val ∈ active then u (.inl (.inl ⟨a.val,
        Finset.mem_inter.mpr ⟨a.property, ha⟩⟩))
      else u (.inr (PhysicalGrid.cellOf geo.origin geo.mesh a.val))

private theorem reducedEndpoint_commonPhysicalLabel (geo : Geometry) (axis : Bool)
    (u : LabelVertex inside active → ℝ) (a : WireEnd inside active) :
    (reducedEndpoint (G := Vertex) inside (resamplingBoundaryLabel geo axis) a.dart).label
        (commonPhysicalLabel geo u) =
      if a.dart.tail ∈ inside then u (.inl (endVertex a)) else terminalPosition geo axis a := by
  by_cases ha : a.dart.tail ∈ inside
  · have hs : a.dart.tail ∈ active := by
      by_contra hn
      exact a.atStop (Finset.mem_sdiff.mpr ⟨ha, hn⟩)
    simp [reducedEndpoint, ha, hs, commonPhysicalLabel, Endpoint.label, endVertex, activeLocation]
  · simp [reducedEndpoint, ha, Endpoint.label, terminalPosition, resamplingBoundaryLabel]

private theorem completePhysicalLabel_end (geo : Geometry) (axis : Bool) (ω : Config)
    (u : Vertex ⊕ inside → ℝ) (a : WireEnd inside active) :
    completePhysicalLabel geo axis ω u (.inl (endVertex a)) =
      if ha : a.dart.tail ∈ inside then u (.inr ⟨a.dart.tail, ha⟩)
      else if hb : (a.other ω).dart.tail ∈ inside then
        (u (.inr ⟨(a.other ω).dart.tail, hb⟩) + 2 * terminalPosition geo axis a) / 3
      else (3 * terminalPosition geo axis a + terminalPosition geo axis (a.other ω)) / 4 := by
  by_cases ha : a.dart.tail ∈ inside
  · simp [endVertex, ha, completePhysicalLabel, resamplingActivePoint, activeLocation]
  · simp [endVertex, ha, completePhysicalLabel, terminalPosition, resamplingBoundaryLabel]

theorem physical_wireEnds (ω : Config) (e : Wires inside active ω) :
    tailVertex ω e = endVertex (endEquiv ω (e, false)) ∧
      headVertex ω e = endVertex ((endEquiv ω (e, false)).other ω) := by
  refine ⟨rfl, ?_⟩
  change endVertex (endEquiv ω (e, true)) = _
  rw [show (e, true) = Exterior.reverseDart (e, false) by rfl, endEquiv_reverse]

noncomputable def terminalPairBase (geo : Geometry) (axis : Bool)
    (a b : WireEnd inside active) : ℝ :=
  if a.dart.tail ∉ inside ∧ b.dart.tail ∉ inside then
    (terminalPosition geo axis a - terminalPosition geo axis b) ^ 2 / 2
  else 0

noncomputable def resamplingWireEnergy (geo : Geometry) (axis : Bool)
    (a b : WireEnd inside active) (u : Vertex ⊕ inside → ℝ) : ℝ :=
  reducedWireWeight inside a.dart b.dart *
    ((reducedEndpoint inside (resamplingBoundaryLabel geo axis) a.dart).label u -
      (reducedEndpoint inside (resamplingBoundaryLabel geo axis) b.dart).label u) ^ 2

/-- Every completed soft terminal is at its minimizing label. The isolated
pair constant is exactly the squared pin drop divided by two. -/
theorem completedPhysical_wireCost (geo : Geometry) (axis : Bool) (ω : Config)
    (u : Vertex ⊕ inside → ℝ) (e : Wires inside active ω) :
    let a := endEquiv ω (e, false)
    let b := a.other ω
    wireCost geo axis ω (completePhysicalLabel geo axis ω u) e =
      resamplingWireEnergy geo axis a b u + terminalPairBase geo axis a b := by
  let a := endEquiv ω (e, false)
  let b := a.other ω
  have hb : b.other ω = a := WireEnd.other_other a ω
  rw [wireCost, (physical_wireEnds ω e).1, (physical_wireEnds ω e).2]
  change _ = resamplingWireEnergy geo axis a b u + terminalPairBase geo axis a b
  have hpen (d : WireEnd inside active) :
      penaltyCost geo axis (completePhysicalLabel geo axis ω (active := active) u) (endVertex d) =
        if d.dart.tail ∈ inside then 0 else
          2 * (completePhysicalLabel geo axis ω u (.inl (endVertex d)) - terminalPosition geo axis d) ^ 2 := by
    by_cases hd : d.dart.tail ∈ inside <;> simp [endVertex, hd, penaltyCost]
  rw [hpen a, hpen b, completePhysicalLabel_end geo axis ω u a,
    completePhysicalLabel_end geo axis ω u b, hb]
  by_cases ha : a.dart.tail ∈ inside <;> by_cases hc : b.dart.tail ∈ inside <;>
    simp [ha, hc, b, resamplingWireEnergy, terminalPairBase, reducedWireWeight,
      reducedEndpoint, Endpoint.label, terminalPosition, resamplingBoundaryLabel] <;> ring

/-- Any physical labels dominate their reduced wire cost plus the isolated
pair constant. This is termwise and includes all four endpoint patterns. -/
theorem physical_wireCost_ge_reduced (geo : Geometry) (axis : Bool) (ω : Config)
    (u : LabelVertex inside active → ℝ) (e : Wires inside active ω) :
    let a := endEquiv ω (e, false)
    let b := a.other ω
    resamplingWireEnergy geo axis a b (commonPhysicalLabel geo u) + terminalPairBase geo axis a b ≤
      wireCost geo axis ω u e := by
  let a := endEquiv ω (e, false)
  let b := a.other ω
  change resamplingWireEnergy geo axis a b (commonPhysicalLabel geo u) + terminalPairBase geo axis a b ≤ _
  rw [wireCost, (physical_wireEnds ω e).1, (physical_wireEnds ω e).2]
  change _ ≤ (u (.inl (endVertex a)) - u (.inl (endVertex b))) ^ 2 + _ + _
  unfold resamplingWireEnergy
  rw [reducedEndpoint_commonPhysicalLabel, reducedEndpoint_commonPhysicalLabel]
  have hpen (d : WireEnd inside active) :
      penaltyCost geo axis u (endVertex d) = if d.dart.tail ∈ inside then 0 else
        2 * (u (.inl (endVertex d)) - terminalPosition geo axis d) ^ 2 := by
    by_cases hd : d.dart.tail ∈ inside <;> simp [endVertex, hd, penaltyCost]
  rw [hpen a, hpen b]
  by_cases ha : a.dart.tail ∈ inside <;> by_cases hc : b.dart.tail ∈ inside <;>
    simp [ha, hc, terminalPairBase, reducedWireWeight]
  · nlinarith [sq_nonneg (u (.inl (endVertex b)) -
      (u (.inl (endVertex a)) + 2 * terminalPosition geo axis b) / 3)]
  · nlinarith [sq_nonneg (u (.inl (endVertex a)) -
      (u (.inl (endVertex b)) + 2 * terminalPosition geo axis a) / 3)]
  · linarith only [isolatedTerminalPair_energy_ge (u (.inl (endVertex a)))
      (u (.inl (endVertex b))) (terminalPosition geo axis a) (terminalPosition geo axis b)]


private def resamplingActiveEquiv (inside active : Finset Vertex) :
    Active inside active ≃ reducedActiveSites inside active where
  toFun a := ⟨resamplingActivePoint a, by simp [reducedActiveSites, resamplingActivePoint,
    (Finset.mem_inter.mp a.property).2]⟩
  invFun a := ⟨a.val.val, Finset.mem_inter.mpr ⟨a.val.property,
    (Finset.mem_filter.mp a.property).2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def dummyConnectionCost (geo : Geometry) (active : Finset Vertex)
    (u : Vertex ⊕ inside → ℝ) : ℝ :=
  ∑ a ∈ Finset.univ.filter (fun a : inside => a.val ∉ active),
    geo.weak * (u (.inr a) - u (.inl (PhysicalGrid.cellOf geo.origin geo.mesh a.val))) ^ 2

private theorem dummyConnectionCost_nonneg (geo : Geometry) (active : Finset Vertex)
    (u : Vertex ⊕ inside → ℝ) : 0 ≤ dummyConnectionCost geo active u :=
  Finset.sum_nonneg fun _ _ => mul_nonneg geo.weak_nonneg (sq_nonneg _)

private theorem dummyConnectionCost_common (geo : Geometry) (u : LabelVertex inside active → ℝ) :
    dummyConnectionCost geo active (commonPhysicalLabel geo u) = 0 := by
  apply Finset.sum_eq_zero
  intro a ha
  have hn := (Finset.mem_filter.mp ha).2
  simp [commonPhysicalLabel, hn]

private theorem physicalConnection_energy (geo : Geometry) (u : LabelVertex inside active → ℝ)
    (v : Vertex ⊕ inside → ℝ)
    (hv : ∀ a : Active inside active, u (.inl (.inl a)) = v (.inr (resamplingActivePoint a)))
    (hg : ∀ z, u (.inr z) = v (.inl z)) :
    energy (connection geo) u = ∑ a ∈ reducedActiveSites inside active,
      geo.weak * (v (.inr a) - v (.inl (PhysicalGrid.cellOf geo.origin geo.mesh a.val))) ^ 2 := by
  unfold energy
  rw [Finset.sum_subtype (reducedActiveSites inside active) (fun _ => Iff.rfl)]
  apply Fintype.sum_equiv (resamplingActiveEquiv inside active)
  intro a
  simp only [connection, Wire.step, Endpoint.label, hv, hg]
  rfl

private theorem physicalBase_energy (geo : Geometry) (axis : Bool)
    (u : LabelVertex inside active → ℝ) (v : Vertex ⊕ inside → ℝ)
    (hv : ∀ a : Active inside active, u (.inl (.inl a)) = v (.inr (resamplingActivePoint a)))
    (hg : ∀ z, u (.inr z) = v (.inl z)) :
    energy (fullResamplingBase (physicalResamplingCoarse (inside := inside) geo axis)
      (fun a : inside => PhysicalGrid.cellOf geo.origin geo.mesh a.val) geo.weak geo.weak_nonneg) v =
      energy (grid geo axis) u + energy (connection geo) u + dummyConnectionCost geo active v := by
  simp only [energy, Fintype.sum_sum_type]
  have hgrid (k : GridWire geo inside) :
      (fullResamplingBase (physicalResamplingCoarse (inside := inside) geo axis)
        (fun a : inside => PhysicalGrid.cellOf geo.origin geo.mesh a.val) geo.weak geo.weak_nonneg (.inl k)).step v =
        (grid (inside := inside) (active := active) geo axis k).step u := by
    rw [show grid (inside := inside) (active := active) geo axis k =
      mapWire Sum.inr (physicalResamplingCoarse geo axis k) from rfl, mapWire_step]
    change (embedResamplingWire Sum.inl (physicalResamplingCoarse geo axis k)).step v = _
    rw [embedResamplingWire_step]
    congr 1
    exact funext (fun z => (hg z).symm)
  simp_rw [hgrid]
  change _ + (∑ a : inside,
      geo.weak * (v (.inr a) - v (.inl (PhysicalGrid.cellOf geo.origin geo.mesh a.val))) ^ 2) =
    _ + energy (connection geo) u + dummyConnectionCost geo active v
  rw [physicalConnection_energy geo u v hv hg, dummyConnectionCost, add_assoc]
  congr 1
  · apply Finset.sum_congr rfl
    intro k _
    simp [fullResamplingBase, physicalResamplingCoarse, grid, mapWire, embedResamplingWire_weight]
  · symm
    change (∑ x ∈ inside.attach.filter (fun a : inside => a.val ∈ active),
      geo.weak * (v (.inr x) - v (.inl (PhysicalGrid.cellOf geo.origin geo.mesh x.val))) ^ 2) + _ = _
    rw [Finset.attach_eq_univ]
    exact Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset inside)
      (fun a : inside => a.val ∈ active)
      (fun a : inside => geo.weak *
        (v (.inr a) - v (.inl (PhysicalGrid.cellOf geo.origin geo.mesh a.val))) ^ 2)

/-- The total unavoidable minimum of the physical isolated pairs, prior to
subtracting the nonopposite pairs in the definition of `PhysicalEnergy.F`. -/
noncomputable def terminalPairBaseline (geo : Geometry) (axis : Bool) (ω : Config) : ℝ :=
  ∑ e : Wires inside active ω,
    let a := endEquiv ω (e, false)
    terminalPairBase geo axis a (a.other ω)

/-- Eliminating the physical terminal labels is exact, with explicit costs
for isolated terminal pairs and for the dummy connections. -/
theorem completedPhysical_energy (geo : Geometry) (axis : Bool) (ω : Config)
    (v : Vertex ⊕ inside → ℝ) :
    energy (graph (inside := inside) (active := active) geo axis ω)
      (completePhysicalLabel geo axis ω v) + dummyConnectionCost geo active v =
      energy (physicalResamplingGraph (inside := inside) (active := active) geo axis ω) v +
        terminalPairBaseline (inside := inside) (active := active) geo axis ω := by
  rw [energy_eq_wireCost, physicalResamplingGraph, energy_join, physicalBase_energy
    geo axis (completePhysicalLabel geo axis ω v) v (fun _ => rfl) (fun _ => rfl),
    reducedResamplingEnergy_eq_exposed_sum]
  simp_rw [completedPhysical_wireCost, Finset.sum_add_distrib]
  unfold terminalPairBaseline resamplingWireEnergy
  ring

/-- The reduced energy of the physical restriction is bounded by the full
physical energy, with each isolated pair's unavoidable minimum removed. -/
theorem commonPhysical_energy_le (geo : Geometry) (axis : Bool) (ω : Config)
    (u : LabelVertex inside active → ℝ) :
    energy (physicalResamplingGraph (inside := inside) (active := active) geo axis ω)
        (commonPhysicalLabel geo u) + terminalPairBaseline (inside := inside) (active := active) geo axis ω ≤
      energy (graph geo axis ω) u := by
  have hv (a : Active inside active) :
      u (.inl (.inl a)) = commonPhysicalLabel geo u (.inr (resamplingActivePoint a)) := by
    have ha : a.val ∈ active := (Finset.mem_inter.mp a.property).2
    simp [commonPhysicalLabel, resamplingActivePoint, ha]
  rw [energy_eq_wireCost, physicalResamplingGraph, energy_join, physicalBase_energy geo axis u
    (commonPhysicalLabel geo u) hv (fun _ => rfl), dummyConnectionCost_common, add_zero,
    reducedResamplingEnergy_eq_exposed_sum]
  have h := Finset.sum_le_sum fun e (_ : e ∈ (Finset.univ : Finset (Wires inside active ω))) =>
    physical_wireCost_ge_reduced geo axis ω u e
  rw [Finset.sum_add_distrib] at h
  unfold terminalPairBaseline
  unfold resamplingWireEnergy at h
  linarith only [h]

/-- The actual physical energy minimizer, with terminals removed and zero-cost
connections at missing active sites, solves the common Euler equations. -/
theorem physical_minimizer_common_harmonic (geo : Geometry) (axis : Bool) (ω : Config) :
    IsHarmonic (physicalResamplingGraph (inside := inside) (active := active) geo axis ω)
      (commonPhysicalLabel geo (minimizer (active := active) geo axis ω)) := by
  apply (harmonic_iff_minimizes _ _).mpr
  intro v
  have h₁ := commonPhysical_energy_le geo axis ω (minimizer (inside := inside) (active := active) geo axis ω)
  have h₂ := (harmonic_iff_minimizes _ _).mp
    (minimizer_harmonic geo axis ω) (completePhysicalLabel (active := active) geo axis ω v)
  have h₃ := completedPhysical_energy (inside := inside) (active := active) geo axis ω v
  have h₄ := dummyConnectionCost_nonneg geo active v
  linarith only [h₁, h₂, h₃, h₄]

/-- The physical minimizer attains the completion minimum exactly. -/
theorem physical_minimizer_energy_eq (geo : Geometry) (axis : Bool) (ω : Config) :
    energy (graph (inside := inside) (active := active) geo axis ω) (minimizer geo axis ω) =
      energy (physicalResamplingGraph (inside := inside) (active := active) geo axis ω)
        (commonPhysicalLabel geo (minimizer (active := active) geo axis ω)) +
      terminalPairBaseline (inside := inside) (active := active) geo axis ω := by
  let u := minimizer (inside := inside) (active := active) geo axis ω
  let v := commonPhysicalLabel geo u
  have h₁ := commonPhysical_energy_le geo axis ω u
  have h₂ := (harmonic_iff_minimizes _ _).mp
    (minimizer_harmonic geo axis ω) (completePhysicalLabel (active := active) geo axis ω v)
  have h₃ := completedPhysical_energy (inside := inside) (active := active) geo axis ω v
  rw [dummyConnectionCost_common, add_zero] at h₃
  exact le_antisymm (h₂.trans_eq h₃) h₁


/-- The physical minimizer attains the reduced cost on each individual wire. -/
theorem physical_minimizer_wireCost_eq (geo : Geometry) (axis : Bool) (ω : Config)
    (e : Wires inside active ω) :
    let u := minimizer (inside := inside) (active := active) geo axis ω
    let a := endEquiv ω (e, false)
    let b := a.other ω
    wireCost geo axis ω u e = resamplingWireEnergy geo axis a b (commonPhysicalLabel geo u) +
      terminalPairBase geo axis a b := by
  dsimp only
  let u := minimizer (inside := inside) (active := active) geo axis ω
  let v := commonPhysicalLabel geo u
  let cost := fun e : Wires inside active ω =>
    let a := endEquiv ω (e, false)
    resamplingWireEnergy geo axis a (a.other ω) v + terminalPairBase geo axis a (a.other ω)
  have h := physical_minimizer_energy_eq (inside := inside) (active := active) geo axis ω
  change energy (graph geo axis ω) u = energy (physicalResamplingGraph geo axis ω) v + _ at h
  have hv (a : Active inside active) : u (.inl (.inl a)) = v (.inr (resamplingActivePoint a)) := by
    have ha := (Finset.mem_inter.mp a.property).2
    simp [v, commonPhysicalLabel, resamplingActivePoint, ha]
  rw [energy_eq_wireCost, physicalResamplingGraph, energy_join, physicalBase_energy geo axis u v hv
    (fun _ => rfl), dummyConnectionCost_common, add_zero, reducedResamplingEnergy_eq_exposed_sum] at h
  have hsum : ∑ e, (wireCost geo axis ω u e - cost e) = 0 := by
    rw [Finset.sum_sub_distrib, show ∑ e, cost e = _ from Finset.sum_add_distrib]
    unfold terminalPairBaseline at h
    simp only [resamplingWireEnergy]
    linarith only [h]
  exact sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
    sub_nonneg.mpr (physical_wireCost_ge_reduced geo axis ω u j)).mp hsum e (Finset.mem_univ _))

/-- An ordinary squared step incident to an active site is bounded by its
keyed reduced cost. This includes the mixed active-terminal step. -/
theorem physical_minimizer_stepSq_le_reduced (geo : Geometry) (axis : Bool) (ω : Config)
    (e : Wires inside active ω) (ha : (tailVertex ω e).isLeft ∨ (headVertex ω e).isLeft) :
    let a := endEquiv ω (e, false)
    let w := reducedResamplingWire (G := Vertex) inside (resamplingBoundaryLabel geo axis) (stableWireKey a ω)
    let u := minimizer (inside := inside) (active := active) geo axis ω
    stepSq ω u e ≤ w.weight * w.step (commonPhysicalLabel geo u) ^ 2 := by
  dsimp only
  let u := minimizer (inside := inside) (active := active) geo axis ω
  let a := endEquiv ω (e, false)
  let b := a.other ω
  rw [reducedResamplingWire_energy_at_key]
  change stepSq ω u e ≤ resamplingWireEnergy geo axis a b (commonPhysicalLabel geo u)
  have hc : terminalPairBase geo axis a b = 0 := by
    rw [(physical_wireEnds ω e).1, (physical_wireEnds ω e).2] at ha
    change (endVertex a).isLeft ∨ (endVertex b).isLeft at ha
    by_cases h₁ : a.dart.tail ∈ inside <;> by_cases h₂ : b.dart.tail ∈ inside <;>
      simp_all [endVertex, terminalPairBase]
  have h := physical_minimizer_wireCost_eq geo axis ω e
  change wireCost geo axis ω u e = _ + terminalPairBase geo axis a b at h
  rw [hc, add_zero] at h
  rw [← h, wireCost, stepSq]
  linarith only [penaltyCost_nonneg geo axis u (tailVertex ω e),
    penaltyCost_nonneg geo axis u (headVertex ω e)]

/-- The common minimum fits under the actual subtracted physical energy.
The difference consists of the retained opposite terminal pair costs. -/
theorem physical_minimizer_reduced_le_subtracted (geo : Geometry) (axis : Bool) (ω : Config) :
    let u := minimizer (inside := inside) (active := active) geo axis ω
    energy (physicalResamplingGraph (inside := inside) (active := active) geo axis ω)
      (commonPhysicalLabel geo u) ≤ subtracted geo axis ω u := by
  dsimp only
  rw [subtracted, physical_minimizer_energy_eq]
  suffices (∑ e : Wires inside active ω, wireConstant geo axis ω e) ≤
      terminalPairBaseline (inside := inside) (active := active) geo axis ω by linarith only [this]
  apply Finset.sum_le_sum
  intro e _
  let a := endEquiv ω (e, false)
  let b := a.other ω
  change wireConstant geo axis ω e ≤ terminalPairBase geo axis a b
  rw [wireConstant, (physical_wireEnds ω e).1, (physical_wireEnds ω e).2]
  change isolatedConstant geo axis (endVertex a) (endVertex b) ≤ _
  by_cases ha : a.dart.tail ∈ inside <;> by_cases hb : b.dart.tail ∈ inside <;>
    simp [ha, hb, endVertex, isolatedConstant, terminalPairBase]
  split
  · exact div_nonneg (sq_nonneg _) (by norm_num)
  · rfl

private theorem endpoint_label_clamp {V : Type*} (u : V → ℝ) (lo hi : ℝ)
    (p : Endpoint V) (hpin : ∀ g, p = .fixed g → g ∈ Set.Icc lo hi) :
    p.label (clamp lo hi ∘ u) = clamp lo hi (p.label u) := by
  cases p with
  | free x => rfl
  | fixed g =>
    obtain ⟨hg₁, hg₂⟩ := hpin g rfl
    simp [Endpoint.label, clamp, max_eq_left hg₁, min_eq_left hg₂]

/-- Every positive-conductance drop of a harmonic labeling is bounded by
the width of an interval containing all pins. This also covers a connected
component without any pinned vertex, whose edge drops are zero. -/
theorem harmonic_stepSq_le_pin_width {V E : Type*} [Fintype E]
    (G : Graph V E) (u : V → ℝ) (hu : IsHarmonic G u) {lo hi : ℝ} (hord : lo ≤ hi)
    (hpins : ∀ e g, 0 < (G e).weight →
      ((G e).tail = .fixed g ∨ (G e).head = .fixed g) → g ∈ Set.Icc lo hi)
    (e : E) (he : 0 < (G e).weight) : (G e).step u ^ 2 ≤ (hi - lo) ^ 2 := by
  let v := clamp lo hi ∘ u
  have hstep (j : E) (hj : 0 < (G j).weight) : (G j).step v =
      clamp lo hi ((G j).tail.label u) - clamp lo hi ((G j).head.label u) := by
    unfold Wire.step
    rw [endpoint_label_clamp u lo hi _ (fun g hg => hpins j g hj (Or.inl hg)),
      endpoint_label_clamp u lo hi _ (fun g hg => hpins j g hj (Or.inr hg))]
  have hle (j : E) : (G j).weight * (G j).step v ^ 2 ≤ (G j).weight * (G j).step u ^ 2 := by
    rcases (G j).weight_nonneg.eq_or_lt with hw | hw
    · simp [← hw]
    rw [hstep j hw]
    exact mul_le_mul_of_nonneg_left (clamp_sq_drop_le lo hi _ _) (G j).weight_nonneg
  have hsum : ∑ j, ((G j).weight * (G j).step u ^ 2 - (G j).weight * (G j).step v ^ 2) = 0 := by
    rw [Finset.sum_sub_distrib]
    apply sub_eq_zero.mpr
    exact le_antisymm ((harmonic_iff_minimizes G u).mp hu v) (Finset.sum_le_sum fun j _ => hle j)
  have heq := sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
    sub_nonneg.mpr (hle j)).mp hsum e (Finset.mem_univ _))
  rw [mul_right_inj' he.ne'] at heq
  rw [heq, hstep e he]
  have hb (x : ℝ) : lo ≤ clamp lo hi x ∧ clamp lo hi x ≤ hi :=
    ⟨le_min (le_max_right _ _) hord, min_le_right _ _⟩
  have h₁ := hb ((G e).tail.label u)
  have h₂ := hb ((G e).head.label u)
  have habs : |clamp lo hi ((G e).tail.label u) - clamp lo hi ((G e).head.label u)| ≤ hi - lo :=
    abs_le.mpr ⟨by linarith only [h₁.1, h₂.2], by linarith only [h₁.2, h₂.1]⟩
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2

/-- The four incident ordinary ports give a uniform bound for the active
star on the full physical soft-terminal graph, including loops. -/
theorem physical_minimizer_activeStar_le_pin_width (geo : Geometry) (axis : Bool) (ω : Config)
    {lo hi : ℝ} (hord : lo ≤ hi)
    (hpins : ∀ e : WireIndex geo inside active ω, ∀ g, 0 < (graph geo axis ω e).weight →
      ((graph geo axis ω e).tail = .fixed g ∨ (graph geo axis ω e).head = .fixed g) → g ∈ Set.Icc lo hi)
    (a : Active inside active) :
    activeStar ω (minimizer geo axis ω) a ≤ 4 * (hi - lo) ^ 2 := by
  have hstep (e : Wires inside active ω) : stepSq ω (minimizer geo axis ω) e ≤ (hi - lo) ^ 2 := by
    let j : WireIndex geo inside active ω := .inl (.inl (e, 0))
    have he : (graph geo axis ω j).weight = 1 := by simp [j, graph, ordinaryBlock, Graph.join, Wire.unit]
    have hj : 0 < (graph geo axis ω j).weight := by rw [he]; norm_num
    have h := harmonic_stepSq_le_pin_width _ _ (minimizer_harmonic geo axis ω) hord hpins j hj
    simpa [j, graph, ordinaryBlock, Graph.join, Wire.unit, Wire.step, Endpoint.label, stepSq] using h
  calc
    _ ≤ ∑ e, ((if tailVertex ω e = .inl a then (hi - lo) ^ 2 else 0) +
        (if headVertex ω e = .inl a then (hi - lo) ^ 2 else 0)) := by
      apply Finset.sum_le_sum
      intro e _
      exact add_le_add (by split_ifs <;> simp [hstep e]) (by split_ifs <;> simp [hstep e])
    _ = (↑((exterior ω).degree (.inl a)) : ℝ) * (hi - lo) ^ 2 := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul, Exterior.degree, Nat.cast_add, add_mul]
      rfl
    _ = _ := by rw [active_degree]; norm_num

private theorem square_position_range (geo : Geometry) (axis : Bool) (center v : Vertex)
    (r : ℕ) (hv : v ∈ square center r) :
    |position geo axis v - position geo axis center| ≤ (r : ℝ) / geo.side := by
  obtain ⟨hx, hx', hy, hy'⟩ := (mem_square _ _ _).mp hv
  have hxR : (center.1 : ℝ) - r ≤ v.1 := by exact_mod_cast hx
  have hxR' : (v.1 : ℝ) ≤ (center.1 : ℝ) + r := by exact_mod_cast hx'
  have hyR : (center.2 : ℝ) - r ≤ v.2 := by exact_mod_cast hy
  have hyR' : (v.2 : ℝ) ≤ (center.2 : ℝ) + r := by exact_mod_cast hy'
  cases axis <;> simp [position, coordinate, Vertex.toPoint, ← sub_div, abs_div, abs_of_pos geo.side_pos]
  · exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) geo.side_pos.le
  · exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) geo.side_pos.le

private theorem dart_midpoint_tail_range (geo : Geometry) (axis : Bool) (d : Dart) :
    |resamplingBoundaryLabel geo axis d - position geo axis d.tail| ≤ (1 / 2) / geo.side := by
  rw [resamplingBoundaryLabel, position, ← sub_div, abs_div, abs_of_pos geo.side_pos]
  apply div_le_div_of_nonneg_right _ geo.side_pos.le
  rcases d with ⟨⟨x, y⟩, dir⟩
  cases axis <;> cases dir <;> simp [Dart.point, coordinate, Vertex.toPoint, Dart.head, Direction.step] <;>
    apply abs_le.mpr <;> constructor <;> linarith

private theorem square_terminal_pin_range {center : Vertex} {r : ℕ} {active : Finset Vertex}
    (geo : Geometry) (axis : Bool) (hs : geo.side = 2 * (r : ℝ) + 1)
    (a : WireEnd (square center r) active) :
    |terminalPosition geo axis a - position geo axis center| ≤ 1 / 2 := by
  have hnear (d : Dart) (hd : d.tail ∈ square center r) :
      |resamplingBoundaryLabel geo axis d - position geo axis center| ≤ 1 / 2 := by
    calc
      _ ≤ |resamplingBoundaryLabel geo axis d - position geo axis d.tail| +
        |position geo axis d.tail - position geo axis center| := abs_sub_le _ _ _
      _ ≤ (1 / 2) / geo.side + (r : ℝ) / geo.side := add_le_add
        (dart_midpoint_tail_range geo axis d) (square_position_range geo axis center d.tail r hd)
      _ = _ := by rw [← add_div]; apply (div_eq_iff geo.side_pos.ne').mpr; rw [hs]; ring
  change |resamplingBoundaryLabel geo axis a.dart - position geo axis center| ≤ _
  rcases a.crossesOrInside with h | h
  · exact hnear _ h
  · have hd : resamplingBoundaryLabel geo axis a.dart.reverse = resamplingBoundaryLabel geo axis a.dart := by
      unfold resamplingBoundaryLabel
      rw [show (1 / 2 : ℝ) = 1 - 1 / 2 by norm_num, Dart.point_reverse]
      norm_num
    rw [← hd]
    exact hnear a.dart.reverse h

private theorem square_cellCenter_range {center : Vertex} {r : ℕ}
    (geo : Geometry) (axis : Bool) (z : Vertex) (hz : z ∈ cells geo (square center r)) :
    |midpointLabel geo axis z - position geo axis center| ≤
      (geo.mesh : ℝ) / geo.side / 2 + (r : ℝ) / geo.side := by
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
  have hnear : |position geo axis v - midpointLabel geo axis (PhysicalGrid.cellOf geo.origin geo.mesh v)| ≤
      (geo.mesh : ℝ) / geo.side / 2 := by
    cases axis with
    | false => exact PhysicalGrid.scaled_cell_center_error geo.mesh_pos geo.side_pos geo.origin.1 v.1
    | true => exact PhysicalGrid.scaled_cell_center_error geo.mesh_pos geo.side_pos geo.origin.2 v.2
  calc
    _ ≤ |midpointLabel geo axis (PhysicalGrid.cellOf geo.origin geo.mesh v) - position geo axis v| +
      |position geo axis v - position geo axis center| := abs_sub_le _ _ _
    _ ≤ _ := add_le_add (by rwa [abs_sub_comm]) (square_position_range geo axis center v r hv)

private theorem square_grid_pin_range {center : Vertex} {r : ℕ}
    (geo : Geometry) (axis : Bool) (hs : geo.side = 2 * (r : ℝ) + 1)
    (hmesh : (geo.mesh : ℝ) ≤ geo.side) (k : PhysicalGrid.Key)
    (hk : k.1 ∈ cells geo (square center r) ∨ PhysicalGrid.head k ∈ cells geo (square center r)) :
    |PhysicalGrid.midpoint axis (position geo axis geo.origin) (↑geo.mesh / geo.side) k -
        position geo axis center| ≤ 2 := by
  let d := (geo.mesh : ℝ) / geo.side
  have hd : 0 ≤ d := div_nonneg (by exact_mod_cast geo.mesh_pos.le) geo.side_pos.le
  have hd' : d ≤ 1 := (div_le_one geo.side_pos).mpr hmesh
  have hr : (r : ℝ) / geo.side ≤ 1 / 2 := (div_le_iff₀ geo.side_pos).mpr (by rw [hs]; linarith)
  have hs' := PhysicalGrid.center_step axis (position geo axis geo.origin) d k
  change midpointLabel geo axis (PhysicalGrid.head k) - midpointLabel geo axis k.1 =
    (if axis = k.2 then d else 0) at hs'
  have hstep : |midpointLabel geo axis (PhysicalGrid.head k) - midpointLabel geo axis k.1| ≤ d := by
    rw [hs']
    split <;> simp [abs_of_nonneg hd, hd]
  unfold PhysicalGrid.midpoint
  change |(midpointLabel geo axis k.1 + midpointLabel geo axis (PhysicalGrid.head k)) / 2 -
    position geo axis center| ≤ 2
  have hp := abs_le.mp hstep
  rcases hk with h | h
  · have ht := abs_le.mp (square_cellCenter_range geo axis k.1 h)
    exact abs_le.mpr ⟨by linarith only [ht.1, hp.1, hd', hr], by linarith only [ht.2, hp.2, hd', hr]⟩
  · have ht := abs_le.mp (square_cellCenter_range geo axis (PhysicalGrid.head k) h)
    exact abs_le.mpr ⟨by linarith only [ht.1, hp.2, hd', hr], by linarith only [ht.2, hp.1, hd', hr]⟩

/-- All positive-weight pins of the actual square graph stay within two
normalized units of its center coordinate, even with a shifted mesh origin. -/
theorem square_physicalEnergy_pins {center : Vertex} {r : ℕ} {active : Finset Vertex}
    (geo : Geometry) (axis : Bool) (ω : Config) (hs : geo.side = 2 * (r : ℝ) + 1)
    (hmesh : (geo.mesh : ℝ) ≤ geo.side) (e : WireIndex geo (square center r) active ω) (g : ℝ)
    (hw : 0 < (graph geo axis ω e).weight)
    (hg : (graph geo axis ω e).tail = .fixed g ∨ (graph geo axis ω e).head = .fixed g) :
    g ∈ Set.Icc (position geo axis center - 2) (position geo axis center + 2) := by
  have hp (v : ExposedVertex (square center r) active)
      (hw : 0 < (penalty geo axis v).weight)
      (hg : (penalty geo axis v).tail = .fixed g ∨ (penalty geo axis v).head = .fixed g) :
      g ∈ Set.Icc (position geo axis center - 2) (position geo axis center + 2) := by
    cases v with
    | inl a => simp [penalty] at hw
    | inr a =>
      simp [penalty] at hg
      rw [← hg]
      have ht := abs_le.mp (square_terminal_pin_range geo axis hs a.val)
      exact ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
  rcases e with (⟨w, i⟩ | k) | a
  · let w' : Wire (LabelVertex (square center r) active) :=
      if i = 0 then Wire.unit (.inl (tailVertex ω w)) (.inl (headVertex ω w))
      else if i = 1 then penalty geo axis (tailVertex ω w) else penalty geo axis (headVertex ω w)
    change 0 < w'.weight at hw
    change w'.tail = .fixed g ∨ w'.head = .fixed g at hg
    dsimp only [w'] at hw hg
    by_cases h₀ : i = 0
    · simp [h₀, Wire.unit] at hg
    · by_cases h₁ : i = 1 <;>
        simp only [h₀, h₁, ite_false, ite_true] at hw hg <;> exact hp _ hw hg
  · change 0 < (grid (active := active) geo axis k).weight at hw
    change (grid (active := active) geo axis k).tail = .fixed g ∨
      (grid (active := active) geo axis k).head = .fixed g at hg
    have he : grid (inside := square center r) (active := active) geo axis k =
        mapWire Sum.inr (PhysicalGrid.coarseWire (cells geo (square center r)) axis
          (position geo axis geo.origin) ((geo.mesh : ℝ) / geo.side) k.val) := rfl
    rw [he] at hw hg
    by_cases h₁ : k.val.1 ∈ cells geo (square center r) <;>
      by_cases h₂ : PhysicalGrid.head k.val ∈ cells geo (square center r) <;>
      simp [PhysicalGrid.coarseWire, h₁, h₂, Wire.unit, mapWire, mapEndpoint] at hw hg
    · rw [← hg]
      have h := abs_le.mp (square_grid_pin_range geo axis hs hmesh k.val (Or.inl h₁))
      exact ⟨by linarith only [h.1], by linarith only [h.2]⟩
    · rw [← hg]
      have h := abs_le.mp (square_grid_pin_range geo axis hs hmesh k.val (Or.inr h₂))
      exact ⟨by linarith only [h.1], by linarith only [h.2]⟩
  · simp [graph, Graph.join, connection] at hg

/-- A square's physical star is uniformly bounded under both the original
and resampled laws, including on failed wire and count tests. -/
theorem square_physicalEnergy_H_le {center : Vertex} {r : ℕ} {active : Finset Vertex}
    (geo : Geometry) (ω : Config) (hs : geo.side = 2 * (r : ℝ) + 1)
    (hmesh : (geo.mesh : ℝ) ≤ geo.side) (a : Active (square center r) active) : H geo ω a ≤ 128 := by
  unfold H
  calc
    _ ≤ ∑ _axis : Bool, (64 : ℝ) := by
      apply Finset.sum_le_sum
      intro axis _
      have h := physical_minimizer_activeStar_le_pin_width geo axis ω
        (lo := position geo axis center - 2) (hi := position geo axis center + 2)
        (by linarith) (square_physicalEnergy_pins geo axis ω hs hmesh) a
      convert h using 1
      ring
    _ = _ := by norm_num [nsmul_eq_mul]

private theorem cellCoord_monotone (origin : ℤ) {mesh : ℤ} (hmesh : 0 < mesh) :
    Monotone (PhysicalGrid.cellCoord origin mesh) := by
  intro x y hxy
  exact Int.ediv_le_ediv hmesh (sub_le_sub_right hxy _)

/-- Choose a grid center outside the occupied coarse cells on the cut
bond's side, even if the physical cut crosses a coarse cell. -/
def exteriorTerminalCell (geo : Geometry) (d : Dart) : Vertex :=
  PhysicalGrid.cellOf geo.origin geo.mesh d.head + d.direction.opposite.step

/-- The outward neighbor of the inward endpoint's cell is outside the
coarse cells of the square, including for grids shifted relative to it. -/
theorem exteriorTerminalCell_not_mem {center : Vertex} {r : ℕ} (geo : Geometry) (d : Dart)
    (ht : d.tail ∉ square center r) (hh : d.head ∈ square center r) :
    exteriorTerminalCell geo d ∉ cells geo (square center r) := by
  intro hb
  obtain ⟨v, hv, he⟩ := Finset.mem_image.mp hb
  have hx := cellCoord_monotone geo.origin.1 geo.mesh_pos
  have hy := cellCoord_monotone geo.origin.2 geo.mesh_pos
  rcases d with ⟨⟨x, y⟩, dir⟩
  rcases v with ⟨vx, vy⟩
  cases dir <;> simp [exteriorTerminalCell, PhysicalGrid.cellOf, Dart.head, Direction.opposite,
    Direction.step] at he hh ht hv
  · have hm := hx (show x + 1 ≤ vx by omega)
    omega
  · have hm := hy (show y + 1 ≤ vy by omega)
    omega
  · have hm := hx (show vx ≤ x + -1 by omega)
    omega
  · have hm := hy (show vy ≤ y + -1 by omega)
    omega

private theorem cellCenter_error (geo : Geometry) (axis : Bool) (x : Vertex) :
    |position geo axis x - midpointLabel geo axis (PhysicalGrid.cellOf geo.origin geo.mesh x)| ≤
      (geo.mesh : ℝ) / geo.side / 2 := by
  cases axis with
  | false => exact PhysicalGrid.scaled_cell_center_error geo.mesh_pos geo.side_pos geo.origin.1 x.1
  | true => exact PhysicalGrid.scaled_cell_center_error geo.mesh_pos geo.side_pos geo.origin.2 x.2

private theorem midpointLabel_unit_edge (geo : Geometry) (axis : Bool) (v : Vertex) (dir : Direction) :
    |midpointLabel geo axis (v + dir.step) - midpointLabel geo axis v| ≤ (geo.mesh : ℝ) / geo.side := by
  have hp : 0 ≤ (geo.mesh : ℝ) / geo.side := div_nonneg (by exact_mod_cast geo.mesh_pos.le) geo.side_pos.le
  have he : midpointLabel geo axis (v + dir.step) - midpointLabel geo axis v =
      coordinate axis dir.step.toPoint * ((geo.mesh : ℝ) / geo.side) := by
    rcases v with ⟨x, y⟩
    cases axis <;> cases dir <;>
      simp [midpointLabel, PhysicalGrid.center, coordinate, Vertex.toPoint, Direction.step] <;> ring
  rw [he, abs_mul, abs_of_nonneg hp]
  rcases dir <;> cases axis <;> simp [coordinate, Vertex.toPoint, Direction.step, hp]

/-- The actual terminal pin and its exterior coarse anchor differ by at
most two mesh spacings. No alignment of the physical cut is required. -/
theorem exteriorTerminalCell_pin_error (geo : Geometry) (axis : Bool) (d : Dart) :
    |resamplingBoundaryLabel geo axis d - midpointLabel geo axis (exteriorTerminalCell geo d)| ≤
      2 * ((geo.mesh : ℝ) / geo.side) := by
  let c := PhysicalGrid.cellOf geo.origin geo.mesh d.head
  have hnear : |resamplingBoundaryLabel geo axis d - position geo axis d.head| ≤ (1 / 2) / geo.side := by
    have he : resamplingBoundaryLabel geo axis d.reverse = resamplingBoundaryLabel geo axis d := by
      unfold resamplingBoundaryLabel
      rw [show (1 / 2 : ℝ) = 1 - 1 / 2 by norm_num, Dart.point_reverse]
      norm_num
    rw [← he]
    exact dart_midpoint_tail_range geo axis d.reverse
  have hgrid : |midpointLabel geo axis c - midpointLabel geo axis (exteriorTerminalCell geo d)| ≤
      (geo.mesh : ℝ) / geo.side := by
    rw [abs_sub_comm]
    exact midpointLabel_unit_edge geo axis c d.direction.opposite
  have hunit : (1 / 2) / geo.side ≤ (geo.mesh : ℝ) / geo.side / 2 := by
    have hpos := geo.mesh_pos
    have hm : (1 : ℝ) ≤ geo.mesh := by exact_mod_cast (show 1 ≤ geo.mesh by omega)
    calc
      _ ≤ ((geo.mesh : ℝ) / 2) / geo.side :=
        div_le_div_of_nonneg_right (by linarith only [hm]) geo.side_pos.le
      _ = _ := by ring
  calc
    _ ≤ |resamplingBoundaryLabel geo axis d - position geo axis d.head| +
      |position geo axis d.head - midpointLabel geo axis (exteriorTerminalCell geo d)| := abs_sub_le _ _ _
    _ ≤ ((geo.mesh : ℝ) / geo.side / 2) +
      (|position geo axis d.head - midpointLabel geo axis c| +
      |midpointLabel geo axis c - midpointLabel geo axis (exteriorTerminalCell geo d)|) :=
        add_le_add (hnear.trans hunit) (abs_sub_le _ _ _)
    _ ≤ _ := by linarith only [cellCenter_error geo axis d.head, hgrid]

/-- A physical free end uses its weak-connection cell. A physical cut end
uses the adjacent exterior cell on the same side. -/
noncomputable def physicalResamplingAnchor (geo : Geometry) (axis : Bool) (inside : Finset Vertex)
    (d : Dart) : PhysicalGrid.AnchoredEndpoint (Vertex ⊕ inside) where
  endpoint := reducedEndpoint inside (resamplingBoundaryLabel geo axis) d
  cell := if d.tail ∈ inside then PhysicalGrid.cellOf geo.origin geo.mesh d.tail
    else exteriorTerminalCell geo d

/-- Weak connections whose coarse endpoint belongs to the regional cell box. -/
noncomputable def regionalResamplingConnections (geo : Geometry) (cellRegion : Finset Vertex)
    (u : Vertex ⊕ inside → ℝ) : ℝ :=
  ∑ a ∈ (Finset.univ : Finset inside).filter
      (fun a => PhysicalGrid.cellOf geo.origin geo.mesh a.val ∈ cellRegion),
    geo.weak * (u (.inr a) - u (.inl (PhysicalGrid.cellOf geo.origin geo.mesh a.val))) ^ 2

/-- The actual connection term controls a free end's displacement. A
fixed end's displacement is controlled by the squared mesh spacing. -/
theorem physicalResamplingAnchor_link {center : Vertex} {r : ℕ} {active : Finset Vertex}
    (geo : Geometry) (axis : Bool) (a : WireEnd (square center r) active)
    (u : Vertex ⊕ square center r → ℝ) (region : Finset Vertex)
    (hregion : (physicalResamplingAnchor geo axis (square center r) a.dart).cell ∈ region) :
    let anchor := physicalResamplingAnchor geo axis (square center r) a.dart
    let L := PhysicalGrid.extend (cells geo (square center r)) (fun z => u (.inl z)) axis
      (position geo axis geo.origin) ((geo.mesh : ℝ) / geo.side)
    match anchor.endpoint with
    | .free v => geo.weak * (u v - L anchor.cell) ^ 2 ≤
      regionalResamplingConnections geo region u
    | .fixed g => (g - L anchor.cell) ^ 2 ≤ 4 * ((geo.mesh : ℝ) / geo.side) ^ 2 := by
  dsimp only [physicalResamplingAnchor]
  by_cases h : a.dart.tail ∈ square center r
  · have hc : PhysicalGrid.cellOf geo.origin geo.mesh a.dart.tail ∈ cells geo (square center r) :=
      Finset.mem_image.mpr ⟨_, h, rfl⟩
    simp only [reducedEndpoint, h, dite_true, ite_true, PhysicalGrid.extend, hc]
    have hr : PhysicalGrid.cellOf geo.origin geo.mesh a.dart.tail ∈ region := by
      simpa [physicalResamplingAnchor, h] using hregion
    unfold regionalResamplingConnections
    exact Finset.single_le_sum
      (fun j _ => mul_nonneg geo.weak_nonneg
        (sq_nonneg (u (.inr j) - u (.inl (PhysicalGrid.cellOf geo.origin geo.mesh j.val)))))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩)
  · have hc := exteriorTerminalCell_not_mem geo a.dart h (a.crossesOrInside.resolve_left h)
    simp only [reducedEndpoint, h, dite_false, ite_false, PhysicalGrid.extend, hc]
    have he := exteriorTerminalCell_pin_error geo axis a.dart
    have hs := pow_le_pow_left₀ (abs_nonneg _) he 2
    rw [sq_abs, mul_pow] at hs
    change (resamplingBoundaryLabel geo axis a.dart -
      midpointLabel geo axis (exteriorTerminalCell geo a.dart)) ^ 2 ≤ _
    norm_num at hs ⊢
    exact hs

private theorem cellOf_mem_scaled_square (geo : Geometry) (center x : Vertex) (m : ℕ)
    (hx : |x.1 - center.1| ≤ geo.mesh * (m : ℤ))
    (hy : |x.2 - center.2| ≤ geo.mesh * (m : ℤ)) :
    PhysicalGrid.cellOf geo.origin geo.mesh x ∈ square (PhysicalGrid.cellOf geo.origin geo.mesh center) m := by
  have h₁ := abs_le.mp (PhysicalGrid.cellCoord_span geo.mesh_pos geo.origin.1 x.1 center.1 m hx)
  have h₂ := abs_le.mp (PhysicalGrid.cellCoord_span geo.mesh_pos geo.origin.2 x.2 center.2 m hy)
  simp only [mem_square, PhysicalGrid.cellOf]
  omega

private theorem dart_head_mem_scaled_square (geo : Geometry) (center : Vertex) (d : Dart) (m : ℕ)
    (hx : |d.tail.1 - center.1| ≤ geo.mesh * (m : ℤ))
    (hy : |d.tail.2 - center.2| ≤ geo.mesh * (m : ℤ)) :
    PhysicalGrid.cellOf geo.origin geo.mesh d.head ∈
      square (PhysicalGrid.cellOf geo.origin geo.mesh center) (m + 1) := by
  have hp := geo.mesh_pos
  obtain ⟨hx₁, hx₂⟩ := abs_le.mp hx
  obtain ⟨hy₁, hy₂⟩ := abs_le.mp hy
  apply cellOf_mem_scaled_square
  all_goals rw [Nat.cast_succ, mul_add, mul_one]; apply abs_le.mpr
  all_goals rcases d with ⟨⟨x, y⟩, dir⟩; cases dir <;> simp [Dart.head, Direction.step] at * <;> omega

/-- A good-wire endpoint within m mesh units of the local box center has
an actual coarse anchor in the corresponding cell box of radius m+2. -/
theorem physicalResamplingAnchor_mem_cell_square (geo : Geometry) (axis : Bool)
    (inside : Finset Vertex) (center : Vertex) (d : Dart) (m : ℕ)
    (hnear : dist center.toPoint d.tail.toPoint ≤ (geo.mesh : ℝ) * (m : ℝ)) :
    (physicalResamplingAnchor geo axis inside d).cell ∈
      square (PhysicalGrid.cellOf geo.origin geo.mesh center) (m + 2) := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff] at hnear
  have hx : |d.tail.1 - center.1| ≤ geo.mesh * (m : ℤ) := by
    exact_mod_cast (by simpa [Vertex.toPoint, abs_sub_comm] using hnear.1 :
      |(d.tail.1 : ℝ) - (center.1 : ℝ)| ≤ (geo.mesh : ℝ) * (m : ℝ))
  have hy : |d.tail.2 - center.2| ≤ geo.mesh * (m : ℤ) := by
    exact_mod_cast (by simpa [Vertex.toPoint, abs_sub_comm] using hnear.2 :
      |(d.tail.2 : ℝ) - (center.2 : ℝ)| ≤ (geo.mesh : ℝ) * (m : ℝ))
  by_cases hd : d.tail ∈ inside
  · simp only [physicalResamplingAnchor, hd, ite_true]
    exact square_mono _ (by omega : m ≤ m + 2) (cellOf_mem_scaled_square geo center d.tail m hx hy)
  · simp only [physicalResamplingAnchor, hd, ite_false, exteriorTerminalCell]
    have hh := dart_head_mem_scaled_square geo center d m hx hy
    rw [mem_square] at hh ⊢
    rcases d with ⟨tail, dir⟩
    cases dir <;> simp [Direction.opposite, Direction.step] at * <;> omega

/-- Coarse-grid energy in the enlarged cell window, using the same physical
pins as the common graph. -/
noncomputable def regionalResamplingGridEnergy (geo : Geometry) (axis : Bool)
    (inside : Finset Vertex) (cellCenter : Vertex) (m : ℕ) (u : Vertex ⊕ inside → ℝ) : ℝ :=
  ∑ k ∈ localCoarseWireKeys cellCenter (5 * m),
    let w := PhysicalGrid.coarseWire (cells geo inside) axis (position geo axis geo.origin)
      ((geo.mesh : ℝ) / geo.side) k
    w.weight * w.step (fun z => u (.inl z)) ^ 2

/-- The physical regional budget includes weak-connection energy, coarse
energy and the explicit cost of extending the prescribed grid labels. -/
noncomputable def physicalResamplingBudget (geo : Geometry) (axis : Bool)
    (inside : Finset Vertex) (cellCenter : Vertex) (m : ℕ) (u : Vertex ⊕ inside → ℝ) : ℝ :=
  2 * regionalResamplingGridEnergy geo axis inside cellCenter m u +
    (2 * ((2 * (2 * m) : ℕ) + 1) * (2 * (2 * m) : ℕ) : ℝ) * ((geo.mesh : ℝ) / geo.side) ^ 2 +
    regionalResamplingConnections geo (square cellCenter m) u + 4 * ((geo.mesh : ℝ) / geo.side) ^ 2

/-- Each actual changed key with localized endpoints has the required
physical coarse-grid cost bound, including mixed active-terminal wires. -/
theorem physicalReducedKey_cost_le_local {center : Vertex} {r : ℕ} {active : Finset Vertex}
    (geo : Geometry) (axis : Bool) (hweak : 0 < geo.weak) (ω : Config)
    (a : WireEnd (square center r) active) (cellCenter : Vertex) (m : ℕ)
    (u : Vertex ⊕ square center r → ℝ)
    (ha : (physicalResamplingAnchor geo axis (square center r) a.dart).cell ∈ square cellCenter m)
    (hb : (physicalResamplingAnchor geo axis (square center r) (a.other ω).dart).cell ∈ square cellCenter m) :
    let w := reducedResamplingWire (G := Vertex) (square center r) (resamplingBoundaryLabel geo axis) (stableWireKey a ω)
    w.weight * w.step u ^ 2 ≤
      (3 * (2 * (geo.weak⁻¹ + 1) + (6 * Real.log (((2 * m : ℕ) : ℝ) + 1) + 24))) *
        physicalResamplingBudget geo axis (square center r) cellCenter m u := by
  dsimp only
  rw [reducedResamplingWire_energy_at_key]
  let inside := square center r
  let a₀ := physicalResamplingAnchor geo axis inside a.dart
  let b₀ := physicalResamplingAnchor geo axis inside (a.other ω).dart
  let w : Wire (Vertex ⊕ inside) := ⟨a₀.endpoint, b₀.endpoint,
    reducedWireWeight inside a.dart (a.other ω).dart,
    by unfold reducedWireWeight; split_ifs <;> norm_num⟩
  let A := physicalResamplingBudget geo axis inside cellCenter m u
  have hgrid : 0 ≤ regionalResamplingGridEnergy geo axis inside cellCenter m u :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (Wire.weight_nonneg _) (sq_nonneg _)
  have hconn : 0 ≤ regionalResamplingConnections geo (square cellCenter m) u :=
    Finset.sum_nonneg fun _ _ => mul_nonneg geo.weak_nonneg (sq_nonneg _)
  have hadd : 0 ≤ (2 * ((2 * (2 * m) : ℕ) + 1) * (2 * (2 * m) : ℕ) : ℝ) *
      ((geo.mesh : ℝ) / geo.side) ^ 2 := by positivity
  have hmesh : 0 ≤ 4 * ((geo.mesh : ℝ) / geo.side) ^ 2 := by positivity
  have hA : 0 ≤ A := by
    unfold A physicalResamplingBudget
    linarith only [hgrid, hconn, hadd, hmesh]
  have hbound (d : WireEnd inside active)
      (hd : (physicalResamplingAnchor geo axis inside d.dart).cell ∈ square cellCenter m) :
      let a := physicalResamplingAnchor geo axis inside d.dart
      let L := PhysicalGrid.extend (cells geo inside) (fun z => u (.inl z)) axis
        (position geo axis geo.origin) ((geo.mesh : ℝ) / geo.side)
      match a.endpoint with
      | .free v => geo.weak * (u v - L a.cell) ^ 2 ≤ A
      | .fixed g => (g - L a.cell) ^ 2 ≤ (1 : ℝ) * A := by
    have h := physicalResamplingAnchor_link geo axis d u (square cellCenter m) hd
    dsimp only at h ⊢
    by_cases hi : d.dart.tail ∈ square center r
    · simp only [inside, physicalResamplingAnchor, reducedEndpoint, hi, dite_true, ite_true] at h ⊢
      exact h.trans (by unfold A physicalResamplingBudget; linarith only [hgrid, hadd, hmesh])
    · simp only [inside, physicalResamplingAnchor, reducedEndpoint, hi, dite_false, ite_false] at h ⊢
      exact h.trans (by unfold A physicalResamplingBudget; linarith only [hgrid, hconn, hadd])
  have h := localChangedWire_energy_le (fun _ : Unit => w) u (fun z => u (.inl z))
    (cells geo inside) axis (position geo axis geo.origin) ((geo.mesh : ℝ) / geo.side)
    cellCenter m (fun _ => a₀) (fun _ => b₀) (pointError := 1) hweak hA
    (fun _ => rfl) (fun _ => rfl)
    (fun _ => by
      change reducedWireWeight inside a.dart (a.other ω).dart ≤ 1
      unfold reducedWireWeight
      split_ifs <;> norm_num)
    (fun _ => ⟨ha, hb⟩)
    (by
      change 2 * regionalResamplingGridEnergy geo axis inside cellCenter m u + _ ≤ A
      unfold A physicalResamplingBudget
      linarith only [hconn, hmesh])
    (fun _ p hp => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with rfl | rfl
      · by_cases hi : a.dart.tail ∈ inside <;>
          simpa [a₀, physicalResamplingAnchor, reducedEndpoint, hi] using hbound a ha
      · by_cases hi : (a.other ω).dart.tail ∈ inside <;>
          simpa [b₀, physicalResamplingAnchor, reducedEndpoint, hi] using hbound (a.other ω) hb)
  simpa [energy, Fintype.card_unit, w, a₀, b₀, physicalResamplingAnchor, Wire.step] using h

/-- The Euler comparison may omit exactly the changed keys of zero weight. -/
theorem physicalChanged_energy_eq_support {inside active₀ active₁ : Finset Vertex} (ω₀ ω₁ : Config)
    (pin : Dart → ℝ) (u : Vertex ⊕ inside → ℝ) :
    energy (fun k : ↥(reducedResamplingKeys inside active₀ ω₀ \ reducedResamplingKeys inside active₁ ω₁) =>
      reducedResamplingWire inside pin k.val) u =
    energy (fun k : reducedChangedSupport inside active₀ active₁ ω₀ ω₁ =>
      reducedResamplingWire inside pin k.val) u := by
  classical
  let K := reducedResamplingKeys inside active₀ ω₀ \ reducedResamplingKeys inside active₁ ω₁
  let supp := reducedChangedSupport inside active₀ active₁ ω₀ ω₁
  let f := fun k => (reducedResamplingWire (G := Vertex) inside pin k).weight * (reducedResamplingWire inside pin k).step u ^ 2
  change (∑ k : K, f k.val) = ∑ k : supp, f k.val
  rw [← Finset.sum_subtype K (fun _ => Iff.rfl), ← Finset.sum_subtype supp (fun _ => Iff.rfl)]
  symm
  apply Finset.sum_subset
  · intro k hk
    exact ((mem_reducedChangedSupport_iff (G := Vertex) pin).mp hk).1
  · intro k hk hn
    have hzero : (reducedResamplingWire (G := Vertex) inside pin k).weight = 0 := by
      apply le_antisymm _ (Wire.weight_nonneg _)
      exact le_of_not_gt fun hp => hn ((mem_reducedChangedSupport_iff pin).mpr ⟨hk, hp⟩)
    simp [f, hzero]

/-- For the two physical fields being resampled, the entire changed wire
energy on a common trial labeling is bounded by the actual local active
count times the deterministic physical grid budget. -/
theorem physicalChanged_energy_le_local_active_count {squareCenter boxCenter : Vertex} {r : ℕ}
    {active₀ active₁ changed : Finset Vertex} {ω₀ ω₁ : Config}
    (geo : Geometry) (axis : Bool) (hweak : 0 < geo.weak) (m : ℕ) (radius span : ℝ)
    (u : Vertex ⊕ square squareCenter r → ℝ)
    (hfield : ∀ x ∉ changed, ω₀ x = ω₁ x)
    (hactive : ∀ x ∉ changed, x ∈ active₀ ↔ x ∈ active₁)
    (hregion : ∀ x ∈ changed, dist boxCenter.toPoint x.toPoint ≤ radius)
    (hgood : ∀ a : WireEnd (square squareCenter r) active₀, ¬a.hasSpan ω₀ 0 1 span)
    (hmesh : radius + span ≤ (geo.mesh : ℝ) * (m : ℝ)) :
    let inside := square squareCenter r
    let region := inside.filter (fun x => dist boxCenter.toPoint x.toPoint ≤ radius + span)
    let z := PhysicalGrid.cellOf geo.origin geo.mesh boxCenter
    let B := physicalResamplingBudget geo axis inside z (m + 2) u
    energy (fun k : ↥(reducedResamplingKeys inside active₀ ω₀ \ reducedResamplingKeys inside active₁ ω₁) =>
      reducedResamplingWire inside (resamplingBoundaryLabel geo axis) k.val) u ≤
      (4 * ((active₀ ∩ region).card : ℝ)) *
        ((3 * (2 * (geo.weak⁻¹ + 1) + (6 * Real.log (((2 * (m + 2) : ℕ) : ℝ) + 1) + 24))) * B) := by
  dsimp only
  let inside := square squareCenter r
  let region := inside.filter (fun x => dist boxCenter.toPoint x.toPoint ≤ radius + span)
  let z := PhysicalGrid.cellOf geo.origin geo.mesh boxCenter
  let B := physicalResamplingBudget geo axis inside z (m + 2) u
  let pin := resamplingBoundaryLabel geo axis
  let K := reducedChangedSupport inside active₀ active₁ ω₀ ω₁
  let cap := (3 * (2 * (geo.weak⁻¹ + 1) + (6 * Real.log (((2 * (m + 2) : ℕ) : ℝ) + 1) + 24))) * B
  have hK : K.card ≤ 4 * (active₀ ∩ region).card :=
    reducedChangedSupport_card_le boxCenter.toPoint radius span hfield hactive hregion hgood
      (fun x hx hd => Finset.mem_filter.mpr ⟨hx, hd⟩)
  have hlog : 0 ≤ Real.log (((2 * (m + 2) : ℕ) : ℝ) + 1) :=
    Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have hcap : 0 ≤ cap := by
    have hg : 0 ≤ regionalResamplingGridEnergy geo axis inside z (m + 2) u :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (Wire.weight_nonneg _) (sq_nonneg _)
    have hc : 0 ≤ regionalResamplingConnections geo (square z (m + 2)) u :=
      Finset.sum_nonneg fun _ _ => mul_nonneg geo.weak_nonneg (sq_nonneg _)
    unfold cap B physicalResamplingBudget
    positivity
  have hcost (k : K) : (reducedResamplingWire (G := Vertex) inside pin k.val).weight *
      (reducedResamplingWire inside pin k.val).step u ^ 2 ≤ cap := by
    have hk := ((mem_reducedChangedSupport_iff (G := Vertex) pin).mp k.property).1
    obtain ⟨a, ha, h₁, h₂⟩ := resampledChangedKey_local_endpoints boxCenter.toPoint radius span
      hfield hactive hregion hgood hk
    rw [← ha]
    exact physicalReducedKey_cost_le_local geo axis hweak ω₀ a z (m + 2) u
      (physicalResamplingAnchor_mem_cell_square geo axis inside boxCenter a.dart m (h₁.trans hmesh))
      (physicalResamplingAnchor_mem_cell_square geo axis inside boxCenter (a.other ω₀).dart m (h₂.trans hmesh))
  change energy (fun k : ↥(reducedResamplingKeys inside active₀ ω₀ \ reducedResamplingKeys inside active₁ ω₁) =>
    reducedResamplingWire inside pin k.val) u ≤ (4 * ((active₀ ∩ region).card : ℝ)) * cap
  rw [physicalChanged_energy_eq_support]
  calc
    _ ≤ ∑ _k : K, cap := Finset.sum_le_sum (fun k _ => hcost k)
    _ = (K.card : ℝ) * cap := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hK) hcap

/-- A uniform comparison of affine Dirichlet energies gives the same
comparison of their homogeneous quadratic parts. Applying the comparison
to opposite trial labels cancels all terms involving one boundary label. -/
theorem variationEnergy_le_of_uniform_energy_comparison {V E I : Type*} [Fintype E] [Fintype I]
    (C : Graph V E) (D : Graph V I) (K B : ℝ)
    (h : ∀ u : V → ℝ, energy D u ≤ K * energy C u + B) (f : V → ℝ) :
    variationEnergy D f ≤ K * variationEnergy C f := by
  by_contra! hn
  let gap := variationEnergy D f - K * variationEnergy C f
  let base := K * energy C (fun _ => 0) + B - energy D (fun _ => 0)
  have hg : 0 < gap := sub_pos.mpr hn
  let t := Real.sqrt ((|base| + 1) / gap)
  have ht : t ^ 2 * gap = |base| + 1 := by
    change (Real.sqrt _) ^ 2 * gap = _
    rw [Real.sq_sqrt (div_nonneg (by positivity) hg.le), div_mul_cancel₀ _ hg.ne']
  have hp := h (fun v => 0 + t * f v)
  have hm := h (fun v => 0 + (-t) * f v)
  rw [energy_perturb, energy_perturb] at hp hm
  have hbase := le_abs_self base
  unfold gap base at ht hbase
  nlinarith only [hp, hm, ht, hbase]

theorem coarse_key_mem_of_incident (geo : Geometry) (inside : Finset Vertex)
    (k : PhysicalGrid.Key) (hk : k.1 ∈ cells geo inside ∨ PhysicalGrid.head k ∈ cells geo inside) :
    k ∈ keys geo inside := by
  rcases hk with hl | hr
  · exact Finset.mem_biUnion.mpr ⟨k.1, hl, by
      rcases k with ⟨x, b⟩
      cases b <;> simp [incidentKeys]⟩
  · exact Finset.mem_biUnion.mpr ⟨PhysicalGrid.head k, hr, by
      rcases k with ⟨⟨x, y⟩, b⟩
      cases b <;> simp [PhysicalGrid.head, incidentKeys]⟩

private theorem regionalResamplingGridEnergy_le (geo : Geometry) (axis : Bool)
    (inside : Finset Vertex) (cellCenter : Vertex) (m : ℕ) (u : Vertex ⊕ inside → ℝ) :
    regionalResamplingGridEnergy geo axis inside cellCenter m u ≤
      energy (physicalResamplingCoarse (inside := inside) geo axis) (fun z => u (.inl z)) := by
  let cost := fun k =>
    let w := PhysicalGrid.coarseWire (cells geo inside) axis (position geo axis geo.origin)
      ((geo.mesh : ℝ) / geo.side) k
    w.weight * w.step (fun z => u (.inl z)) ^ 2
  change ∑ k ∈ localCoarseWireKeys cellCenter (5 * m), cost k ≤ ∑ k : GridWire geo inside, cost k.val
  rw [← Finset.sum_subtype (keys geo inside) (fun _ => Iff.rfl)]
  rw [← show ∑ k ∈ (localCoarseWireKeys cellCenter (5 * m)).filter
      (fun k => k ∈ keys geo inside), cost k = ∑ k ∈ localCoarseWireKeys cellCenter (5 * m), cost k from by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro k hk hnot
    have hmiss : k ∉ keys geo inside := fun h => hnot (Finset.mem_filter.mpr ⟨hk, h⟩)
    have hf := not_or.mp (mt (coarse_key_mem_of_incident geo inside k) hmiss)
    simp [cost, PhysicalGrid.coarseWire, hf.1, hf.2]]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => (Finset.mem_filter.mp hk).2)
    (fun _ _ _ => mul_nonneg (Wire.weight_nonneg _) (sq_nonneg _))

/-- The regional physical budget is at most twice the common base energy
plus its explicit grid extension cost. This comparison is uniform in the
trial labels, allowing the homogeneous comparison without a boundary term. -/
theorem physicalResamplingBudget_le_global_base (geo : Geometry) (axis : Bool)
    (inside : Finset Vertex) (cellCenter : Vertex) (m : ℕ) (u : Vertex ⊕ inside → ℝ) :
    physicalResamplingBudget geo axis inside cellCenter m u ≤
      2 * energy (fullResamplingBase (physicalResamplingCoarse (inside := inside) geo axis)
        (fun a : inside => PhysicalGrid.cellOf geo.origin geo.mesh a.val) geo.weak geo.weak_nonneg) u +
      ((2 * ((2 * (2 * m) : ℕ) + 1) * (2 * (2 * m) : ℕ) : ℝ) + 4) * ((geo.mesh : ℝ) / geo.side) ^ 2 := by
  let G := fullResamplingBase (physicalResamplingCoarse (inside := inside) geo axis)
    (fun a : inside => PhysicalGrid.cellOf geo.origin geo.mesh a.val) geo.weak geo.weak_nonneg
  let charge := fun a : inside => geo.weak * (u (.inr a) - u (.inl (PhysicalGrid.cellOf geo.origin geo.mesh a.val))) ^ 2
  have hon : ∀ a, 0 ≤ charge a := fun _ => mul_nonneg geo.weak_nonneg (sq_nonneg _)
  have hc : regionalResamplingConnections geo (square cellCenter m) u ≤ ∑ a : inside, charge a :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun a _ _ => hon a)
  have hC : 0 ≤ ∑ a : inside, charge a := Finset.sum_nonneg fun a _ => hon a
  have hG := regionalResamplingGridEnergy_le geo axis inside cellCenter m u
  have heq : energy G u = energy (physicalResamplingCoarse (inside := inside) geo axis) (fun z => u (.inl z)) + ∑ a : inside, charge a := by
    simp only [energy, Fintype.sum_sum_type]
    congr 1
    · apply Finset.sum_congr rfl
      intro k _
      change (embedResamplingWire Sum.inl (physicalResamplingCoarse geo axis k)).weight *
        (embedResamplingWire Sum.inl (physicalResamplingCoarse geo axis k)).step u ^ 2 = _
      rw [embedResamplingWire_weight, embedResamplingWire_step]
      rfl
  change physicalResamplingBudget geo axis inside cellCenter m u ≤ 2 * energy G u + _
  rw [heq, add_mul]
  unfold physicalResamplingBudget
  linarith only [hc, hC, hG]

/-- The old changed wires' homogeneous energy is controlled by the actual
common base, with no pin extension cost. This applies to the difference
of the two physical minimizers used in the subtracted Euler equations. -/
theorem physicalChanged_variation_le_common_base {squareCenter boxCenter : Vertex} {r : ℕ}
    {active₀ active₁ changed : Finset Vertex} {ω₀ ω₁ : Config}
    (geo : Geometry) (axis : Bool) (hweak : 0 < geo.weak) (m : ℕ) (radius span : ℝ)
    (f : Vertex ⊕ square squareCenter r → ℝ)
    (hfield : ∀ x ∉ changed, ω₀ x = ω₁ x)
    (hactive : ∀ x ∉ changed, x ∈ active₀ ↔ x ∈ active₁)
    (hregion : ∀ x ∈ changed, dist boxCenter.toPoint x.toPoint ≤ radius)
    (hgood : ∀ a : WireEnd (square squareCenter r) active₀, ¬a.hasSpan ω₀ 0 1 span)
    (hmesh : radius + span ≤ (geo.mesh : ℝ) * (m : ℝ)) :
    let inside := square squareCenter r
    let region := inside.filter (fun x => dist boxCenter.toPoint x.toPoint ≤ radius + span)
    let C := fullResamplingBase (physicalResamplingCoarse (inside := inside) geo axis)
      (fun a : inside => PhysicalGrid.cellOf geo.origin geo.mesh a.val) geo.weak geo.weak_nonneg
    let D := fun k : ↥(reducedResamplingKeys inside active₀ ω₀ \ reducedResamplingKeys inside active₁ ω₁) =>
      reducedResamplingWire (G := Vertex) inside (resamplingBoundaryLabel geo axis) k.val
    variationEnergy D f ≤
      (8 * ((active₀ ∩ region).card : ℝ) *
        (3 * (2 * (geo.weak⁻¹ + 1) + (6 * Real.log (((2 * (m + 2) : ℕ) : ℝ) + 1) + 24)))) *
        variationEnergy C f := by
  dsimp only
  let inside := square squareCenter r
  let region := inside.filter (fun x => dist boxCenter.toPoint x.toPoint ≤ radius + span)
  let z := PhysicalGrid.cellOf geo.origin geo.mesh boxCenter
  let C := fullResamplingBase (physicalResamplingCoarse (inside := inside) geo axis)
    (fun a : inside => PhysicalGrid.cellOf geo.origin geo.mesh a.val) geo.weak geo.weak_nonneg
  let D := fun k : ↥(reducedResamplingKeys inside active₀ ω₀ \ reducedResamplingKeys inside active₁ ω₁) =>
    reducedResamplingWire (G := Vertex) inside (resamplingBoundaryLabel geo axis) k.val
  let K := (4 * ((active₀ ∩ region).card : ℝ)) *
    (3 * (2 * (geo.weak⁻¹ + 1) + (6 * Real.log (((2 * (m + 2) : ℕ) : ℝ) + 1) + 24)))
  let extra : ℝ := ((2 * ((2 * (2 * (m + 2)) : ℕ) + 1) * (2 * (2 * (m + 2)) : ℕ) : ℝ) + 4) *
    ((geo.mesh : ℝ) / geo.side) ^ 2
  have hk : 0 ≤ K := by
    have hlog : 0 ≤ Real.log (((2 * (m + 2) : ℕ) : ℝ) + 1) :=
      Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _))
    unfold K
    positivity
  have h (u : Vertex ⊕ inside → ℝ) : energy D u ≤ (2 * K) * energy C u + K * extra := by
    calc
      _ ≤ K * physicalResamplingBudget geo axis inside z (m + 2) u := by
        rw [mul_assoc]
        exact physicalChanged_energy_le_local_active_count geo axis hweak m radius span u
          hfield hactive hregion hgood hmesh
      _ ≤ K * (2 * energy C u + extra) := mul_le_mul_of_nonneg_left
        (physicalResamplingBudget_le_global_base geo axis inside z (m + 2) u) hk
      _ = _ := by ring
  convert variationEnergy_le_of_uniform_energy_comparison C D (2 * K) (K * extra) h f using 1
  unfold K
  ring

end Lorentz.Transport
