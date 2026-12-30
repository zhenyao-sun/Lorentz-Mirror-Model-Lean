module

public import Lorentz.Transport.PhysicalEnergy

@[expose] public section

namespace Lorentz.Transport

open Function Network Exposure ExposedWire

variable {inside active : Finset Vertex}

/-- The last dart of a frozen exposed wire is the first stop in any
completed physical field agreeing on the spliced interior. -/
theorem depth_wire_lastDart_of_firstStop (ω η : Config) (a : WireEnd inside active) (k : ℕ)
    (hfield : ∀ x ∈ spliceInterior inside active, ω x = η x)
    (hbefore : ∀ j < k, ((successor η)^[j] a.dart).head ∈ spliceInterior inside active)
    (hstop : ((successor η)^[k] a.dart).head ∉ spliceInterior inside active) :
    a.lastDart ω = (successor η)^[k] a.dart := by
  have hlast : a.lastDart ω = a.lastDart η := by
    have he := congrArg WireEnd.dart (other_agree_inactive a hfield)
    change (a.lastDart ω).reverse = (a.lastDart η).reverse at he
    simpa using congrArg Dart.reverse he
  rw [hlast, WireEnd.lastDart]
  split
  · rename_i hin
    let s : CutStub (spliceInterior inside active) := ⟨a.dart, hin, a.atStop⟩
    have hk : s.exitIndex η = k := by
      apply le_antisymm
      · unfold CutStub.exitIndex
        exact Nat.find_min' (s.exists_exit η) hstop
      · exact le_of_not_gt (fun h => s.head_exitIndex η (hbefore _ h))
    change (successor η)^[s.exitIndex η] a.dart = _
    rw [hk]
  · rename_i hn
    have hk : k = 0 := by
      by_contra! hc
      exact hn (by simpa using hbefore 0 (Nat.pos_of_ne_zero hc))
    simp [hk]

/-- An interior active arrival found by the physical scan is the very same
incoming named wire as the stopped walk uses. The scan may start in the
interior of that wire, between its exposed endpoints. -/
theorem depthIncomingIncidence_eq_of_lastDart (ω : Config)
    (d : Incidence (Wires inside active ω)) (e : Dart) (he : e.head ∈ inside ∩ active)
    (h : (endEquiv ω d).lastDart ω = e) : depthIncomingIncidence ω e he = d := by
  unfold depthIncomingIncidence
  apply (endEquiv ω).injective
  rw [Equiv.apply_symm_apply]
  have hend : depthHeadEnd e he = (endEquiv ω d).other ω := by
    apply WireEnd.dart_injective
    change e.reverse = ((endEquiv ω d).lastDart ω).reverse
    rw [h]
  rw [hend, WireEnd.other_other]

/-- A fresh physical arrival followed by a stretch through spliced sites
and then another active arrival gives exactly one step of the contracted
network, including the updated set of previously read active heads. -/
theorem depthIncomingIncidence_step_eq_of_next_active (ω η : Config)
    (hfield : ∀ x ∈ spliceInterior inside active, ω x = η x)
    (e : Dart) (he : e.head ∈ inside ∩ active)
    (seen : Finset (ExposedVertex inside active)) (hfresh : Sum.inl ⟨e.head, he⟩ ∉ seen)
    (k : ℕ) (hbefore : ∀ j < k, ((successor η)^[j + 1] e).head ∈ spliceInterior inside active)
    (hn : ((successor η)^[k + 1] e).head ∈ inside ∩ active) :
    (portTrace ω).trace.step ⟨depthIncomingIncidence ω e he, seen⟩ (completionColors η) =
      ⟨depthIncomingIncidence ω ((successor η)^[k + 1] e) hn, insert (Sum.inl ⟨e.head, he⟩) seen⟩ := by
  let s : TraceNetwork.State (ExposedVertex inside active) (Incidence (Wires inside active ω)) :=
    ⟨depthIncomingIncidence ω e he, seen⟩
  let next := (portTrace ω).trace.step s (completionColors η)
  have hnext : (endEquiv ω next.dart).dart = successor η e :=
    depthIncomingIncidence_fresh_step ω η e he seen hfresh
  have hstop : ((successor η)^[k] (endEquiv ω next.dart).dart).head ∉ spliceInterior inside active := by
    rw [hnext, ← iterate_succ_apply]
    exact fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp hn).2
  have hinter (j : ℕ) (hj : j < k) :
      ((successor η)^[j] (endEquiv ω next.dart).dart).head ∈ spliceInterior inside active := by
    rw [hnext, ← iterate_succ_apply]
    exact hbefore j hj
  have hlast := depth_wire_lastDart_of_firstStop ω η (endEquiv ω next.dart) k hfield hinter hstop
  rw [hnext, ← iterate_succ_apply] at hlast
  have hd := (depthIncomingIncidence_eq_of_lastDart ω next.dart _ hn hlast).symm
  have hf : (portTrace ω).trace.freshHead s = some (Sum.inl ⟨e.head, he⟩) := by
    simp [s, TraceNetwork.freshHead, ExposedWire.portTrace, ExposedWire.activeHead,
      depthIncomingIncidence_arrive ω e he, hfresh]
  have hseen : next.seen = insert (Sum.inl ⟨e.head, he⟩) seen := by
    simp [next, TraceNetwork.step, TraceNetwork.advance, hf, s]
  change next = _
  exact congrArg₂ TraceNetwork.State.mk hd hseen

/-- This registration uses the actual completed physical head darts and
remembers the pre-hit heads. Consecutive physical arrivals across inactive
sites are exactly the fresh steps of the contracted exposure graph. -/
theorem depth_run_eq_of_physical_arrivals (ω η : Config)
    (hfield : ∀ x ∈ spliceInterior inside active, ω x = η x)
    (n : ℕ) (hit : Fin (n + 1) → Dart) (hin : ∀ j, (hit j).head ∈ inside ∩ active)
    (seen : Finset (ExposedVertex inside active))
    (hfresh : ∀ j, (Sum.inl ⟨(hit j).head, hin j⟩ : ExposedVertex inside active) ∉ seen)
    (hdistinct : Function.Injective (fun j => (hit j).head))
    (gap : Fin n → ℕ)
    (hnext : ∀ j : Fin n, hit j.succ = (successor η)^[gap j + 1] (hit j.castSucc))
    (hbetween : ∀ (j : Fin n) k, k < gap j →
      ((successor η)^[k + 1] (hit j.castSucc)).head ∈ spliceInterior inside active) :
    let head (j : Fin (n + 1)) : ExposedVertex inside active := Sum.inl ⟨(hit j).head, hin j⟩
    let start : TraceNetwork.State (ExposedVertex inside active) (Incidence (Wires inside active ω)) :=
      ⟨depthIncomingIncidence ω (hit 0) (hin 0), seen⟩
    ∀ j : Fin (n + 1),
      let state := (portTrace ω).trace.run start (completionColors η) j.val
      state.dart = depthIncomingIncidence ω (hit j) (hin j) ∧
        state.seen = seen ∪ ((Finset.univ.filter (fun l : Fin (n + 1) => l < j)).image head) ∧
        (portTrace ω).trace.freshHead state = some (head j) := by
  classical
  dsimp only
  let head (j : Fin (n + 1)) : ExposedVertex inside active := Sum.inl ⟨(hit j).head, hin j⟩
  let start : TraceNetwork.State (ExposedVertex inside active) (Incidence (Wires inside active ω)) :=
    ⟨depthIncomingIncidence ω (hit 0) (hin 0), seen⟩
  let run := (portTrace ω).trace.run start (completionColors η)
  let viewed (j : Fin (n + 1)) := seen ∪ ((Finset.univ.filter (fun l : Fin (n + 1) => l < j)).image head)
  have hhead : Function.Injective head := by
    intro j l h
    exact hdistinct (congrArg Subtype.val (Sum.inl.inj h))
  have hnew (j : Fin (n + 1)) : head j ∉ viewed j := by
    intro hm
    rcases Finset.mem_union.mp hm with hs | hs
    · exact hfresh j hs
    · obtain ⟨k, hk, hh⟩ := Finset.mem_image.mp hs
      obtain rfl := hhead hh
      exact (lt_irrefl _) (Finset.mem_filter.mp hk).2
  have hstep (j : Fin n) : viewed j.succ = insert (head j.castSucc) (viewed j.castSucc) := by
    have hfilter : (Finset.univ.filter (fun l : Fin (n + 1) => l < j.succ)) =
        insert j.castSucc (Finset.univ.filter (fun l : Fin (n + 1) => l < j.castSucc)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      change k.val < j.val + 1 ↔ k = j.castSucc ∨ k.val < j.val
      constructor
      · intro hk
        by_cases he : k.val = j.val
        · exact Or.inl (Fin.ext he)
        · exact Or.inr (by omega)
      · rintro (rfl | hk)
        · exact Nat.lt_succ_self _
        · omega
    simp only [viewed, hfilter, Finset.image_insert]
    ext v
    simp only [Finset.mem_union, Finset.mem_insert]
    tauto
  have hrun (j : Fin (n + 1)) : run j.val = ⟨depthIncomingIncidence ω (hit j) (hin j), viewed j⟩ := by
    induction j using Fin.induction with
    | zero =>
      change start = _
      simp [start, viewed]
    | succ j ih =>
      change (portTrace ω).trace.step (run j.castSucc.val) (completionColors η) = _
      rw [ih, hstep j]
      have he := depthIncomingIncidence_step_eq_of_next_active ω η hfield (hit j.castSucc) (hin j.castSucc)
        (viewed j.castSucc) (hnew j.castSucc) (gap j) (hbetween j) (hnext j ▸ hin j.succ)
      have haux (a b : Dart) (ha : a.head ∈ inside ∩ active) (hb : b.head ∈ inside ∩ active)
          (hab : a = b) : depthIncomingIncidence ω a ha = depthIncomingIncidence ω b hb := by
        cases hab
        rfl
      rw [← haux (hit j.succ) _ (hin j.succ) _ (hnext j)] at he
      exact he
  intro j
  change (run j.val).dart = _ ∧ (run j.val).seen = viewed j ∧
    (portTrace ω).trace.freshHead (run j.val) = some (head j)
  rw [hrun j]
  refine ⟨rfl, rfl, ?_⟩
  simp [TraceNetwork.freshHead, ExposedWire.portTrace, ExposedWire.activeHead,
    depthIncomingIncidence_arrive ω (hit j) (hin j), show Sum.inl ⟨(hit j).head, hin j⟩ ∉ viewed j from hnew j, head]

/-- The pre-depth memory projected onto the actual active energy vertices. -/
noncomputable def depthInitialMemory (inside active memory : Finset Vertex) :
    Finset (ExposedVertex inside active) := by
  classical
  exact ((inside ∩ active).attach.filter fun a => a.val ∈ memory).image Sum.inl

theorem active_mem_depthInitialMemory_iff (memory : Finset Vertex) (a : ↥(inside ∩ active)) :
    (Sum.inl a : ExposedVertex inside active) ∈ depthInitialMemory inside active memory ↔
      a.val ∈ memory := by
  classical
  simp [depthInitialMemory]

/-- Every registered arrival on a completed physical cut stub is the exact
fresh head of the contracted network run, with the actual pre-depth memory.
All intermediate first-stop certificates come from the physical scanner. -/
theorem depthFreshHeads_replay_cutStub {cut : Finset Vertex} (stub : CutStub cut)
    (ω η : Config) (depth : Geometry.CutLine) (region : Set Point)
    (hfield : ∀ x ∈ spliceInterior inside active, ω x = η x) (window : Finset Vertex)
    (hwindow : window ⊆ inside) (cap n : ℕ)
    (hlen : (depthFreshHeads depth region active window cap (stub.trace η)).length = n + 1) :
    let out := depthFreshHeads depth region active window cap (stub.trace η)
    let hit (j : Fin (n + 1)) := out[j.val]'(by simpa only [out, hlen] using j.isLt)
    let hin (j : Fin (n + 1)) : (hit j).head ∈ inside ∩ active := by
      have h := Finset.mem_inter.mp
        ((depthFreshHeads_trace_properties depth region active window cap (stub.trace η)).2.2.2
          (hit j) (List.getElem_mem _))
      exact Finset.mem_inter.mpr ⟨hwindow h.2, h.1⟩
    let head (j : Fin (n + 1)) : ExposedVertex inside active := Sum.inl ⟨(hit j).head, hin j⟩
    let memory := depthInitialMemory inside active (depthPreHitHeads depth active (stub.trace η))
    let start : TraceNetwork.State (ExposedVertex inside active) (Incidence (Wires inside active ω)) :=
      ⟨depthIncomingIncidence ω (hit 0) (hin 0), memory⟩
    ∀ j : Fin (n + 1),
      let state := (portTrace ω).trace.run start (completionColors η) j.val
      state.dart = depthIncomingIncidence ω (hit j) (hin j) ∧
        state.seen = memory ∪ ((Finset.univ.filter (fun l : Fin (n + 1) => l < j)).image head) ∧
        (portTrace ω).trace.freshHead state = some (head j) := by
  classical
  intro out hit hin head memory start
  have hlen' : out.length = n + 1 := hlen
  have hadj := depthFreshHeads_adjacent η depth region active window cap (stub.trace η) (stub.trace_follows η)
  change (∀ e ∈ out, e.head ∉ depthPreHitHeads depth active (stub.trace η)) ∧
    (∀ i (hi : i + 1 < out.length), ∃ k : ℕ,
      out[i + 1] = (successor η)^[k + 1] out[i] ∧
      ∀ j < k, ((successor η)^[j + 1] out[i]).head ∈ spliceInterior window active) at hadj
  have hfresh (j : Fin (n + 1)) : head j ∉ memory := by
    have hmem := active_mem_depthInitialMemory_iff (depthPreHitHeads depth active (stub.trace η)) ⟨(hit j).head, hin j⟩
    exact fun h => hadj.1 (hit j) (List.getElem_mem _) (hmem.mp h)
  have hnodup : (out.map Dart.head).Nodup :=
    (depthFreshHeads_trace_properties depth region active window cap (stub.trace η)).2.1
  have hdistinct : Function.Injective (fun j : Fin (n + 1) => (hit j).head) := by
    intro i j h
    have hi : i.val < (out.map Dart.head).length := by simpa [hlen'] using i.isLt
    have hj : j.val < (out.map Dart.head).length := by simpa [hlen'] using j.isLt
    have hf := List.nodup_iff_injective_getElem.mp hnodup
    have h' : (out.map Dart.head)[i.val]'hi = (out.map Dart.head)[j.val]'hj := by
      simpa only [List.getElem_map, hit] using h
    exact Fin.ext (congrArg (fun k : Fin (out.map Dart.head).length => k.val)
      (hf (a₁ := ⟨i.val, hi⟩) (a₂ := ⟨j.val, hj⟩) h'))
  have hsteps (j : Fin n) : ∃ k : ℕ, hit j.succ = (successor η)^[k + 1] (hit j.castSucc) ∧
      ∀ i < k, ((successor η)^[i + 1] (hit j.castSucc)).head ∈ spliceInterior inside active := by
    obtain ⟨k, hk, hgap⟩ := hadj.2 j.val (by have := j.isLt; omega)
    refine ⟨k, hk, fun i hi => ?_⟩
    have h := Finset.mem_sdiff.mp (hgap i hi)
    exact Finset.mem_sdiff.mpr ⟨hwindow h.1, h.2⟩
  choose gap hnext hbetween using hsteps
  exact depth_run_eq_of_physical_arrivals ω η hfield n hit hin memory hfresh hdistinct gap hnext hbetween

section EnergyBias

open Network.PhysicalEnergy

private noncomputable def activeEnergyTest (a : Active inside active) : LabelVertex inside active → ℝ :=
  open Classical in fun v => if v = .inl (.inl a) then 1 else 0

/-- The actual energy minimizer cancels the ordinary divergence at an
active head against the current in its single weak connection. -/
theorem physicalMinimizer_active_divergence (geo : Geometry) (axis : Bool) (ω : Config)
    (a : Active inside active) :
    let u := minimizer (inside := inside) (active := active) geo axis ω
    (ExposedWire.exterior ω).divergence (fun v => u (.inl v)) (.inl a) =
      -geo.weak * (u (.inl (.inl a)) - u (.inr (PhysicalGrid.cellOf geo.origin geo.mesh a.val))) := by
  classical
  dsimp only
  let u := minimizer (inside := inside) (active := active) geo axis ω
  let f := activeEnergyTest a
  let G := ExposedWire.exterior (inside := inside) (active := active) ω
  have h := minimizer_harmonic (inside := inside) (active := active) geo axis ω f
  rw [PhysicalEnergy.graph, firstVariation_join, firstVariation_join] at h
  have hord : firstVariation (ordinaryBlock geo axis ω) u f =
      G.divergence (fun v => u (.inl v)) (.inl a) := by
    unfold firstVariation Exterior.divergence
    rw [Fintype.sum_prod_type, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro e _
    have he₀ : ordinaryBlock geo axis ω (e, 0) =
        Wire.unit (.inl (tailVertex ω e)) (.inl (headVertex ω e)) := by simp [ordinaryBlock]
    have he₁ : ordinaryBlock geo axis ω (e, 1) = penalty geo axis (tailVertex ω e) := by
      simp [ordinaryBlock]
    have he₂ : ordinaryBlock geo axis ω (e, 2) = penalty geo axis (headVertex ω e) := by
      simp [ordinaryBlock]
    have hp (v : ExposedVertex inside active) : (penalty geo axis v).drop f = 0 := by
      cases v <;> simp [penalty, Wire.drop, Endpoint.variation, f, activeEnergyTest]
    rw [Fin.sum_univ_three, he₀, he₁, he₂, hp, hp]
    simp only [mul_zero, add_zero, Wire.unit, Wire.step, Wire.drop, Endpoint.label, Endpoint.variation,
      one_mul, f, activeEnergyTest, Sum.inl.injEq]
    let δ := u (.inl (tailVertex ω e)) - u (.inl (headVertex ω e))
    change δ * ((if tailVertex ω e = .inl a then 1 else 0) -
      (if headVertex ω e = .inl a then 1 else 0)) =
      (if tailVertex ω e = .inl a then δ else 0) - (if headVertex ω e = .inl a then δ else 0)
    split_ifs <;> ring
  have hgrid : firstVariation (grid geo axis) u f = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    have hk : (grid geo axis k).drop f = 0 := by
      show (mapWire Sum.inr (physicalResamplingCoarse (inside := inside) geo axis k)).drop f = 0
      generalize physicalResamplingCoarse (inside := inside) geo axis k = e
      rcases e with ⟨p, q, w, hw⟩
      cases p <;> cases q <;> simp [mapWire, mapEndpoint, Wire.drop, Endpoint.variation, f, activeEnergyTest]
    simp [hk]
  have hconn : firstVariation (connection geo) u f =
      geo.weak * (u (.inl (.inl a)) - u (.inr (PhysicalGrid.cellOf geo.origin geo.mesh a.val))) := by
    unfold firstVariation
    rw [Finset.sum_eq_single a]
    · simp [connection, Wire.drop, Wire.step, Endpoint.label, Endpoint.variation, f, activeEnergyTest]
    · intro b _ hba
      simp [connection, Wire.drop, Endpoint.variation, f, activeEnergyTest, hba]
    · simp
  change firstVariation (ordinaryBlock geo axis ω) u f + firstVariation (grid geo axis) u f +
    firstVariation (connection geo) u f = 0 at h
  rw [hord, hgrid, hconn, add_zero] at h
  change G.divergence (fun v => u (.inl v)) (.inl a) = _
  linarith only [h]

/-- The predictable bias of a fresh step is determined by its head alone.
On the physical minimizer it is half of the weak-connection current. -/
theorem physicalMinimizer_depthStepDrift (geo : Geometry) (axis : Bool) (ω : Config)
    (s : TraceNetwork.State (ExposedVertex inside active) (Incidence (Wires inside active ω)))
    (a : Active inside active) (ha : (portTrace ω).trace.freshHead s = some (Sum.inl a)) :
    let u := minimizer (inside := inside) (active := active) geo axis ω
    (portTrace ω).stepDrift (fun v => u (.inl v)) s =
      geo.weak / 2 * (u (.inl (.inl a)) - u (.inr (PhysicalGrid.cellOf geo.origin geo.mesh a.val))) := by
  dsimp only
  have hv := (portTrace ω).head_vertex _ _ ((portTrace ω).fresh_head_is_head ha)
  rw [Exterior.PortTrace.stepDrift_eq_divergence, ha, ite_eq_right (by simp), hv,
    physicalMinimizer_active_divergence]
  ring

/-- The sum of squared depth-score biases uses only the weak-connection
part of the actual subtracted energy, with the exact `weak / 4` factor. -/
theorem physicalMinimizer_depthBias_sum_sq_le (geo : Geometry) (axis : Bool) (ω : Config) :
    let u := minimizer (inside := inside) (active := active) geo axis ω
    (∑ a : Active inside active, (geo.weak / 2 *
      (u (.inl (.inl a)) - u (.inr (PhysicalGrid.cellOf geo.origin geo.mesh a.val)))) ^ 2) ≤
      geo.weak / 4 * subtracted geo axis ω u := by
  dsimp only
  let u := minimizer (inside := inside) (active := active) geo axis ω
  have he : energy (connection geo) u ≤ subtracted geo axis ω u := by
    rw [subtracted_eq]
    exact le_add_of_nonneg_left (add_nonneg
      (Finset.sum_nonneg fun e _ => wire_remainder_nonneg geo axis ω u e) (energy_nonneg _ _))
  calc
    _ = geo.weak / 4 * energy (connection geo) u := by
      rw [energy, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      simp [connection, Wire.step, Endpoint.label]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left he (div_nonneg geo.weak_nonneg (by norm_num))

/-- A stopped fresh depth step charges exactly the ordinary physical star
of the actual minimizer, with the two ends of a loop counted separately. -/
theorem physicalMinimizer_depthStepStar (geo : Geometry) (axis : Bool) (ω : Config)
    (s : TraceNetwork.State (ExposedVertex inside active) (Incidence (Wires inside active ω)))
    (a : Active inside active) (ha : (portTrace ω).trace.freshHead s = some (Sum.inl a)) :
    let u := minimizer (inside := inside) (active := active) geo axis ω
    (portTrace ω).stepStar (fun v => u (.inl v)) s = activeStar ω u a := by
  classical
  dsimp only
  have hv := (portTrace ω).head_vertex _ _ ((portTrace ω).fresh_head_is_head ha)
  rw [Exterior.PortTrace.stepStar_eq_incidenceSum, ha, ite_eq_right (by simp), hv,
    Fintype.sum_prod_type, activeStar]
  apply Finset.sum_congr rfl
  intro e _
  rw [Fintype.sum_bool]
  simp only [Exterior.depart, Exterior.arrive, Exterior.reverseDart, Bool.not_true, Bool.not_false,
    Bool.false_eq_true, ite_true, ite_false, stepSq, tailVertex, headVertex]
  by_cases h₁ : (exterior ω).head e = Sum.inl a <;>
    by_cases h₂ : (exterior ω).tail e = Sum.inl a <;> simp [h₁, h₂]
  ring

/-- Cost assigned before the head's pairing is sampled. It combines the
actual ordinary star and the squared predictable drift in each coordinate. -/
noncomputable def physicalDepthHeadCost (geo : Geometry) (ω : Config) (n : ℕ) (y : Vertex) : ℝ :=
  open Classical in
  if hy : y ∈ inside ∩ active then
    H geo ω ⟨y, hy⟩ + n * ∑ axis : Bool,
      let u := minimizer (inside := inside) (active := active) geo axis ω
      (geo.weak / 2 * (u (.inl (.inl ⟨y, hy⟩)) - u (.inr (PhysicalGrid.cellOf geo.origin geo.mesh y)))) ^ 2
  else 0

theorem physicalDepthHeadCost_nonneg (geo : Geometry) (ω : Config) (n : ℕ) (y : Vertex) :
    0 ≤ physicalDepthHeadCost (inside := inside) (active := active) geo ω n y := by
  classical
  unfold physicalDepthHeadCost
  split
  · apply add_nonneg _ (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    unfold H activeStar stepSq
    apply Finset.sum_nonneg
    intro axis _
    exact Finset.sum_nonneg fun _ _ => add_nonneg (by split <;> positivity) (by split <;> positivity)
  · exact le_rfl

theorem physicalDepthHeadCost_sum_active_le (geo : Geometry) (ω : Config) (n : ℕ) :
    (∑ y ∈ inside ∩ active, physicalDepthHeadCost (inside := inside) (active := active) geo ω n y) ≤
      (2 + (n : ℝ) * geo.weak / 4) * D (inside := inside) (active := active) geo ω := by
  classical
  let charge := physicalDepthHeadCost (inside := inside) (active := active) geo ω n
  change (∑ y ∈ inside ∩ active, charge y) ≤ _
  rw [Finset.sum_subtype (inside ∩ active) (fun _ => Iff.rfl)]
  have hcharge (a : Active inside active) : charge a.val = H geo ω a + n * ∑ axis : Bool,
      let u := minimizer (inside := inside) (active := active) geo axis ω
      (geo.weak / 2 * (u (.inl (.inl a)) - u (.inr (PhysicalGrid.cellOf geo.origin geo.mesh a.val)))) ^ 2 := by
    simp [charge, physicalDepthHeadCost, a.property]
  simp_rw [hcharge]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm (s := (Finset.univ : Finset (Active inside active)))]
  have hb := Finset.sum_le_sum (s := (Finset.univ : Finset Bool)) fun axis _ =>
    physicalMinimizer_depthBias_sum_sq_le (inside := inside) (active := active) geo axis ω
  rw [← Finset.mul_sum] at hb
  have hh := sum_H_le_two_D (inside := inside) (active := active) geo ω
  change _ ≤ _ at hb
  have hb' := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) n)
  unfold D at hh ⊢
  linarith only [hh, hb']

/-- The actual physical depth scans from the fixed cut stubs spend at most
four copies of the active-star and weak-connection bias budget. -/
theorem physicalDepthHeadCost_sum_over_stubs_le {cut : Finset Vertex}
    (geo : Geometry) (ω : Config) (depth : Geometry.CutLine) (region : Set Point) (n : ℕ) :
    let heads (a : CutStub cut) := ((depthFreshHeads depth region active (inside ∩ cut) n
      (a.trace ω)).map Dart.head).toFinset
    (∑ a, ∑ y ∈ heads a, physicalDepthHeadCost (inside := inside) (active := active) geo ω n y) ≤
      (8 + (n : ℝ) * geo.weak) * D (inside := inside) (active := active) geo ω := by
  classical
  dsimp only
  let charge := physicalDepthHeadCost (inside := inside) (active := active) geo ω n
  have hn := physicalDepthHeadCost_nonneg (inside := inside) (active := active) geo ω n
  have hsum := physicalDepthHeadCost_sum_active_le (inside := inside) (active := active) geo ω n
  rw [Finset.inter_comm] at hsum
  have hsub : active ∩ (inside ∩ cut) ⊆ active ∩ inside := by
    intro y hy
    exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hy).1,
      (Finset.mem_inter.mp (Finset.mem_inter.mp hy).2).1⟩
  have hclipped := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun y _ _ => hn y)
  refine (depthFreshHeads_total_charge_le (cut := cut) ω depth region active (inside ∩ cut) n charge hn).trans ?_
  exact (mul_le_mul_of_nonneg_left hclipped (by norm_num)).trans
    (by
      have h := mul_le_mul_of_nonneg_left hsum (by norm_num : 0 ≤ (4 : ℝ))
      convert h using 1
      ring)

end EnergyBias

end Lorentz.Transport
