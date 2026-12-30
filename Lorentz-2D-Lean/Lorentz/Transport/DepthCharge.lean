module

public import Lorentz.ExposureFresh
public import Lorentz.Transport.DepthPrefix
public import Lorentz.SupportingCycle
public import Lorentz.NetworkEndpoint

public section

namespace Lorentz.Transport

open Adaptive Exposure Function Geometry MeasureTheory Network ProbabilityTheory
open scoped ENNReal

private theorem uniformPairing_singleton (p : Pairing) :
    (uniformOn Set.univ : Measure Pairing) {p} = (3 : ℝ≥0∞)⁻¹ := by
  rw [uniformOn_univ, Measure.count_singleton, show Fintype.card Pairing = 3 by decide,
    Nat.cast_ofNat, one_div]

private theorem uniform_stopped_head {ι : Type*} [Fintype ι]
    (Q : StoppedSet (fun _ : ι => Pairing)) (x : ι → Pairing) (v : ι)
    (hv : v ∉ Q.sites x) (p : Pairing) :
    let μ := Measure.pi (fun _ : ι => (uniformOn Set.univ : Measure Pairing))
    let A : Set (ι → Pairing) := {z | Q.SameObservation x z}
    μ (A ∩ {z | z v = p}) = (3 : ℝ≥0∞)⁻¹ * μ A := by
  classical
  let ν : Measure Pairing := uniformOn Set.univ
  have : Nonempty Pairing := ⟨.straight⟩
  have : IsProbabilityMeasure ν := instIsProbabilityMeasure_uniformOn_univ
  let C (i : ι) : Set Pairing := if i ∈ Q.sites x then {x i} else Set.univ
  have hA : {z | Q.SameObservation x z} = Set.univ.pi C := by
    ext z
    simp only [Set.mem_ofPred_eq, StoppedSet.SameObservation, AgreeOn, Set.mem_pi,
      Set.mem_univ, forall_const]
    constructor
    · intro h i
      by_cases hi : i ∈ Q.sites x
      · simp [C, hi, (h i hi).symm]
      · simp [C, hi]
    · intro h i hi
      exact (by simpa [C, hi] using h i : z i = x i).symm
  have hB : {z | Q.SameObservation x z} ∩ {z | z v = p} =
      Set.univ.pi (Function.update C v {p}) := by
    rw [hA]
    ext z
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_const]
    constructor
    · rintro ⟨h, hz⟩ i
      by_cases hi : i = v
      · subst i
        simp [hz]
      · simpa [Function.update_of_ne hi] using h i
    · intro h
      have hz : z v = p := by simpa using h v
      refine ⟨fun i => ?_, hz⟩
      by_cases hi : i = v
      · subst i
        simp [C, hv]
      · simpa [Function.update_of_ne hi] using h i
  change (Measure.pi (fun _ : ι => ν)) ({z | Q.SameObservation x z} ∩ {z | z v = p}) =
    (3 : ℝ≥0∞)⁻¹ * (Measure.pi (fun _ : ι => ν)) {z | Q.SameObservation x z}
  rw [hB, hA, Measure.pi_pi, Measure.pi_pi]
  rw [← Finset.mul_prod_erase Finset.univ (fun i => ν (C i)) (Finset.mem_univ v),
    ← Finset.mul_prod_erase Finset.univ (fun i => ν (Function.update C v {p} i)) (Finset.mem_univ v)]
  have hνv : ν (C v) = 1 := by simp [C, hv]
  rw [Function.update_self, hνv, one_mul, show ν {p} = (3 : ℝ≥0∞)⁻¹ from uniformPairing_singleton p]
  apply congrArg ((3 : ℝ≥0∞)⁻¹ * ·)
  apply Finset.prod_congr rfl
  intro i hi
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

/-- The actual completed-output kernel gives an unread head each pairing
with mass one third after the physical pre-depth observation. This holds
jointly with every event of the remaining clocks, before selecting any
marked insertion records. -/
theorem freshKernel_depthPrefix_head {ι : Type*} [Fintype ι]
    (R : FreshExposureRecord ι) {cut : Finset Vertex} (a : CutStub cut) (depth : CutLine)
    (x : R.Filling) (v : R.nominal.hidden) (p : Pairing)
    (hv : v.val ∉ depthPrefixSites a depth (fill R.nominal.hidden R.test.field x))
    (B : Set (R.observation.Coordinate → ℝ)) :
    let Q := depthPrefixQuery a depth R.nominal.hidden R.test.field
    let A : Set R.Filling := {z | Q.SameObservation x z}
    let K := R.freshKernel R.observation.revealedVector
    K ((A ∩ {z | z v = p}) ×ˢ B) = (3 : ℝ≥0∞)⁻¹ * K (A ×ˢ B) := by
  intro Q A K
  have hQ : v ∉ Q.sites x := fun hm =>
    hv ((mem_depthPrefixQuery_sites a depth R.nominal.hidden R.test.field x v).mp hm)
  change R.freshKernel R.observation.revealedVector ((A ∩ {z | z v = p}) ×ˢ B) =
    (3 : ℝ≥0∞)⁻¹ * R.freshKernel R.observation.revealedVector (A ×ˢ B)
  rw [R.freshKernel_at_record, Measure.prod_prod, Measure.prod_prod]
  rw [show (Measure.pi (fun _ : R.nominal.hidden => (uniformOn Set.univ : Measure Pairing)))
      (A ∩ {z | z v = p}) = (3 : ℝ≥0∞)⁻¹ *
        (Measure.pi (fun _ : R.nominal.hidden => (uniformOn Set.univ : Measure Pairing))) A
    from uniform_stopped_head Q x v hQ p, mul_assoc]

section PhysicalCut

open ExposedWire

variable {inside active : Finset Vertex}

/-- Replaying the inactive segment from a named wire gives all of its
physical head darts up to and including its first active or terminal end. -/
theorem depth_wire_trace_of_firstStop (ω η : Config) (a : WireEnd inside active) (k : ℕ)
    (hfield : ∀ x ∈ spliceInterior inside active, ω x = η x)
    (hbefore : ∀ j < k, ((successor η)^[j] a.dart).head ∈ spliceInterior inside active)
    (hstop : ((successor η)^[k] a.dart).head ∉ spliceInterior inside active) :
    a.trace ω = List.ofFn (fun j : Fin (k + 1) => (successor η)^[j.val] a.dart) := by
  rw [a.trace_eq_of_agree_inactive hfield, WireEnd.trace]
  split
  · rename_i hin
    let s : CutStub (spliceInterior inside active) := ⟨a.dart, hin, a.atStop⟩
    have hk : s.exitIndex η = k := by
      apply le_antisymm
      · unfold CutStub.exitIndex
        exact Nat.find_min' (s.exists_exit η) hstop
      · exact le_of_not_gt (fun h => s.head_exitIndex η (hbefore _ h))
    change s.trace η = _
    simp [CutStub.trace, hk, s]
  · rename_i hn
    have hk : k = 0 := by
      by_contra! hc
      exact hn (by simpa using hbefore 0 (Nat.pos_of_ne_zero hc))
    subst k
    simp

private theorem depth_wire_trace_and_last (ω : Config) (a : WireEnd inside active) :
    ∃ k : ℕ, a.trace ω = List.ofFn (fun j : Fin (k + 1) => (successor ω)^[j.val] a.dart) ∧
      a.lastDart ω = (successor ω)^[k] a.dart := by
  classical
  by_cases hin : a.dart.head ∈ spliceInterior inside active
  · let s : CutStub (spliceInterior inside active) := ⟨a.dart, hin, a.atStop⟩
    exact ⟨s.exitIndex ω, by simp [WireEnd.trace, hin, CutStub.trace, s], by simp [WireEnd.lastDart, hin, s]⟩
  · exact ⟨0, by simp [WireEnd.trace, hin], by simp [WireEnd.lastDart, hin]⟩

private theorem depth_wire_last_mem_trace (ω : Config) (a : WireEnd inside active) :
    a.lastDart ω ∈ a.trace ω := by
  obtain ⟨k, htrace, hlast⟩ := depth_wire_trace_and_last ω a
  rw [htrace, hlast, List.mem_ofFn]
  exact ⟨⟨k, Nat.lt_succ_self k⟩, rfl⟩

/-- A contained ordinary wire starting immediately after an interior
arrival follows the same terminal stub through its last dart. -/
theorem depth_wire_last_mem_stub (ω η : Config) {cut : Finset Vertex} (stub : CutStub cut)
    (a : WireEnd inside active) (e : Dart)
    (hfield : ∀ x ∈ spliceInterior inside active, ω x = η x)
    (he : e ∈ stub.trace η) (hcut : e.head ∈ cut)
    (hnext : a.dart = successor η e) (hwire : ∀ d ∈ a.trace ω, d.head ∈ cut) :
    a.lastDart ω ∈ stub.trace η := by
  obtain ⟨k, htrace, hlast⟩ := depth_wire_trace_and_last η a
  have hlastEq : a.lastDart ω = a.lastDart η := by
    have he := congrArg WireEnd.dart (other_agree_inactive a hfield)
    change (a.lastDart ω).reverse = (a.lastDart η).reverse at he
    simpa using congrArg Dart.reverse he
  obtain ⟨i, hi, hpos⟩ := List.mem_iff_getElem.mp he
  rw [stub.trace_getElem] at hpos
  have hlt : i < stub.exitIndex η := by
    rw [CutStub.trace_length] at hi
    by_contra! h
    have hh : i = stub.exitIndex η := by omega
    apply stub.head_exitIndex η
    rwa [← hh, hpos]
  have hseg (j : ℕ) (hj : j ≤ k) : ((successor η)^[j + (i + 1)] stub.dart).head ∈ cut := by
    rw [iterate_add_apply, iterate_succ_apply', hpos, ← hnext]
    apply hwire
    rw [a.trace_eq_of_agree_inactive hfield, htrace, List.mem_ofFn]
    exact ⟨⟨j, Nat.lt_succ_of_le hj⟩, rfl⟩
  have hend : k + (i + 1) < stub.exitIndex η := by
    by_contra! hh
    let j := stub.exitIndex η - (i + 1)
    have hj : j ≤ k := by omega
    have hj' : j + (i + 1) = stub.exitIndex η := by omega
    exact stub.head_exitIndex η (hj' ▸ hseg j hj)
  have hfin : k + (i + 1) < (stub.trace η).length := by
    rw [CutStub.trace_length]
    omega
  rw [hlastEq, hlast]
  apply List.mem_iff_getElem.mpr
  refine ⟨k + (i + 1), hfin, ?_⟩
  rw [stub.trace_getElem, iterate_add_apply, iterate_succ_apply', hpos, hnext]

/-- The initial incoming wire can begin before the physical start or depth
line. Every later wire must reach the next head without leaving the cut. -/
def depthCutAccept (ω : Config) (cut : Finset Vertex)
    (initial d : Incidence (Wires inside active ω)) : Prop :=
  d = initial ∨ ∀ e ∈ ((endEquiv ω d).trace ω), e.head ∈ cut

/-- Stop at the arrival of the first wire that crosses the physical cut.
The transition from the last listed head still reaches its ordinary
neighbor and is counted in the endpoint martingale variance. -/
noncomputable def depthCutPortTrace (ω : Config) (cut : Finset Vertex)
    (initial : Incidence (Wires inside active ω)) : (exterior (inside := inside) (active := active) ω).PortTrace := by
  classical
  let T := portTrace (inside := inside) (active := active) ω
  refine
    { trace := { head := fun d => if depthCutAccept ω cut initial d then T.trace.head d else none
                 forward := T.trace.forward }
      head_vertex := ?_
      forward_injective := ?_
      forward_range := ?_ }
  all_goals
    intro d v h
    have h' : T.trace.head d = some v := by
      dsimp only at h
      split at h
      · exact h
      · contradiction
  · exact T.head_vertex d v h'
  · exact T.forward_injective d v h'
  · exact T.forward_range d v h'

theorem depthCutPortTrace_freshHead (ω : Config) (cut : Finset Vertex)
    (initial : Incidence (Wires inside active ω))
    (s : TraceNetwork.State (ExposedVertex inside active) (Incidence (Wires inside active ω))) :
    open Classical in
    (depthCutPortTrace ω cut initial).trace.freshHead s =
      if depthCutAccept ω cut initial s.dart then (portTrace ω).trace.freshHead s else none := by
  classical
  by_cases h : depthCutAccept ω cut initial s.dart <;> simp [TraceNetwork.freshHead, depthCutPortTrace, h]

/-- A fresh clipped read is an active head at the last physical dart of
the named incoming wire. -/
theorem depthCutFreshHead_lastDart (ω : Config) (cut : Finset Vertex)
    (initial : Incidence (Wires inside active ω))
    (s : TraceNetwork.State (ExposedVertex inside active) (Incidence (Wires inside active ω)))
    (v : ExposedVertex inside active)
    (h : (depthCutPortTrace ω cut initial).trace.freshHead s = some v) :
    ∃ ha : ((endEquiv ω s.dart).lastDart ω).head ∈ inside ∩ active,
      v = .inl ⟨((endEquiv ω s.dart).lastDart ω).head, ha⟩ := by
  classical
  have hr := (depthCutPortTrace ω cut initial).fresh_head_is_head h
  change (depthCutPortTrace ω cut initial).trace.head s.dart = some v at hr
  simp only [depthCutPortTrace] at hr
  split at hr
  · obtain ⟨a, harr, rfl⟩ := activeHead_eq_some ω s.dart v hr
    have he := (endVertex_eq_inl_iff ((endEquiv ω s.dart).other ω) a).mp
      ((arrive_exterior ω s.dart).symm.trans harr)
    change ((endEquiv ω s.dart).lastDart ω).head = a.val at he
    refine ⟨he.symm ▸ a.property, ?_⟩
    exact congrArg Sum.inl (Subtype.ext he.symm)
  · contradiction

/-- Terminal colors are dummy coordinates. Every transition uses only
the coloring of an active head. -/
theorem depthCut_run_congr_active (ω : Config) (cut : Finset Vertex)
    (s : TraceNetwork.State (ExposedVertex inside active) (Incidence (Wires inside active ω)))
    (color color' : ExposedVertex inside active → Fin 3)
    (hcolor : ∀ a : ↥(inside ∩ active), color (.inl a) = color' (.inl a)) (n : ℕ) :
    (depthCutPortTrace ω cut s.dart).trace.run s color n =
      (depthCutPortTrace ω cut s.dart).trace.run s color' n := by
  let T := depthCutPortTrace ω cut s.dart
  induction n with
  | zero => rfl
  | succ n ih =>
    let t := T.trace.run s color n
    change T.trace.step t color = T.trace.step (T.trace.run s color' n) color'
    rw [← ih]
    change T.trace.step t color = T.trace.step t color'
    cases h : T.trace.freshHead t with
    | none => simp [TraceNetwork.step, TraceNetwork.advance, h]
    | some v =>
      obtain ⟨a, rfl⟩ := depthCutFreshHead_lastDart ω cut s.dart t v h
      simp [TraceNetwork.step, chosenColor, h, hcolor]

theorem depthCutPortTrace_run_eq_until (ω : Config) (cut : Finset Vertex)
    (s : TraceNetwork.State (ExposedVertex inside active) (Incidence (Wires inside active ω)))
    (color : ExposedVertex inside active → Fin 3) (n : ℕ)
    (h : ∀ j < n, depthCutAccept ω cut s.dart ((portTrace ω).trace.run s color j).dart) :
    (depthCutPortTrace ω cut s.dart).trace.run s color n = (portTrace ω).trace.run s color n := by
  classical
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [TraceNetwork.run, TraceNetwork.run, ih (fun j hj => h j (Nat.lt_succ_of_lt hj))]
    simp only [TraceNetwork.step, TraceNetwork.advance, depthCutPortTrace_freshHead,
      h n (Nat.lt_succ_of_le (Nat.le_refl n)), ite_true]
    rfl

/-- Every live read of the cut-stopped network is on its actual physical
stub trace. In particular a run cannot charge a head beyond the cut. -/
theorem depthCutPortTrace_live_on_stub (ω η : Config) {cut : Finset Vertex} (stub : CutStub cut)
    (s : TraceNetwork.State (ExposedVertex inside active) (Incidence (Wires inside active ω)))
    (hfield : ∀ x ∈ spliceInterior inside active, ω x = η x)
    (hstart : (endEquiv ω s.dart).lastDart ω ∈ stub.trace η)
    (hstartCut : ((endEquiv ω s.dart).lastDart ω).head ∈ cut) (n : ℕ) :
    let T := depthCutPortTrace ω cut s.dart
    let state := T.trace.run s (completionColors η) n
    T.trace.freshHead state ≠ none →
      (endEquiv ω state.dart).lastDart ω ∈ stub.trace η ∧ ((endEquiv ω state.dart).lastDart ω).head ∈ cut := by
  classical
  let T := depthCutPortTrace ω cut s.dart
  let color := completionColors (inside := inside) (active := active) η
  have hgood (st : TraceNetwork.State (ExposedVertex inside active) (Incidence (Wires inside active ω)))
      (h : T.trace.freshHead st ≠ none) : depthCutAccept ω cut s.dart st.dart := by
    by_contra! hn
    exact h (by rw [depthCutPortTrace_freshHead, ite_eq_right hn])
  induction n with
  | zero => exact fun _ => ⟨hstart, hstartCut⟩
  | succ n ih =>
    let old := T.trace.run s color n
    let next := T.trace.step old color
    change T.trace.freshHead next ≠ none →
      (endEquiv ω next.dart).lastDart ω ∈ stub.trace η ∧ ((endEquiv ω next.dart).lastDart ω).head ∈ cut
    intro hn
    have ho : T.trace.freshHead old ≠ none := by
      intro hstop
      have he : next = old := by simp [next, TraceNetwork.step, TraceNetwork.advance, hstop]
      exact hn (he.symm ▸ hstop)
    obtain ⟨hold, holdCut⟩ := ih ho
    rcases hgood next hn with hinit | hwire
    · rw [hinit]
      exact ⟨hstart, hstartCut⟩
    · have hgate := hgood old ho
      have hf : T.trace.freshHead old = (portTrace ω).trace.freshHead old := by
        rw [depthCutPortTrace_freshHead, ite_eq_left hgate]
      have hstep : next = (portTrace ω).trace.step old color := by
        simp only [next, TraceNetwork.step, TraceNetwork.advance, hf]
        rfl
      have hforward : (endEquiv ω next.dart).dart = successor η ((endEquiv ω old.dart).lastDart ω) := by
        rw [hstep]
        cases hh : (portTrace ω).trace.freshHead old with
        | none => exact (ho (hf.trans hh)).elim
        | some v =>
          obtain ⟨a, _, rfl⟩ := activeHead_eq_some ω old.dart v ((portTrace ω).fresh_head_is_head hh)
          exact step_dart_eq_successor ω η old a hh
      exact ⟨depth_wire_last_mem_stub ω η stub (endEquiv ω next.dart) _ hfield hold holdCut hforward hwire,
        hwire _ (depth_wire_last_mem_trace ω (endEquiv ω next.dart))⟩

/-- Actual incoming physical darts of the live reads of one clipped run. -/
noncomputable def depthCutReadDarts (ω η : Config) (cut : Finset Vertex)
    (s : TraceNetwork.State (ExposedVertex inside active) (Incidence (Wires inside active ω)))
    (n : ℕ) : List Dart := by
  classical
  let T := depthCutPortTrace ω cut s.dart
  let run := T.trace.run s (completionColors η)
  exact ((List.range n).filter fun i => decide (T.trace.freshHead (run i) ≠ none)).map fun i =>
    (endEquiv ω (run i).dart).lastDart ω

theorem depthCutReadDarts_properties (ω η : Config) {cut : Finset Vertex} (stub : CutStub cut)
    (s : TraceNetwork.State (ExposedVertex inside active) (Incidence (Wires inside active ω)))
    (hfield : ∀ x ∈ spliceInterior inside active, ω x = η x)
    (hstart : (endEquiv ω s.dart).lastDart ω ∈ stub.trace η)
    (hstartCut : ((endEquiv ω s.dart).lastDart ω).head ∈ cut) (n : ℕ) (e : Dart)
    (he : e ∈ depthCutReadDarts ω η cut s n) : e ∈ stub.trace η ∧ e.head ∈ inside ∩ active := by
  classical
  let T := depthCutPortTrace ω cut s.dart
  let run := T.trace.run s (completionColors η)
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
  have hf : T.trace.freshHead (run i) ≠ none := by
    change i ∈ (List.range n).filter (fun j => decide (T.trace.freshHead (run j) ≠ none)) at hi
    exact of_decide_eq_true (List.mem_filter.mp hi).2
  refine ⟨(depthCutPortTrace_live_on_stub ω η stub s hfield hstart hstartCut i hf).1, ?_⟩
  cases hh : T.trace.freshHead (run i) with
  | none => exact (hf hh).elim
  | some v =>
    have hva := T.head_vertex _ _ (T.fresh_head_is_head hh)
    have hbase := T.fresh_head_is_head hh
    change (depthCutPortTrace ω cut s.dart).trace.head (run i).dart = some v at hbase
    simp only [depthCutPortTrace] at hbase
    split at hbase
    · obtain ⟨a, _, rfl⟩ := activeHead_eq_some ω (run i).dart v hbase
      have heq := (endVertex_eq_inl_iff ((endEquiv ω (run i).dart).other ω) a).mp
        ((arrive_exterior ω (run i).dart).symm.trans hva)
      change ((endEquiv ω (run i).dart).lastDart ω).head = a.val at heq
      exact heq.symm ▸ a.property
    · contradiction

/-- A live read stays on the interior side of the physical cut. The
incoming ordinary wire may start outside the cut at the initial read. -/
theorem depthCutReadDarts_head_mem_cut (ω η : Config) {cut : Finset Vertex} (stub : CutStub cut)
    (s : TraceNetwork.State (ExposedVertex inside active) (Incidence (Wires inside active ω)))
    (hfield : ∀ x ∈ spliceInterior inside active, ω x = η x)
    (hstart : (endEquiv ω s.dart).lastDart ω ∈ stub.trace η)
    (hstartCut : ((endEquiv ω s.dart).lastDart ω).head ∈ cut) (n : ℕ) (e : Dart)
    (he : e ∈ depthCutReadDarts ω η cut s n) : e.head ∈ cut := by
  classical
  let T := depthCutPortTrace ω cut s.dart
  let run := T.trace.run s (completionColors η)
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
  change i ∈ (List.range n).filter (fun j => decide (T.trace.freshHead (run j) ≠ none)) at hi
  have hf := of_decide_eq_true (List.mem_filter.mp hi).2
  exact (depthCutPortTrace_live_on_stub ω η stub s hfield hstart hstartCut i hf).2

/-- Scores from all inward stubs together may charge each active head
at most four times. The chosen entry state may vary with the completion. -/
theorem depthCutReadDarts_local_charge_le (ω η : Config) (cut : Finset Vertex)
    (entry : CutStub cut → Option
      (TraceNetwork.State (ExposedVertex inside active) (Incidence (Wires inside active ω))))
    (hfield : ∀ x ∈ spliceInterior inside active, ω x = η x)
    (hentry : ∀ stub s, entry stub = some s →
      (endEquiv ω s.dart).lastDart ω ∈ stub.trace η ∧ ((endEquiv ω s.dart).lastDart ω).head ∈ cut)
    (n : ℕ) (charge : Vertex → ℝ) (hn : ∀ y, 0 ≤ charge y) :
    let reads (stub : CutStub cut) := (entry stub).elim [] (fun s => depthCutReadDarts ω η cut s n)
    (∑ stub, ∑ y ∈ ((reads stub).map Dart.head).toFinset, charge y) ≤
      4 * ∑ y ∈ inside ∩ active ∩ cut, charge y := by
  intro reads
  have h (stub : CutStub cut) (e : Dart) (he : e ∈ reads stub) :
      e ∈ stub.trace η ∧ e.head ∈ inside ∩ active ∩ cut := by
    dsimp [reads] at he
    cases hs : entry stub with
    | none => simp [hs] at he
    | some s =>
      have hinit := hentry stub s hs
      have hm : e ∈ depthCutReadDarts ω η cut s n := by simpa [hs] using he
      obtain ⟨ht,ha⟩ := depthCutReadDarts_properties ω η stub s hfield hinit.1 hinit.2 n e hm
      exact ⟨ht,Finset.mem_inter.mpr ⟨ha,depthCutReadDarts_head_mem_cut ω η stub s hfield hinit.1 hinit.2 n e hm⟩⟩
  exact stubHead_total_charge_le η reads (inside ∩ active ∩ cut) (fun a e he => (h a e he).1)
    (fun a e he => (h a e he).2) charge hn

theorem depthCutReadDarts_total_charge_le (ω η : Config) (cut : Finset Vertex)
    (entry : CutStub cut → Option
      (TraceNetwork.State (ExposedVertex inside active) (Incidence (Wires inside active ω))))
    (hfield : ∀ x ∈ spliceInterior inside active, ω x = η x)
    (hentry : ∀ stub s, entry stub = some s →
      (endEquiv ω s.dart).lastDart ω ∈ stub.trace η ∧ ((endEquiv ω s.dart).lastDart ω).head ∈ cut)
    (n : ℕ) (charge : Vertex → ℝ) (hn : ∀ y, 0 ≤ charge y) :
    let reads (stub : CutStub cut) := (entry stub).elim [] (fun s => depthCutReadDarts ω η cut s n)
    (∑ stub, ∑ y ∈ ((reads stub).map Dart.head).toFinset, charge y) ≤
      4 * ∑ y ∈ inside ∩ active, charge y :=
  (depthCutReadDarts_local_charge_le ω η cut entry hfield hentry n charge hn).trans
    (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left (fun y _ _ ↦ hn y)) (by norm_num))

open Network.PhysicalEnergy in
/-- The combined clipped score walks charge the physical minimizer's
active stars and biases at a cost of at most `(8 + n * weak) * D`. -/
theorem physicalDepthCutReadCost_sum_stubs_le (geo : Network.PhysicalEnergy.Geometry)
    (ω η : Config) (cut : Finset Vertex)
    (entry : CutStub cut → Option
      (TraceNetwork.State (ExposedVertex inside active) (Incidence (Wires inside active ω))))
    (hfield : ∀ x ∈ spliceInterior inside active, ω x = η x)
    (hentry : ∀ stub s, entry stub = some s →
      (endEquiv ω s.dart).lastDart ω ∈ stub.trace η ∧ ((endEquiv ω s.dart).lastDart ω).head ∈ cut)
    (n : ℕ) :
    let reads (stub : CutStub cut) := (entry stub).elim [] (fun s => depthCutReadDarts ω η cut s n)
    (∑ stub, ∑ y ∈ ((reads stub).map Dart.head).toFinset,
      physicalDepthHeadCost (inside := inside) (active := active) geo ω n y) ≤
      (8 + (n : ℝ) * geo.weak) * D (inside := inside) (active := active) geo ω := by
  have h := depthCutReadDarts_total_charge_le ω η cut entry hfield hentry n
    (physicalDepthHeadCost (inside := inside) (active := active) geo ω n)
    (physicalDepthHeadCost_nonneg geo ω n)
  refine h.trans ?_
  have hsum := mul_le_mul_of_nonneg_left
    (physicalDepthHeadCost_sum_active_le (inside := inside) (active := active) geo ω n) (by norm_num : (0 : ℝ) ≤ 4)
  convert hsum using 1
  ring

/-- Any consecutive pair of listed physical arrivals traverses an exposed
wire wholly inside the cut. This uses every head of the wire, even when
the cut lies strictly inside a wire that would otherwise be followed. -/
theorem depthCutAccept_next_of_gap (ω η : Config) (cut : Finset Vertex)
    (hfield : ∀ x ∈ spliceInterior inside active, ω x = η x)
    (initial : Incidence (Wires inside active ω)) (e : Dart) (he : e.head ∈ inside ∩ active)
    (seen : Finset (ExposedVertex inside active)) (hfresh : Sum.inl ⟨e.head, he⟩ ∉ seen)
    (k : ℕ) (hgap : ∀ j < k,
      ((successor η)^[j + 1] e).head ∈ spliceInterior (inside ∩ cut) active)
    (hend : ((successor η)^[k + 1] e).head ∈ (inside ∩ cut) ∩ active) :
    let s : TraceNetwork.State (ExposedVertex inside active) (Incidence (Wires inside active ω)) :=
      ⟨depthIncomingIncidence ω e he, seen⟩
    depthCutAccept ω cut initial ((portTrace ω).trace.step s (completionColors η)).dart := by
  intro s
  let next := (portTrace ω).trace.step s (completionColors η)
  let wire := endEquiv ω next.dart
  have hw : wire.dart = successor η e := depthIncomingIncidence_fresh_step ω η e he seen hfresh
  have hsp (j : ℕ) (hj : j < k) : ((successor η)^[j] wire.dart).head ∈ spliceInterior inside active := by
    rw [hw, ← iterate_succ_apply]
    obtain ⟨h, ha⟩ := Finset.mem_sdiff.mp (hgap j hj)
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp h).1, ha⟩
  have hstop : ((successor η)^[k] wire.dart).head ∉ spliceInterior inside active := by
    rw [hw, ← iterate_succ_apply]
    exact fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp hend).2
  right
  change ∀ z ∈ wire.trace ω, z.head ∈ cut
  rw [depth_wire_trace_of_firstStop ω η wire k hfield hsp hstop]
  intro z hz
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hz
  rw [hw, ← iterate_succ_apply]
  by_cases hj : j.val < k
  · exact (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hgap j.val hj)).1).2
  · have heq : j.val = k := by have := j.isLt; omega
    rw [heq]
    exact (Finset.mem_inter.mp (Finset.mem_inter.mp hend).1).2

/-- Every scored dart of the cut-clipped scan is a fresh arrival in the
cut-stopped ordinary network, with exactly the same incoming incidence. -/
theorem depthFreshHeads_replay_cutTrace {cut : Finset Vertex} (stub : CutStub cut)
    (ω η : Config) (depth : CutLine) (region : Set Point)
    (hfield : ∀ x ∈ spliceInterior inside active, ω x = η x) (cap n : ℕ)
    (hlen : (depthFreshHeads depth region active (inside ∩ cut) cap (stub.trace η)).length = n + 1) :
    let out := depthFreshHeads depth region active (inside ∩ cut) cap (stub.trace η)
    let hit (j : Fin (n + 1)) := out[j.val]'(by simpa only [out, hlen] using j.isLt)
    let hin (j : Fin (n + 1)) : (hit j).head ∈ inside ∩ active := by
      have h := Finset.mem_inter.mp
        ((depthFreshHeads_trace_properties depth region active (inside ∩ cut) cap (stub.trace η)).2.2.2
          (hit j) (List.getElem_mem _))
      exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h.2).1, h.1⟩
    let head (j : Fin (n + 1)) : ExposedVertex inside active := Sum.inl ⟨(hit j).head, hin j⟩
    let memory := depthInitialMemory inside active (depthPreHitHeads depth active (stub.trace η))
    let start : TraceNetwork.State (ExposedVertex inside active) (Incidence (Wires inside active ω)) :=
      ⟨depthIncomingIncidence ω (hit 0) (hin 0), memory⟩
    ∀ j : Fin (n + 1),
      let T := depthCutPortTrace ω cut start.dart
      let state := T.trace.run start (completionColors η) j.val
      state.dart = depthIncomingIncidence ω (hit j) (hin j) ∧
        state.seen = memory ∪ ((Finset.univ.filter (fun l : Fin (n + 1) => l < j)).image head) ∧
        T.trace.freshHead state = some (head j) := by
  classical
  intro out hit hin head memory start
  let run := (portTrace ω).trace.run start (completionColors η)
  have hsub : inside ∩ cut ⊆ inside := fun _ hy => (Finset.mem_inter.mp hy).1
  have hreplay := depthFreshHeads_replay_cutStub stub ω η depth region hfield
    (inside ∩ cut) hsub cap n hlen
  change ∀ j : Fin (n + 1), (run j.val).dart = depthIncomingIncidence ω (hit j) (hin j) ∧
      (run j.val).seen = memory ∪ ((Finset.univ.filter (fun l : Fin (n + 1) => l < j)).image head) ∧
      (portTrace ω).trace.freshHead (run j.val) = some (head j) at hreplay
  have hout : out.length = n + 1 := hlen
  have hadj := depthFreshHeads_adjacent η depth region active (inside ∩ cut) cap (stub.trace η)
    (stub.trace_follows η)
  have hgood (j : Fin (n + 1)) : depthCutAccept ω cut start.dart (run j.val).dart := by
    induction j using Fin.induction with
    | zero => exact Or.inl rfl
    | succ j _ =>
      have hlt : j.val + 1 < out.length := by have := j.isLt; omega
      obtain ⟨k, hk, hgap⟩ := hadj.2 j.val hlt
      have hj₁ := (hreplay j.castSucc).1
      have hj₂ := (hreplay j.castSucc).2.2
      let seen := (run j.castSucc.val).seen
      have hf : head j.castSucc ∉ seen := (portTrace ω).trace.freshHead_not_mem hj₂
      have hstate : run j.castSucc.val = ⟨depthIncomingIncidence ω (hit j.castSucc) (hin j.castSucc), seen⟩ := by
        rw [← hj₁]
      have hend' := Finset.mem_inter.mp
        ((depthFreshHeads_trace_properties depth region active (inside ∩ cut) cap (stub.trace η)).2.2.2
          (hit j.succ) (List.getElem_mem _))
      have hend : ((successor η)^[k + 1] (hit j.castSucc)).head ∈ (inside ∩ cut) ∩ active := by
        change hit j.succ = (successor η)^[k + 1] (hit j.castSucc) at hk
        rw [← hk]
        exact Finset.mem_inter.mpr ⟨hend'.2, hend'.1⟩
      change depthCutAccept ω cut start.dart
        ((portTrace ω).trace.step (run j.castSucc.val) (completionColors η)).dart
      rw [hstate]
      exact depthCutAccept_next_of_gap ω η cut hfield start.dart (hit j.castSucc)
        (hin j.castSucc) seen hf k hgap hend
  intro j
  dsimp only
  have hr := depthCutPortTrace_run_eq_until ω cut start (completionColors η) j.val
    (fun k hk => hgood ⟨k, hk.trans j.isLt⟩)
  rw [hr, depthCutPortTrace_freshHead, ite_eq_left (hgood j)]
  exact hreplay j

/-- Squared oscillation over the live heads of the clipped physical
network, with zero for an empty list or a single potential value. -/
noncomputable def depthCutScore (ω : Config) (cut : Finset Vertex)
    (s : TraceNetwork.State (ExposedVertex inside active) (Incidence (Wires inside active ω)))
    (u : ExposedVertex inside active → ℝ) (n : ℕ) (color : ExposedVertex inside active → Fin 3) : ℝ := by
  classical
  let T := depthCutPortTrace ω cut s.dart
  let run := T.trace.run s color
  let live := (Finset.range n).filter fun j => T.trace.freshHead (run j) ≠ none
  let potential (j : ℕ) := u ((exterior ω).arrive (run j).dart)
  let values := (live ×ˢ live).image fun ij => (potential ij.1 - potential ij.2) ^ 2
  exact (insert 0 values).max' ⟨0, Finset.mem_insert_self _ _⟩

theorem depthCutScore_nonneg (ω : Config) (cut : Finset Vertex)
    (s : TraceNetwork.State (ExposedVertex inside active) (Incidence (Wires inside active ω)))
    (u : ExposedVertex inside active → ℝ) (n : ℕ) (color : ExposedVertex inside active → Fin 3) :
    0 ≤ depthCutScore ω cut s u n color := by
  unfold depthCutScore
  exact Finset.le_max' _ 0 (Finset.mem_insert_self _ _)

theorem depthCutScore_congr_active (ω : Config) (cut : Finset Vertex)
    (s : TraceNetwork.State (ExposedVertex inside active) (Incidence (Wires inside active ω)))
    (u : ExposedVertex inside active → ℝ) (n : ℕ) (color color' : ExposedVertex inside active → Fin 3)
    (hcolor : ∀ a : ↥(inside ∩ active), color (.inl a) = color' (.inl a)) :
    depthCutScore ω cut s u n color = depthCutScore ω cut s u n color' := by
  unfold depthCutScore
  simp only [depthCut_run_congr_active ω cut s color color' hcolor]

theorem depthCutScore_ge_of_live (ω : Config) (cut : Finset Vertex)
    (s : TraceNetwork.State (ExposedVertex inside active) (Incidence (Wires inside active ω)))
    (u : ExposedVertex inside active → ℝ) (n : ℕ) (color : ExposedVertex inside active → Fin 3)
    (i j : ℕ) (hi : i < n) (hj : j < n)
    (hfi : let T := depthCutPortTrace ω cut s.dart; T.trace.freshHead (T.trace.run s color i) ≠ none)
    (hfj : let T := depthCutPortTrace ω cut s.dart; T.trace.freshHead (T.trace.run s color j) ≠ none) :
    let T := depthCutPortTrace ω cut s.dart
    ((u ((exterior ω).arrive (T.trace.run s color i).dart)) -
      (u ((exterior ω).arrive (T.trace.run s color j).dart))) ^ 2 ≤ depthCutScore ω cut s u n color := by
  classical
  intro T
  let run := T.trace.run s color
  let live := (Finset.range n).filter fun k => T.trace.freshHead (run k) ≠ none
  let potential (k : ℕ) := u ((exterior ω).arrive (run k).dart)
  let values := (live ×ˢ live).image fun ij => (potential ij.1 - potential ij.2) ^ 2
  have hm : (potential i - potential j) ^ 2 ∈ values :=
    Finset.mem_image.mpr ⟨(i, j), Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hfi⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hfj⟩⟩, rfl⟩
  exact Finset.le_max' (insert 0 values) _ (Finset.mem_insert_of_mem hm)

/-- A pair of physically registered depth arrivals contributes its actual
squared potential difference to the clipped exploration score. -/
theorem depthFreshHeads_pair_le_cutScore {cut : Finset Vertex} (stub : CutStub cut)
    (ω η : Config) (depth : CutLine) (region : Set Point)
    (hfield : ∀ x ∈ spliceInterior inside active, ω x = η x)
    (u : ExposedVertex inside active → ℝ) (cap n : ℕ)
    (hlen : (depthFreshHeads depth region active (inside ∩ cut) cap (stub.trace η)).length = n + 1) :
    let out := depthFreshHeads depth region active (inside ∩ cut) cap (stub.trace η)
    let hit (j : Fin (n + 1)) := out[j.val]'(by simpa only [out, hlen] using j.isLt)
    let hin (j : Fin (n + 1)) : (hit j).head ∈ inside ∩ active := by
      have h := Finset.mem_inter.mp
        ((depthFreshHeads_trace_properties depth region active (inside ∩ cut) cap (stub.trace η)).2.2.2
          (hit j) (List.getElem_mem _))
      exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h.2).1, h.1⟩
    let head (j : Fin (n + 1)) : ExposedVertex inside active := Sum.inl ⟨(hit j).head, hin j⟩
    let memory := depthInitialMemory inside active (depthPreHitHeads depth active (stub.trace η))
    let start : TraceNetwork.State (ExposedVertex inside active) (Incidence (Wires inside active ω)) :=
      ⟨depthIncomingIncidence ω (hit 0) (hin 0), memory⟩
    ∀ i j : Fin (n + 1), (u (head i) - u (head j)) ^ 2 ≤
      depthCutScore ω cut start u cap (completionColors η) := by
  intro out hit hin head memory start i j
  have hreplay := depthFreshHeads_replay_cutTrace stub ω η depth region hfield cap n hlen
  let T := depthCutPortTrace ω cut start.dart
  let run := T.trace.run start (completionColors η)
  have hcap : n + 1 ≤ cap := hlen ▸
    (depthFreshHeads_trace_properties depth region active (inside ∩ cut) cap (stub.trace η)).2.2.1
  have hf (k : Fin (n + 1)) : T.trace.freshHead (run k.val) ≠ none := by
    rw [show T.trace.freshHead (run k.val) = some (head k) from (hreplay k).2.2]
    simp
  have hscore := depthCutScore_ge_of_live ω cut start u cap (completionColors η) i.val j.val
    (i.isLt.trans_le hcap) (j.isLt.trans_le hcap) (hf i) (hf j)
  change (u ((exterior ω).arrive (run i.val).dart) - u ((exterior ω).arrive (run j.val).dart)) ^ 2 ≤ _ at hscore
  rw [show (run i.val).dart = depthIncomingIncidence ω (hit i) (hin i) from (hreplay i).1,
    show (run j.val).dart = depthIncomingIncidence ω (hit j) (hin j) from (hreplay j).1,
    depthIncomingIncidence_arrive, depthIncomingIncidence_arrive] at hscore
  exact hscore

/-- On any initial observation whose density is determined by the memory,
the clipped score is bounded by the stars and drift squares of the live
heads. The last live head still contributes its ordinary outgoing step. -/
theorem depthCutScore_weighted_le (ω : Config) (cut : Finset Vertex)
    (s : TraceNetwork.State (ExposedVertex inside active) (Incidence (Wires inside active ω)))
    (u : ExposedVertex inside active → ℝ) (n : ℕ) (mass : (ExposedVertex inside active → Fin 3) → ℝ)
    (hn : ∀ color, 0 ≤ mass color) (hm : (StoppedSet.fixed s.seen).Determines mass) :
    let T := depthCutPortTrace ω cut s.dart
    weightedMean mass (depthCutScore ω cut s u n) ≤
      75 * weightedMean mass (fun color => ∑ k ∈ Finset.range n, T.stepStar u (T.trace.run s color k)) +
      12 * n * weightedMean mass (fun color => ∑ k ∈ Finset.range n, T.stepDrift u (T.trace.run s color k) ^ 2) := by
  classical
  intro T
  refine T.endpoint_score_le u s n mass (depthCutScore ω cut s u n)
    hn hm ?_
  intro color
  let run := T.trace.run s color
  let live := (Finset.range n).filter fun j => T.trace.freshHead (run j) ≠ none
  let potential (j : ℕ) := u ((exterior ω).arrive (run j).dart)
  let values := (live ×ˢ live).image fun ij => (potential ij.1 - potential ij.2) ^ 2
  have hmem : depthCutScore ω cut s u n color ∈ insert 0 values := Finset.max'_mem _ _
  rcases Finset.mem_insert.mp hmem with hzero | hmem
  · exact Or.inl hzero
  · obtain ⟨⟨i, j⟩, hij, hval⟩ := Finset.mem_image.mp hmem
    rw [Finset.mem_product] at hij
    obtain ⟨hi, hfi⟩ := Finset.mem_filter.mp hij.1
    obtain ⟨hj, hfj⟩ := Finset.mem_filter.mp hij.2
    exact Or.inr ⟨i, Finset.mem_range.mp hi, j, Finset.mem_range.mp hj, hfi, hfj, hval.symm⟩

/-- The normalized estimate on a single initial observation fiber. -/
theorem depthCutScore_expected_le (ω : Config) (cut : Finset Vertex)
    (s : TraceNetwork.State (ExposedVertex inside active) (Incidence (Wires inside active ω)))
    (u : ExposedVertex inside active → ℝ) (n : ℕ) (reference : ExposedVertex inside active → Fin 3) :
    let T := depthCutPortTrace ω cut s.dart
    let mass := recordMass (StoppedSet.fixed s.seen) reference
    weightedMean mass (depthCutScore ω cut s u n) ≤
      75 * weightedMean mass (fun color => ∑ k ∈ Finset.range n, T.stepStar u (T.trace.run s color k)) +
      12 * n * weightedMean mass (fun color => ∑ k ∈ Finset.range n, T.stepDrift u (T.trace.run s color k) ^ 2) :=
  depthCutScore_weighted_le ω cut s u n _ (recordMass_nonneg _ reference)
    (recordMass_determined _ _ reference (fun _ => le_rfl))

open Network.PhysicalEnergy in
/-- The clipped walk uses the actual ordinary star and weak-connection
current at every fresh arrival. The cut only changes where reads stop. -/
theorem physicalMinimizer_depthCutStep (geo : Network.PhysicalEnergy.Geometry) (axis : Bool)
    (ω : Config) (cut : Finset Vertex) (initial : Incidence (Wires inside active ω))
    (s : TraceNetwork.State (ExposedVertex inside active) (Incidence (Wires inside active ω)))
    (a : Network.PhysicalEnergy.Active inside active)
    (ha : (depthCutPortTrace ω cut initial).trace.freshHead s = some (Sum.inl a)) :
    let u := minimizer (inside := inside) (active := active) geo axis ω
    let T := depthCutPortTrace ω cut initial
    T.stepStar (fun v => u (.inl v)) s = activeStar ω u a ∧
      T.stepDrift (fun v => u (.inl v)) s =
        geo.weak / 2 * (u (.inl (.inl a)) - u (.inr (PhysicalGrid.cellOf geo.origin geo.mesh a.val))) := by
  classical
  intro u T
  have hbase : (portTrace ω).trace.freshHead s = some (Sum.inl a) := by
    rw [depthCutPortTrace_freshHead] at ha
    split at ha
    · exact ha
    · contradiction
  have hstar := physicalMinimizer_depthStepStar geo axis ω s a hbase
  have hdrift := physicalMinimizer_depthStepDrift geo axis ω s a hbase
  dsimp only at hstar hdrift
  refine ⟨?_, ?_⟩
  · rw [Exterior.PortTrace.stepStar_eq_incidenceSum, ha]
    rw [Exterior.PortTrace.stepStar_eq_incidenceSum, hbase] at hstar
    exact hstar
  · rw [Exterior.PortTrace.stepDrift_eq_divergence, ha]
    rw [Exterior.PortTrace.stepDrift_eq_divergence, hbase] at hdrift
    exact hdrift

private theorem freshRunHead_ne_of_lt {V E : Type*} [DecidableEq V]
    (T : TraceNetwork V E) (s : TraceNetwork.State V E) (color : V → Fin 3)
    (i j : ℕ) (hi : T.freshHead (T.run s color i) ≠ none) (hij : i < j) :
    T.freshHead (T.run s color i) ≠ T.freshHead (T.run s color j) := by
  cases he : T.freshHead (T.run s color i) with
  | none => exact (hi he).elim
  | some v =>
    have hv : v ∈ (T.run s color (i + 1)).seen := by
      change v ∈ (T.step (T.run s color i) color).seen
      simp [TraceNetwork.step, TraceNetwork.advance, he]
    have hsub : (T.run s color (i + 1)).seen ⊆ (T.run s color j).seen := by
      have hr : T.run s color j = T.run (T.run s color (i + 1)) color (j - (i + 1)) := by
        conv_lhs => rw [show j = (i + 1) + (j - (i + 1)) by omega, T.run_add]
      rw [hr]
      exact T.initial_seen_subset _ _ _
    intro h
    have hj : T.freshHead (T.run s color j) = some v := h.symm
    exact T.freshHead_not_mem hj (hsub hv)

private theorem sum_liveHead_charge_le {V E : Type*} [Fintype V] [DecidableEq V]
    (T : TraceNetwork V E) (s : TraceNetwork.State V E) (color : V → Fin 3)
    (n : ℕ) (charge : V → ℝ) (hn : ∀ v, 0 ≤ charge v) :
    (∑ k ∈ Finset.range n, (T.freshHead (T.run s color k)).elim 0 charge) ≤ ∑ v, charge v := by
  classical
  let head (k : ℕ) := T.freshHead (T.run s color k)
  let live := (Finset.range n).filter fun k => head k ≠ none
  let cost (v : Option V) := v.elim 0 charge
  have hinj : (↑live : Set ℕ).InjOn head := by
    intro i hi j hj he
    rcases lt_trichotomy i j with hij | h | hji
    · exact (freshRunHead_ne_of_lt T s color i j (Finset.mem_filter.mp hi).2 hij he).elim
    · exact h
    · exact (freshRunHead_ne_of_lt T s color j i (Finset.mem_filter.mp hj).2 hji he.symm).elim
  calc
    _ = ∑ k ∈ live, cost (head k) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k _
      change cost (head k) = if head k ≠ none then cost (head k) else 0
      cases h : head k <;> simp [cost]
    _ = ∑ v ∈ live.image head, cost v := (Finset.sum_image hinj).symm
    _ ≤ ∑ v : Option V, cost v := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun v _ _ => by cases v <;> simp [cost, hn])
    _ = _ := by rw [Fintype.sum_option]; simp [cost]

open Network.PhysicalEnergy in
/-- The star and squared bias budget in the clipped martingale estimate
is charged once to each actual live physical head of the run. -/
theorem physicalDepthCutStepCost_le_readCharge (geo : Network.PhysicalEnergy.Geometry) (axis : Bool)
    (ω η : Config) (cut : Finset Vertex)
    (s : TraceNetwork.State (ExposedVertex inside active) (Incidence (Wires inside active ω))) (n : ℕ) :
    let u := minimizer (inside := inside) (active := active) geo axis ω
    let T := depthCutPortTrace ω cut s.dart
    let run := T.trace.run s (completionColors η)
    75 * (∑ k ∈ Finset.range n, T.stepStar (fun v => u (.inl v)) (run k)) +
      12 * (n : ℝ) * (∑ k ∈ Finset.range n, T.stepDrift (fun v => u (.inl v)) (run k) ^ 2) ≤
      75 * ∑ y ∈ ((depthCutReadDarts ω η cut s n).map Dart.head).toFinset,
        physicalDepthHeadCost (inside := inside) (active := active) geo ω n y := by
  classical
  intro u T run
  let star (j : ℕ) := T.stepStar (fun v => u (.inl v)) (run j)
  let bias (j : ℕ) := T.stepDrift (fun v => u (.inl v)) (run j)
  let live := (Finset.range n).filter fun j => T.trace.freshHead (run j) ≠ none
  let head (j : ℕ) := ((endEquiv ω (run j).dart).lastDart ω).head
  let cost := physicalDepthHeadCost (inside := inside) (active := active) geo ω n
  have hset : ((depthCutReadDarts ω η cut s n).map Dart.head).toFinset = live.image head := by
    ext y
    simp [depthCutReadDarts, live, head, run, T, List.mem_map, and_assoc]
  have hdiff (i j : ℕ) (hi : i ∈ live) (hj : j ∈ live) (hij : i < j) : head i ≠ head j := by
    have hfi := (Finset.mem_filter.mp hi).2
    have hfj := (Finset.mem_filter.mp hj).2
    cases ei : T.trace.freshHead (run i) with
    | none => exact (hfi ei).elim
    | some vi =>
      cases ej : T.trace.freshHead (run j) with
      | none => exact (hfj ej).elim
      | some vj =>
        obtain ⟨hai, rfl⟩ := depthCutFreshHead_lastDart ω cut s.dart (run i) vi ei
        obtain ⟨haj, rfl⟩ := depthCutFreshHead_lastDart ω cut s.dart (run j) vj ej
        intro he
        apply freshRunHead_ne_of_lt T.trace s (completionColors η) i j hfi hij
        rw [ei, ej]
        exact congrArg (fun a : Active inside active => some (Sum.inl a)) (Subtype.ext he)
  have hinj : (live : Set ℕ).InjOn head := by
    intro i hi j hj he
    rcases lt_trichotomy i j with hij | h | hji
    · exact (hdiff i j hi hj hij he).elim
    · exact h
    · exact (hdiff j i hj hi hji he.symm).elim
  have hstep (j : ℕ) (hj : j ∈ live) : 75 * star j + 12 * (n : ℝ) * bias j ^ 2 ≤ 75 * cost (head j) := by
    have hh := (Finset.mem_filter.mp hj).2
    cases he : T.trace.freshHead (run j) with
    | none => exact (hh he).elim
    | some v =>
      obtain ⟨ha, rfl⟩ := depthCutFreshHead_lastDart ω cut s.dart (run j) v he
      let a : Active inside active := ⟨head j, ha⟩
      have hstep := physicalMinimizer_depthCutStep geo axis ω cut s.dart (run j) a he
      let β (b : Bool) : ℝ :=
        let w := minimizer (inside := inside) (active := active) geo b ω
        (geo.weak / 2 * (w (.inl (.inl a)) - w (.inr (PhysicalGrid.cellOf geo.origin geo.mesh a.val)))) ^ 2
      have hbias : bias j ^ 2 ≤ ∑ b : Bool, β b := by
        have hb : bias j ^ 2 = β axis := congrArg (fun x : ℝ => x ^ 2) hstep.2
        rw [hb]
        exact Finset.single_le_sum (fun b (_ : b ∈ Finset.univ) => show 0 ≤ β b from sq_nonneg _)
          (Finset.mem_univ axis)
      let S (b : Bool) : ℝ := activeStar ω (minimizer geo b ω) a
      have hstar : star j ≤ H geo ω a := by
        have hS (b : Bool) : 0 ≤ S b := by
          unfold S activeStar stepSq
          exact Finset.sum_nonneg fun _ _ => add_nonneg (by split <;> positivity) (by split <;> positivity)
        calc
          star j = S axis := hstep.1
          _ ≤ ∑ b : Bool, S b := Finset.single_le_sum (fun b _ => hS b) (Finset.mem_univ axis)
      have hcost : cost (head j) = H geo ω a + (n : ℝ) * ∑ b : Bool, β b := by
        unfold cost physicalDepthHeadCost
        rw [dite_eq_left ha]
      have hnn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
      have h12 : (12 : ℝ) ≤ 75 := by norm_num
      calc
        75 * star j + 12 * (n : ℝ) * bias j ^ 2 ≤
            75 * star j + 75 * ((n : ℝ) * bias j ^ 2) := by
          rw [mul_assoc]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h12 (mul_nonneg hnn (sq_nonneg _)))
        _ ≤ 75 * H geo ω a + 75 * ((n : ℝ) * ∑ b : Bool, β b) :=
          add_le_add (mul_le_mul_of_nonneg_left hstar (by norm_num))
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbias hnn) (by norm_num))
        _ = 75 * cost (head j) := by rw [hcost, mul_add]
  have hdead (j : ℕ) (hj : j ∈ Finset.range n) (hnot : j ∉ live) :
      75 * star j + 12 * (n : ℝ) * bias j ^ 2 = 0 := by
    have he : T.trace.freshHead (run j) = none :=
      not_not.mp (fun h => hnot (Finset.mem_filter.mpr ⟨hj, h⟩))
    simp [star, bias, Exterior.PortTrace.stepStar, Exterior.PortTrace.stepDrift_eq_divergence, he]
  change 75 * (∑ k ∈ Finset.range n, star k) + 12 * (n : ℝ) * (∑ k ∈ Finset.range n, bias k ^ 2) ≤ _
  rw [hset, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_image hinj]
  rw [← Finset.sum_subset (Finset.filter_subset _ _) hdead]
  exact Finset.sum_le_sum hstep

open Network.PhysicalEnergy in
/-- The expected clipped oscillation of the actual minimizer on one
initial observation fiber is bounded by its subtracted energy. -/
theorem physicalDepthCutScore_expected_le (geo : Network.PhysicalEnergy.Geometry) (axis : Bool)
    (ω : Config) (cut : Finset Vertex)
    (s : TraceNetwork.State (ExposedVertex inside active) (Incidence (Wires inside active ω)))
    (n : ℕ) (reference : ExposedVertex inside active → Fin 3) :
    let u := minimizer (inside := inside) (active := active) geo axis ω
    let m := recordMass (StoppedSet.fixed s.seen) reference
    weightedMean m (depthCutScore ω cut s (fun v => u (.inl v)) n) ≤
      (150 + 3 * (n : ℝ) * geo.weak) * subtracted geo axis ω u := by
  classical
  intro u m
  let T := depthCutPortTrace ω cut s.dart
  let star (a : Active inside active) := activeStar ω u a
  let bias (a : Active inside active) := geo.weak / 2 *
    (u (.inl (.inl a)) - u (.inr (PhysicalGrid.cellOf geo.origin geo.mesh a.val)))
  let starCost : ExposedVertex inside active → ℝ := Sum.elim star (fun _ => 0)
  let biasCost : ExposedVertex inside active → ℝ := Sum.elim (fun a => bias a ^ 2) (fun _ => 0)
  have hstar (st : TraceNetwork.State (ExposedVertex inside active) (Incidence (Wires inside active ω))) :
      T.stepStar (fun v => u (.inl v)) st = (T.trace.freshHead st).elim 0 starCost := by
    cases h : T.trace.freshHead st with
    | none => simp [Exterior.PortTrace.stepStar, h]
    | some v =>
      have hh := T.fresh_head_is_head h
      change (depthCutPortTrace ω cut s.dart).trace.head st.dart = some v at hh
      simp only [depthCutPortTrace] at hh
      split at hh
      · obtain ⟨a, _, rfl⟩ := activeHead_eq_some ω st.dart v hh
        exact (physicalMinimizer_depthCutStep geo axis ω cut s.dart st a h).1
      · contradiction
  have hbias (st : TraceNetwork.State (ExposedVertex inside active) (Incidence (Wires inside active ω))) :
      T.stepDrift (fun v => u (.inl v)) st ^ 2 = (T.trace.freshHead st).elim 0 biasCost := by
    cases h : T.trace.freshHead st with
    | none => simp [Exterior.PortTrace.stepDrift_eq_divergence, h]
    | some v =>
      have hh := T.fresh_head_is_head h
      change (depthCutPortTrace ω cut s.dart).trace.head st.dart = some v at hh
      simp only [depthCutPortTrace] at hh
      split at hh
      · obtain ⟨a, _, rfl⟩ := activeHead_eq_some ω st.dart v hh
        exact congrArg (fun z : ℝ => z ^ 2) (physicalMinimizer_depthCutStep geo axis ω cut s.dart st a h).2
      · contradiction
  have hs_nonneg (v : ExposedVertex inside active) : 0 ≤ starCost v := by
    cases v with
    | inr => exact le_rfl
    | inl a =>
      change 0 ≤ activeStar ω u a
      unfold activeStar stepSq
      exact Finset.sum_nonneg fun _ _ => add_nonneg (by split <;> positivity) (by split <;> positivity)
  have hb_nonneg (v : ExposedVertex inside active) : 0 ≤ biasCost v := by
    cases v with
    | inl a => exact sq_nonneg (bias a)
    | inr => exact le_rfl
  let localFintype : Fintype {a : WireEnd inside active // a.dart.tail ∉ inside} := Fintype.ofFinite _
  have hsum (f : ExposedVertex inside active → ℝ) :
      (∑ v, f v) = (∑ a : Active inside active, f (.inl a)) +
        ∑ a : {a : WireEnd inside active // a.dart.tail ∉ inside}, f (.inr a) := by
    convert Fintype.sum_sum_type f using 1
    congr 1
    ext v
    simp
  have hsTotal (color : ExposedVertex inside active → Fin 3) :
      (∑ k ∈ Finset.range n, T.stepStar (fun v => u (.inl v)) (T.trace.run s color k)) ≤
        2 * subtracted geo axis ω u := by
    simp_rw [hstar]
    apply (sum_liveHead_charge_le T.trace s color n starCost hs_nonneg).trans
    rw [hsum]
    simpa [starCost, star] using activeStars_le_subtracted geo axis ω u
  have hbTotal (color : ExposedVertex inside active → Fin 3) :
      (∑ k ∈ Finset.range n, T.stepDrift (fun v => u (.inl v)) (T.trace.run s color k) ^ 2) ≤
        geo.weak / 4 * subtracted geo axis ω u := by
    simp_rw [hbias]
    apply (sum_liveHead_charge_le T.trace s color n biasCost hb_nonneg).trans
    rw [hsum]
    simpa [biasCost, bias] using physicalMinimizer_depthBias_sum_sq_le geo axis ω
  have hm := recordMass_nonneg (StoppedSet.fixed s.seen) reference
  have hconst (c : ℝ) : weightedMean m (fun _ => c) = c := by
    unfold weightedMean
    rw [← Finset.sum_mul, recordMass_sum, one_mul]
  have hmean {f g : (ExposedVertex inside active → Fin 3) → ℝ} (h : ∀ color, f color ≤ g color) :
      weightedMean m f ≤ weightedMean m g :=
    Finset.sum_le_sum fun color _ => mul_le_mul_of_nonneg_left (h color) (hm color)
  have hs := hmean hsTotal
  have hb := hmean hbTotal
  rw [hconst] at hs hb
  have hscore := depthCutScore_expected_le ω cut s (fun v => u (.inl v)) n reference
  change weightedMean m (depthCutScore ω cut s (fun v => u (.inl v)) n) ≤ _ at hscore
  have hn : 0 ≤ (12 : ℝ) * n := by positivity
  nlinarith only [hscore, mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 75),
    mul_le_mul_of_nonneg_left hb hn]

end PhysicalCut

section DepthInverse

open Surgery

/-- Decode at the first deep bond of the completed left-oriented trace.
The inward stub and depth line already specify the tag. -/
noncomputable def depthMarkedCircuitCandidates {cut : Finset Vertex} (stub : CutStub cut)
    (output : Config) (depth : CutLine) : Finset Config := by
  classical
  exact match (stub.trace output).dropLast.find? (fun e => decide (depth.Straddles e)) with
  | none => ∅
  | some hit => markedCircuitCandidatesAtTag stub output hit

theorem depthMarkedCircuitCandidates_card_le {cut : Finset Vertex} (stub : CutStub cut)
    (output : Config) (depth : CutLine) : (depthMarkedCircuitCandidates stub output depth).card ≤ 2 := by
  classical
  unfold depthMarkedCircuitCandidates
  split
  · simp
  · exact markedCircuitCandidatesAtTag_card_le _ _ _

/-- A shallow prefix and a deep inserted body make the actual first depth
hit a valid mark for recovering the old physical field. -/
theorem mem_depthMarkedCircuitCandidates_inserted {cut : Finset Vertex} (stub : CutStub cut)
    (ω : Config) (p : Pairing) (a b : Dart) (pre body post : List Dart)
    (depth : CutLine) (sites : Finset Vertex)
    (hp : p ≠ ω a.head)
    (hout : (stub.trace (Surgery.switch ω a.head p)).dropLast = pre ++ a :: (body ++ b :: post))
    (hclose : b.head = a.head) (hbefore : ∀ d ∈ pre, d.head ≠ a.head)
    (hafter : ∀ d ∈ post, d.head ≠ a.head)
    (hbody : ∀ d ∈ body, d.head ∈ sites ∧ d.head ≠ a.head)
    (hfirst : Surgery.contactWith sites (Surgery.indexedArrivals (pre ++ a :: post)) =
      some ⟨a, pre.length + 1⟩)
    (hshallow : ∀ d ∈ pre ++ [a], ¬depth.Straddles d)
    (hdeep : ∃ e ∈ body, depth.Straddles e) :
    ω ∈ depthMarkedCircuitCandidates stub (Surgery.switch ω a.head p) depth := by
  classical
  let test (e : Dart) : Bool := decide (depth.Straddles e)
  have hpre : pre.find? test = none := List.find?_eq_none.mpr fun e he => by
    simpa [test] using hshallow e (List.mem_append_left _ he)
  have ha : ¬depth.Straddles a := hshallow a (List.mem_append_right _ (by simp))
  have hh : ∃ e, body.find? test = some e := by
    cases hb : body.find? test with
    | none =>
      obtain ⟨e, he, hd⟩ := hdeep
      exact ((List.find?_eq_none.mp hb e he) (decide_eq_true hd)).elim
    | some e => exact ⟨e, rfl⟩
  obtain ⟨hit, hhit⟩ := hh
  have hfind : (stub.trace (Surgery.switch ω a.head p)).dropLast.find? test = some hit := by
    rw [hout, List.find?_append, hpre]
    have hta : test a = false := by simp [test, ha]
    simp [List.find?_cons, hta, List.find?_append, hhit]
  obtain ⟨_, earlier, later, hsplit, _⟩ := List.find?_eq_some_iff_append.mp hhit
  have hdarts : ((stub.trace (Surgery.switch ω a.head p)).dropLast.map Dart.bond).Nodup :=
    (stub.trace_bond_nodup _).sublist ((List.dropLast_sublist _).map _)
  have hbeforeTag : ∀ d ∈ pre ++ a :: earlier, d.bond ≠ hit.bond := by
    have htrace : (stub.trace (Surgery.switch ω a.head p)).dropLast =
        (pre ++ a :: earlier) ++ hit :: (later ++ b :: post) := by
      rw [hout, hsplit]
      simp only [List.append_assoc, List.cons_append]
    rw [htrace, List.map_append, List.nodup_append] at hdarts
    intro d hd he
    exact hdarts.2.2 d.bond (List.mem_map_of_mem hd) hit.bond (by simp) he
  unfold depthMarkedCircuitCandidates
  change ω ∈ (match (stub.trace (Surgery.switch ω a.head p)).dropLast.find? test with
    | none => ∅
    | some e => markedCircuitCandidatesAtTag stub (Surgery.switch ω a.head p) e)
  rw [hfind]
  exact mem_markedCircuitCandidatesAtTag stub ω p a pre post body b hit hit earlier later sites
    hp hout hclose hbefore hafter hbody hfirst hsplit rfl hbeforeTag

/-- Register the first-depth inverse of the concrete switched terminal
trace from the original shallow return and the followed circuit in its
chosen orientation. The geometry constructs the switched field. -/
theorem terminal_cycle_insert_firstDepth_inverse {cut : Finset Vertex}
    (stub : CutStub cut) (ω : Config) (a b : Dart) (pre post middle : List Dart)
    (depth : CutLine)
    (htrace : stub.trace ω = pre ++ a :: successor ω a :: post)
    (hcycle : TraceSegment.follows ω ((successor ω b :: middle) ++ [b]))
    (hcycleNodup : (((successor ω b :: middle) ++ [b]).map Dart.bond).Nodup)
    (hinside : ∀ d ∈ ((successor ω b :: middle) ++ [b]), d.head ∈ cut)
    (hh : a.head = b.head)
    (hdis : Disjoint (TraceSegment.support (stub.trace ω))
      (TraceSegment.support ((successor ω b :: middle) ++ [b])))
    (hfirst : contactWith ((((successor ω b :: middle) ++ [b]).map Dart.head).toFinset)
      (indexedArrivals (stub.trace ω).dropLast) = some ⟨a, pre.length + 1⟩)
    (hshallow : ∀ d ∈ pre ++ [a], ¬depth.Straddles d)
    (hdeep : ∃ d ∈ successor ω b :: middle, depth.Straddles d) :
    let p := crossPairing (ω a.head) a.direction.opposite b.direction.opposite
    let out := switch ω a.head p
    p ≠ ω a.head ∧
      stub.trace out = (pre ++ [a]) ++ ((successor ω b :: middle) ++ [b]) ++ (successor ω a :: post) ∧
      ω ∈ depthMarkedCircuitCandidates stub out depth := by
  classical
  intro p out
  let test (d : Dart) : Bool := decide (depth.Straddles d)
  let body := successor ω b :: middle
  have hpfx : (pre ++ [a]).find? test = none := List.find?_eq_none.mpr fun e he => by
    simpa [test] using hshallow e he
  have hhits : ∃ hit, body.find? test = some hit := by
    cases hd : body.find? test with
    | none =>
      obtain ⟨e, he, hdeep⟩ := hdeep
      exact ((List.find?_eq_none.mp hd e he) (decide_eq_true hdeep)).elim
    | some e => exact ⟨e, rfl⟩
  obtain ⟨hit, hhit⟩ := hhits
  obtain ⟨_, earlier, later, hsplit, _⟩ := List.find?_eq_some_iff_append.mp hhit
  obtain ⟨hp, hout, hold⟩ := terminal_cycle_insert_and_recover stub ω a b hit hit pre post middle
    htrace hcycle hcycleNodup hinside hh hdis hfirst earlier later hsplit rfl
  refine ⟨hp, hout, ?_⟩
  have hmarked : (stub.trace out).dropLast.find? test = some hit := by
    rw [hout, List.dropLast_append_cons]
    change (((pre ++ [a]) ++ (body ++ [b])) ++ (successor ω a :: post).dropLast).find? test = some hit
    have hpartial : ((pre ++ [a]) ++ (body ++ [b])).find? test = some hit := by
      rw [List.find?_append, hpfx, Option.none_or, List.find?_append, hhit]
      rfl
    rw [List.find?_append, hpartial]
    rfl
  unfold depthMarkedCircuitCandidates
  change ω ∈ (match (stub.trace out).dropLast.find? test with
    | none => ∅
    | some e => markedCircuitCandidatesAtTag stub out e)
  rwa [hmarked]

/-- The two possible orientations of one fixed inward stub allow at most
four old physical fields, regardless of the number of depth crossings. -/
@[expose] noncomputable def depthStubCircuitCandidates {cut : Finset Vertex} (stub : CutStub cut)
    (output : Config) (depth : CutLine) : Finset Config := by
  classical
  exact depthMarkedCircuitCandidates stub output depth ∪
    depthMarkedCircuitCandidates (reverseStub stub output) output depth

theorem depthStubCircuitCandidates_card_le {cut : Finset Vertex} (stub : CutStub cut)
    (output : Config) (depth : CutLine) : (depthStubCircuitCandidates stub output depth).card ≤ 4 := by
  classical
  unfold depthStubCircuitCandidates
  exact (Finset.card_union_le _ _).trans
    (add_le_add (depthMarkedCircuitCandidates_card_le _ _ _) (depthMarkedCircuitCandidates_card_le _ _ _))

/-- Recover the unique left start whose completed directed trace contains
the marked passage, in the fixed template cut. -/
noncomputable def passageTraceStart (cut : Finset Vertex) (output : Config) (tag : Dart) :
    Option (CutStub cut) := by
  classical
  exact if h : ∃ stub : CutStub cut, tag ∈ stub.trace output then some h.choose else none

theorem passageTraceStart_eq_some {cut : Finset Vertex} (stub : CutStub cut)
    (output : Config) (tag : Dart) (htag : tag ∈ stub.trace output) :
    passageTraceStart cut output tag = some stub := by
  classical
  unfold passageTraceStart
  split
  · rename_i h
    exact congrArg some (eq_stub_of_shared_dart output h.choose stub tag h.choose_spec htag)
  · rename_i h
    exact (h ⟨stub, htag⟩).elim

/-- For one marked incoming direction, the completed physical trace fixes
the only candidate left start and the mark for its erasure inverse. -/
noncomputable def passageMarkedCircuitCandidates (cut : Finset Vertex) (output : Config)
    (tag : Dart) : Finset Config :=
  match passageTraceStart cut output tag with
  | none => ∅
  | some stub => markedCircuitCandidatesAtTag stub output tag

theorem passageMarkedCircuitCandidates_card_le (cut : Finset Vertex) (output : Config)
    (tag : Dart) : (passageMarkedCircuitCandidates cut output tag).card ≤ 2 := by
  unfold passageMarkedCircuitCandidates
  split
  · simp
  · exact markedCircuitCandidatesAtTag_card_le _ _ _

theorem mem_passageMarkedCircuitCandidates {cut : Finset Vertex} (stub : CutStub cut)
    (output old : Config) (tag : Dart) (htag : tag ∈ stub.trace output)
    (hold : old ∈ markedCircuitCandidatesAtTag stub output tag) :
    old ∈ passageMarkedCircuitCandidates cut output tag := by
  rwa [passageMarkedCircuitCandidates, passageTraceStart_eq_some stub output tag htag]

/-- At a marked head the incoming direction determines the physical bond. -/
def passageIncomingDart (y : Vertex) (d : Direction) : Dart := ⟨y - d.step, d⟩

@[simp] theorem passageIncomingDart_head (y : Vertex) (d : Direction) :
    (passageIncomingDart y d).head = y := by
  simp [passageIncomingDart, Dart.head]

/-- An active passage has four possible incoming directions. For any
fixed template cut, there are at most eight old physical fields. -/
noncomputable def passageHeadCircuitCandidates (cut : Finset Vertex) (output : Config)
    (y : Vertex) : Finset Config := by
  classical
  exact Finset.univ.biUnion fun d : Direction =>
    passageMarkedCircuitCandidates cut output (passageIncomingDart y d)

theorem passageHeadCircuitCandidates_card_le (cut : Finset Vertex) (output : Config) (y : Vertex) :
    (passageHeadCircuitCandidates cut output y).card ≤ 8 := by
  classical
  exact (Finset.card_biUnion_le_card_mul _ _ 2 (fun _ _ => passageMarkedCircuitCandidates_card_le _ _ _)).trans
    (by decide)

theorem mem_passageHeadCircuitCandidates {cut : Finset Vertex} (stub : CutStub cut)
    (output old : Config) (tag : Dart) (htag : tag ∈ stub.trace output)
    (hold : old ∈ markedCircuitCandidatesAtTag stub output tag) :
    old ∈ passageHeadCircuitCandidates cut output tag.head := by
  classical
  have htag' : passageIncomingDart tag.head tag.direction = tag := by
    apply Dart.ext
    · simp [passageIncomingDart, Dart.head]
    · rfl
  exact Finset.mem_biUnion.mpr ⟨tag.direction, Finset.mem_univ _, htag'.symm ▸
    mem_passageMarkedCircuitCandidates stub output old tag htag hold⟩

end DepthInverse

end Lorentz.Transport
