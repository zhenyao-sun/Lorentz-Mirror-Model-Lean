module

public import Lorentz.Transport.RegisteredContactOutputs
public import Lorentz.Transport.OrientedDepthOutput

@[expose] public section

namespace Lorentz.Transport

open Exposure Geometry Surgery Function
open scoped Classical

namespace RetainedContactChart

variable {ω : Config} {tag : Dart} {mark : Vertex} {r v : ℕ}

def row (C : RetainedContactChart ω tag mark r v) (k : Fin 256) : ℤ :=
  -externalLineIndex (-C.near.2) (transportRouteUnit v k)

theorem lowerSupportRow_eq_row (C : RetainedContactChart ω tag mark r v) (k : Fin 256) :
    lowerSupportRow C.near.2 (transportRouteUnit v k) = C.row k * (transportRouteUnit v k : ℤ) := by
  simp [row,lowerSupportRow]

theorem cut_eq_row (C : RetainedContactChart ω tag mark r v) (k : Fin 256) :
    C.cut k = transportCutAtIndex r v k (C.row k) := transportSupportCut_eq_atIndex r v k C.near

private theorem chartSlab_row_le (C : RetainedContactChart ω tag mark r v) (hv : 530 ≤ v) (k : Fin 256)
    (x : Vertex) (hx : (x.2 : ℝ) ≤ C.near.2 + 2 * (2 : ℝ)^v) :
    x.2 ≤ C.row k * (transportRouteUnit v k : ℤ) + 3 * (2 : ℤ)^v := by
  have hs : 0 < transportRouteUnit v k := by unfold transportRouteUnit; positivity
  have hnear := (lowerSupportRow_margin C.near.2 _ hs).2
  have hr : (C.near.2 : ℝ) - (C.row k : ℝ) * transportRouteUnit v k ≤ 2 * transportRouteUnit v k := by
    rw [← Int.cast_natCast (transportRouteUnit v k),← Int.cast_mul,← C.lowerSupportRow_eq_row]
    exact_mod_cast hnear
  have hunit := transportCircuit_unit_le_span v hv k
  have hsR : (0 : ℝ) ≤ transportRouteUnit v k := Nat.cast_nonneg _
  exact_mod_cast (show (x.2 : ℝ) ≤ (C.row k : ℝ) * transportRouteUnit v k + 3*(2 : ℝ)^v by
    linarith only [hx,hr,hunit,hsR])

theorem confined_depthSlab (C : RetainedContactChart ω tag mark r v)
    (hb : circuitInBin (circuitTrace ω tag) v) (hv : 530 ≤ v) (k : Fin 256) :
    ∀ d ∈ circuitTrace C.field C.start,
      d.head ∈ transportDepthSlab r v k (C.row k) ∧ d.tail ∈ transportDepthSlab r v k (C.row k) := by
  intro d hd
  have hc := C.confined k d hd
  rw [C.cut_eq_row] at hc
  have ht := circuitTrace_head_of_incident C.periodic ⟨d,hd,Or.inl rfl⟩
  exact ⟨Finset.mem_filter.mpr ⟨hc.1,C.chartSlab_row_le hv k d.head (C.chartVertex_row_le hb d.head ⟨d,hd,rfl⟩)⟩,
    Finset.mem_filter.mpr ⟨hc.2,C.chartSlab_row_le hv k d.tail (C.chartVertex_row_le hb d.tail ht)⟩⟩

noncomputable def slabReturns (C : RetainedContactChart ω tag mark r v) (k : Fin 256) :
    LowerGridReturns (transportDepthSlab r v k (C.row k)) C.field C.near (transportRouteUnit v k) :=
  lowerReturnSupply _ _ _ _

/-- Moving the upper edge of the template cut to the top of the
scoring slab preserves the actual old return. Its start, its first
contact, and its erased trace can use the same template. -/
theorem returnInDepthSlab (C : RetainedContactChart ω tag mark r v) (hv : 530 ≤ v)
    (k : Fin 256) (ret : (C.returns k).returns) :
    ∃ a : (C.slabReturns k).returns, a.val.dart = ret.val.dart ∧ a.val.trace C.field = ret.val.trace C.field := by
  have hs : 0 < transportRouteUnit v k := by unfold transportRouteUnit; positivity
  let newCut := transportDepthSlab r v k (C.row k)
  have hSub : newCut ⊆ C.cut k := by rw [C.cut_eq_row]; exact Finset.filter_subset _ _
  have hbefore (e : Dart) (he : e ∈ (ret.val.trace C.field).dropLast) : e.head ∈ newCut := by
    obtain ⟨i,hi,heq⟩ := List.mem_iff_getElem.mp he
    have hi' : i < ret.val.exitIndex C.field := by
      simpa only [List.length_dropLast,CutStub.trace_length,Nat.add_sub_cancel] using hi
    rw [List.getElem_dropLast,CutStub.trace_getElem] at heq
    have hold : e.head ∈ C.cut k := heq ▸ ret.val.head_before_exitIndex _ hi'
    rw [C.cut_eq_row] at hold
    have hr := transportReturn_vertex_row_le (C.returns k) ret e (List.mem_of_mem_dropLast he) e.head (Or.inr rfl)
    have hUnit := transportCircuit_unit_le_span v hv k
    have hlowZ := (lowerSupportRow_margin C.near.2 _ hs).1
    have hlow : (lowerSupportRow C.near.2 (transportRouteUnit v k) : ℝ) ≤ C.near.2 := by
      exact_mod_cast (by omega : lowerSupportRow C.near.2 (transportRouteUnit v k) ≤ C.near.2)
    have hsR : (1 : ℝ) ≤ transportRouteUnit v k := by exact_mod_cast hs
    have hr' : (e.head.2 : ℝ) ≤ C.near.2 + 2*(2 : ℝ)^v := by
      linarith only [hr,hUnit,hlow,hsR]
    exact Finset.mem_filter.mpr ⟨hold,C.chartSlab_row_le hv k e.head hr'⟩
  obtain ⟨a,hD,hT⟩ := restrictCutStub_same_trace hSub ret.val C.field hbefore
  have hret : lowerReturnTest C.near (transportRouteUnit v k) (ret.val.trace C.field) :=
    (Finset.mem_filter.mp ret.property).2
  have ha : a ∈ (C.slabReturns k).returns := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hT.symm ▸ hret⟩
  exact ⟨⟨a,ha⟩,hD,hT⟩

/-- The same actual return and first contact, now registered on the
scoring slab. Both inserted orientations decode at their first deep
hit on this slab, and the outside portions are exactly the old ones. -/
structure SlabContact (C : RetainedContactChart ω tag mark r v) (k : Fin 256)
    (ret : (C.returns k).returns) where
  slabStub : (C.slabReturns k).returns
  old_trace : slabStub.val.trace C.field = ret.val.trace C.field
  base : Arrival
  returnDart : Dart
  circuitDart : Dart
  pre : List Dart
  middle : List Dart
  post : List Dart
  pairing₁ : Pairing
  pairing₂ : Pairing
  base_eq : base.dart = returnDart
  firstContact : contactWith ((circuitTrace C.field C.start).map Dart.head).toFinset
    (indexedArrivals ((ret.val.trace C.field).dropLast)) = some base
  old_split : slabStub.val.trace C.field = pre ++ returnDart :: successor C.field returnDart :: post
  different₁ : pairing₁ ≠ C.field returnDart.head
  different₂ : pairing₂ ≠ C.field returnDart.head
  two_distinct : pairing₁ ≠ pairing₂
  new_trace₁ : slabStub.val.trace (switch C.field returnDart.head pairing₁) =
    (pre ++ [returnDart]) ++ ((successor C.field circuitDart :: middle) ++ [circuitDart]) ++
      (successor C.field returnDart :: post)
  new_trace₂ : slabStub.val.trace (switch C.field returnDart.head pairing₂) =
    (pre ++ [returnDart]) ++ (((successor C.field circuitDart :: middle) ++ [circuitDart]).reverse.map Dart.reverse) ++
      (successor C.field returnDart :: post)
  inverse₁ : C.field ∈ depthMarkedCircuitCandidates slabStub.val (switch C.field returnDart.head pairing₁)
    (transportSlabDepth v k (C.row k))
  inverse₂ : C.field ∈ depthMarkedCircuitCandidates slabStub.val (switch C.field returnDart.head pairing₂)
    (transportSlabDepth v k (C.row k))
  same_head : returnDart.head = circuitDart.head
  circuit_follows : TraceSegment.follows C.field ((successor C.field circuitDart :: middle) ++ [circuitDart])
  circuit_bonds : (((successor C.field circuitDart :: middle) ++ [circuitDart]).map Dart.bond).Nodup
  disjoint_bonds : Disjoint (TraceSegment.support (slabStub.val.trace C.field))
    (TraceSegment.support ((successor C.field circuitDart :: middle) ++ [circuitDart]))
  actual_circuit : ∀ e ∈ ((successor C.field circuitDart :: middle) ++ [circuitDart]),
    e ∈ circuitTrace C.field C.start
  circuit_trace :
    circuitTrace C.field (successor C.field circuitDart) = (successor C.field circuitDart :: middle) ++ [circuitDart]
  deep_hit : ∃ e ∈ middle, (transportSlabDepth v k (C.row k)).Straddles e

theorem exists_slabContact (C : RetainedContactChart ω tag mark r v)
    (hb : circuitInBin (circuitTrace ω tag) v) (hv : 530 ≤ v) (k : Fin 256)
    (ret : (C.returns k).returns) : Nonempty (SlabContact C k ret) := by
  obtain ⟨stub,_,hOld⟩ := C.returnInDepthSlab hv k ret
  let u := transportRouteUnit v k
  let depth := transportSlabDepth v k (C.row k)
  have hlevel : depth.level = (lowerSupportRow C.near.2 u : ℝ) + 12 * (u : ℝ) + 1/2 := by
    unfold depth
    rw [transportSlabDepth_eq,C.lowerSupportRow_eq_row,Int.cast_mul,Int.cast_natCast]
  obtain ⟨base,a,b,pre,post,middle,p₁,p₂,hFirst,hBase,hOldSplit,h₁,h₂,hne,hnew₁,hnew₂,
    hi₁,hi₂,_,_,hsame,hfollow,hbonds,hdis,hactual,hTrace,hdeep,_⟩ :=
    transportReturn_register_two_outputs (C.slabReturns k) (by unfold transportRouteUnit; positivity)
      C.start C.periodic (C.confined_depthSlab hb hv k) C.walk C.walk_ends C.walk_on
      (fun e he ↦ C.lower e (C.walk_on e he)) (C.span_unit hv k) stub depth rfl hlevel
  exact ⟨⟨stub,hOld,base,a,b,pre,middle,post,p₁,p₂,hBase,hOld ▸ hFirst,hOldSplit,h₁,h₂,
    (fun h ↦ hne (by rw [h])),hnew₁,hnew₂,hi₁,hi₂,hsame,hfollow,hbonds,hdis,hactual,hTrace,hdeep⟩⟩

namespace SlabContact

variable {C : RetainedContactChart ω tag mark r v} {k : Fin 256} {ret : (C.returns k).returns}

noncomputable def physicalSite (U : SlabContact C k ret) : Vertex :=
  (rotateVertex.symm^[C.turn.val]) U.returnDart.head

noncomputable def physicalPairing (p : Pairing) : Pairing :=
  (Pairing.swapTurns.symm^[C.turn.val]) p

noncomputable def physicalPrefix (U : SlabContact C k ret) : List Dart :=
  (U.pre ++ [U.returnDart]).map (turnDartEquiv C.turn.val).symm

noncomputable def physicalCircuit (U : SlabContact C k ret) : List Dart :=
  ((successor C.field U.circuitDart :: U.middle) ++ [U.circuitDart]).map (turnDartEquiv C.turn.val).symm

noncomputable def physicalSuffix (U : SlabContact C k ret) : List Dart :=
  (successor C.field U.returnDart :: U.post).map (turnDartEquiv C.turn.val).symm

theorem physicalSwitch_rotates (U : SlabContact C k ret) (p : Pairing) :
    (rotateConfig^[C.turn.val]) (switch ω U.physicalSite (physicalPairing (C := C) p)) =
      switch C.field U.returnDart.head p := by
  have hV : Function.RightInverse (rotateVertex.symm^[C.turn.val]) (rotateVertex^[C.turn.val]) :=
    Function.RightInverse.iterate (Equiv.apply_symm_apply rotateVertex) _
  have hP : Function.RightInverse (Pairing.swapTurns.symm^[C.turn.val]) (Pairing.swapTurns^[C.turn.val]) :=
    Function.RightInverse.iterate (Equiv.apply_symm_apply Pairing.swapTurns) _
  rw [rotateConfig_switch_iterate,show (rotateVertex^[C.turn.val]) U.physicalSite = _ from hV _,
    show (Pairing.swapTurns^[C.turn.val]) (physicalPairing (C := C) p) = _ from hP _]

theorem physicalPairing_ne_old (U : SlabContact C k ret) (p : Pairing)
    (hp : p ≠ C.field U.returnDart.head) : physicalPairing (C := C) p ≠ ω U.physicalSite := by
  intro h
  have hself : switch ω U.physicalSite (physicalPairing (C := C) p) = ω := by
    funext y
    by_cases hy : y = U.physicalSite
    · subst y
      exact (switch_at _ _ _).trans h
    · exact switch_eq_of_ne _ _ _ _ hy
  have he := congrFun (U.physicalSwitch_rotates p) U.returnDart.head
  rw [hself,switch_at] at he
  exact hp he.symm

private theorem physicalSlabStub_trace (U : SlabContact C k ret) (p : Pairing) :
    let pairing := physicalPairing (C := C) p
    let ψ := turnDartEquiv C.turn.val
    let physical := orientedDepthSlab r v C.turn k (C.row k)
    ∃ a : CutStub physical,
      ψ a.dart = U.slabStub.val.dart ∧
      a.trace (switch ω U.physicalSite pairing) =
        (U.slabStub.val.trace (switch C.field U.returnDart.head p)).map ψ.symm := by
  intro pairing ψ physical
  obtain ⟨a,ha,ht⟩ := pullbackCutStub_trace C.turn.val (mem_orientedDepthSlab r v C.turn k (C.row k))
    U.slabStub.val (switch ω U.physicalSite pairing)
  refine ⟨a,ha,?_⟩
  rw [U.physicalSwitch_rotates p] at ht
  rw [ht,List.map_map]
  have he : (ψ.symm : Dart → Dart) ∘ (Dart.rotate^[C.turn.val]) = id := by
    funext d
    exact ψ.symm_apply_apply d
  rw [he,List.map_id]

/-- The first inserted physical orientation in the original energy
graph follows the corresponding original-coordinate slab stub. -/
theorem physicalTrace₁ (U : SlabContact C k ret) :
    ∃ a : CutStub (orientedDepthSlab r v C.turn k (C.row k)),
      (turnDartEquiv C.turn.val) a.dart = U.slabStub.val.dart ∧
      a.trace (switch ω U.physicalSite (physicalPairing (C := C) U.pairing₁)) =
        U.physicalPrefix ++ U.physicalCircuit ++ U.physicalSuffix := by
  obtain ⟨a,ha,ht⟩ := U.physicalSlabStub_trace U.pairing₁
  refine ⟨a,ha,?_⟩
  rw [ht,U.new_trace₁,List.map_append,List.map_append]
  rfl

private theorem turnDartEquiv_symm_reverse (turn : ℕ) (e : Dart) :
    (turnDartEquiv turn).symm e.reverse = ((turnDartEquiv turn).symm e).reverse := by
  have he (d : Dart) : (Dart.rotate^[turn]) d.reverse = ((Dart.rotate^[turn]) d).reverse := by
    induction turn with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply',iterate_succ_apply',ih,rotatedDart_reverse]
  apply (turnDartEquiv turn).injective
  rw [Equiv.apply_symm_apply,turnDartEquiv_apply,he,← turnDartEquiv_apply,Equiv.apply_symm_apply]

/-- The second orientation is exactly the reverse inserted circuit
between the very same two physical outside portions. -/
theorem physicalTrace₂ (U : SlabContact C k ret) :
    ∃ a : CutStub (orientedDepthSlab r v C.turn k (C.row k)),
      (turnDartEquiv C.turn.val) a.dart = U.slabStub.val.dart ∧
      a.trace (switch ω U.physicalSite (physicalPairing (C := C) U.pairing₂)) =
        U.physicalPrefix ++ U.physicalCircuit.reverse.map Dart.reverse ++ U.physicalSuffix := by
  obtain ⟨a,ha,ht⟩ := U.physicalSlabStub_trace U.pairing₂
  refine ⟨a,ha,?_⟩
  rw [ht,U.new_trace₂,List.map_append,List.map_append]
  unfold physicalPrefix physicalCircuit physicalSuffix
  rw [List.map_map,List.map_reverse,List.map_reverse,List.map_map]
  have hr : ((turnDartEquiv C.turn.val).symm : Dart → Dart) ∘ Dart.reverse =
      Dart.reverse ∘ ((turnDartEquiv C.turn.val).symm : Dart → Dart) :=
    funext (turnDartEquiv_symm_reverse C.turn.val)
  rw [hr]

theorem physicalInverse₁ (U : SlabContact C k ret) :
    ω ∈ orientedDepthStubCandidates U.slabStub.val C.turn
      (switch ω U.physicalSite (physicalPairing (C := C) U.pairing₁)) (transportSlabDepth v k (C.row k)) := by
  apply mem_orientedDepthStubCandidates
  rw [U.physicalSwitch_rotates]
  unfold depthStubCircuitCandidates
  exact Finset.mem_union_left _ U.inverse₁

theorem physicalInverse₂ (U : SlabContact C k ret) :
    ω ∈ orientedDepthStubCandidates U.slabStub.val C.turn
      (switch ω U.physicalSite (physicalPairing (C := C) U.pairing₂)) (transportSlabDepth v k (C.row k)) := by
  apply mem_orientedDepthStubCandidates
  rw [U.physicalSwitch_rotates]
  unfold depthStubCircuitCandidates
  exact Finset.mem_union_left _ U.inverse₂

/-- The old return lies strictly on the shallow side of the scoring
line, while the actual inserted circuit crosses it in its interior. -/
theorem physicalDepthCrossing (U : SlabContact C k ret) :
    let depth := orientedSlabDepth v C.turn k (C.row k)
    (∀ d ∈ U.physicalPrefix, ¬ depth.Straddles d) ∧
    (∀ d ∈ U.physicalSuffix, ¬ depth.Straddles d) ∧
    (∃ d ∈ U.physicalCircuit, depth.Straddles d) := by
  intro depth
  have hlevel : (transportSlabDepth v k (C.row k)).level =
      (lowerSupportRow C.near.2 (transportRouteUnit v k) : ℝ) + 12 * (transportRouteUnit v k : ℝ) + 1/2 := by
    rw [transportSlabDepth_eq,C.lowerSupportRow_eq_row,Int.cast_mul,Int.cast_natCast]
  have hOld (d : Dart) (hd : d ∈ U.slabStub.val.trace C.field) :
      ¬ (transportSlabDepth v k (C.row k)).Straddles d :=
    transportReturn_shallow (C.slabReturns k) (by unfold transportRouteUnit; positivity)
      U.slabStub (transportSlabDepth v k (C.row k)) rfl hlevel d hd
  have hp (d : Dart) (hd : d ∈ U.physicalPrefix) : ¬ depth.Straddles d := by
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hd
    have he₀ : e ∈ U.slabStub.val.trace C.field := by
      rw [U.old_split,List.mem_append]
      rcases List.mem_append.mp he with he | he
      · exact Or.inl he
      · exact Or.inr (List.mem_cons.mpr (Or.inl (List.mem_singleton.mp he)))
    rw [orientedSlabDepth_straddles,← turnDartEquiv_apply,Equiv.apply_symm_apply]
    exact hOld e he₀
  have hq (d : Dart) (hd : d ∈ U.physicalSuffix) : ¬ depth.Straddles d := by
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hd
    have he₀ : e ∈ U.slabStub.val.trace C.field := by
      rw [U.old_split,List.mem_append]
      exact Or.inr (List.mem_cons_of_mem _ he)
    rw [orientedSlabDepth_straddles,← turnDartEquiv_apply,Equiv.apply_symm_apply]
    exact hOld e he₀
  obtain ⟨e,he,hs⟩ := U.deep_hit
  refine ⟨hp,hq,(turnDartEquiv C.turn.val).symm e,List.mem_map_of_mem (List.mem_append_left _ (List.mem_cons_of_mem _ he)),?_⟩
  rw [orientedSlabDepth_straddles,← turnDartEquiv_apply,Equiv.apply_symm_apply]
  exact hs

/-- Every inserted physical dart belongs to the old contained circuit
and its two endpoints stay in the original-coordinate scoring slab. -/
theorem physicalCircuit_contained (U : SlabContact C k ret)
    (hb : circuitInBin (circuitTrace ω tag) v) (hv : 530 ≤ v) :
    ∀ e ∈ U.physicalCircuit, e ∈ circuitTrace ω tag ∧
      e.head ∈ orientedDepthSlab r v C.turn k (C.row k) ∧
      e.tail ∈ orientedDepthSlab r v C.turn k (C.row k) := by
  intro e he
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp he
  have h := U.actual_circuit d hd
  have hmap := (circuitTrace_rotate_iterate_of_periodic C.periodic_original C.turn.val).2
  change d ∈ circuitTrace ((rotateConfig^[C.turn.val]) ω) ((Dart.rotate^[C.turn.val]) tag) at h
  obtain ⟨a,ha,heq⟩ := List.mem_map.mp (hmap ▸ h)
  have hself : (turnDartEquiv C.turn.val).symm d = a :=
    (Equiv.symm_apply_eq _).mpr heq.symm
  have hc := C.confined_depthSlab hb hv k d (U.actual_circuit d hd)
  have heq' : (turnDartEquiv C.turn.val) a = d := heq
  rw [hself]
  exact ⟨ha,(mem_orientedDepthSlab _ _ _ _ _ _).mpr (by rw [← iterated_rotatedDart_head,← turnDartEquiv_apply,heq']; exact hc.1),
    (mem_orientedDepthSlab _ _ _ _ _ _).mpr (by rw [← iterated_rotatedDart_tail,← turnDartEquiv_apply,heq']; exact hc.2)⟩

/-- The inserted circuit is the entire old circuit started immediately
after its actual original-coordinate contact dart. -/
theorem physicalCircuit_eq_circuitTrace (U : SlabContact C k ret) :
    let b := (turnDartEquiv C.turn.val).symm U.circuitDart
    b ∈ circuitTrace ω tag ∧ U.physicalCircuit = circuitTrace ω (successor ω b) := by
  intro b
  let ψ := turnDartEquiv C.turn.val
  have hbRot : ψ b = U.circuitDart := ψ.apply_symm_apply _
  have hbIn : U.circuitDart ∈ circuitTrace C.field C.start :=
    U.actual_circuit _ (List.mem_append_right _ (List.mem_singleton_self _))
  have ht := (circuitTrace_rotate_iterate_of_periodic C.periodic_original C.turn.val).2
  change U.circuitDart ∈ circuitTrace ((rotateConfig^[C.turn.val]) ω) ((Dart.rotate^[C.turn.val]) tag) at hbIn
  rw [ht] at hbIn
  obtain ⟨a,ha,heq⟩ := List.mem_map.mp hbIn
  have hb : b ∈ circuitTrace ω tag := (ψ.injective (heq.trans hbRot.symm)) ▸ ha
  refine ⟨hb,?_⟩
  obtain ⟨i,hi⟩ := (mem_circuitTrace_iff C.periodic_original).mp hb
  obtain ⟨m,hm,hperiod⟩ := C.periodic_original
  have hperiod' : Periodic ω (successor ω b) := by
    rw [← hi,← iterate_succ_apply' (successor ω) i tag]
    exact ⟨m,hm,(show IsPeriodicPt (successor ω) m tag from hperiod).apply_iterate (i+1)⟩
  have hrot := (circuitTrace_rotate_iterate_of_periodic hperiod' C.turn.val).2
  have hstep : (Dart.rotate^[C.turn.val]) (successor ω b) = successor C.field U.circuitDart := by
    have hstep := (rotate_successor_iterate C.turn.val 1 ω b).symm
    rw [iterate_one,iterate_one] at hstep
    change (Dart.rotate^[C.turn.val]) (successor ω b) = successor C.field (ψ b) at hstep
    rw [hbRot] at hstep
    exact hstep
  rw [hstep] at hrot
  change circuitTrace C.field (successor C.field U.circuitDart) = _ at hrot
  rw [U.circuit_trace] at hrot
  unfold physicalCircuit
  rw [hrot,List.map_map]
  have hψ : ((ψ.symm : Dart → Dart) ∘ (Dart.rotate^[C.turn.val])) = id :=
    funext (fun d ↦ ψ.symm_apply_apply d)
  rw [hψ,List.map_id]

/-- The same original-coordinate stub has the original physical return
as its old trace. Its two output trace registrations can use this
particular stub, since a cut stub is determined by its inward dart. -/
theorem physicalOldTrace (U : SlabContact C k ret) :
    let slab := orientedDepthSlab r v C.turn k (C.row k)
    ∃ a : CutStub slab,
      (turnDartEquiv C.turn.val) a.dart = U.slabStub.val.dart ∧
      a.trace ω = U.physicalPrefix ++ U.physicalSuffix := by
  obtain ⟨a,ha,ht⟩ := pullbackCutStub_trace C.turn.val (mem_orientedDepthSlab r v C.turn k (C.row k))
    U.slabStub.val ω
  have he : ((turnDartEquiv C.turn.val).symm : Dart → Dart) ∘ (Dart.rotate^[C.turn.val]) = id :=
    funext (fun d ↦ (turnDartEquiv C.turn.val).symm_apply_apply d)
  change U.slabStub.val.trace C.field = (a.trace ω).map (Dart.rotate^[C.turn.val]) at ht
  have hm := congrArg (List.map (turnDartEquiv C.turn.val).symm) ht.symm
  rw [List.map_map,he,List.map_id,U.old_split] at hm
  refine ⟨a,ha,hm.trans ?_⟩
  unfold physicalPrefix physicalSuffix
  rw [← List.map_append,List.append_assoc]
  rfl

/-- Both exact output traces and the unchanged outside pieces use one
stub, so their scores refer to the same actual inward physical dart. -/
theorem physicalThreeTraces (U : SlabContact C k ret) :
    let slab := orientedDepthSlab r v C.turn k (C.row k)
    let η₁ := switch ω U.physicalSite (physicalPairing (C := C) U.pairing₁)
    let η₂ := switch ω U.physicalSite (physicalPairing (C := C) U.pairing₂)
    ∃ a : CutStub slab,
      (turnDartEquiv C.turn.val) a.dart = U.slabStub.val.dart ∧
      a.trace ω = U.physicalPrefix ++ U.physicalSuffix ∧
      a.trace η₁ = U.physicalPrefix ++ U.physicalCircuit ++ U.physicalSuffix ∧
      a.trace η₂ = U.physicalPrefix ++ U.physicalCircuit.reverse.map Dart.reverse ++ U.physicalSuffix := by
  obtain ⟨a,ha,hOld⟩ := U.physicalOldTrace
  obtain ⟨a₁,h₁,hTrace₁⟩ := U.physicalTrace₁
  obtain ⟨a₂,h₂,hTrace₂⟩ := U.physicalTrace₂
  have hEq₁ : a₁ = a := by
    cases a
    cases a₁
    congr 1
    exact (turnDartEquiv C.turn.val).injective (h₁.trans ha.symm)
  have hEq₂ : a₂ = a := by
    cases a
    cases a₂
    congr 1
    exact (turnDartEquiv C.turn.val).injective (h₂.trans ha.symm)
  exact ⟨a,ha,hOld,hEq₁ ▸ hTrace₁,hEq₂ ▸ hTrace₂⟩

/-- At the same cut and contact used for the depth inverse, these are
the two converging old darts and the two disjoint old bond supports. -/
theorem physicalOldContact (U : SlabContact C k ret)
    (hb : circuitInBin (circuitTrace ω tag) v) (hv : 530 ≤ v) :
    let slab := orientedDepthSlab r v C.turn k (C.row k)
    let ψ := turnDartEquiv C.turn.val
    let a := ψ.symm U.returnDart
    let b := ψ.symm U.circuitDart
    ∃ st : CutStub slab,
      ψ st.dart = U.slabStub.val.dart ∧
      b ∈ circuitTrace ω tag ∧ a ∈ st.trace ω ∧ successor ω a ∈ st.trace ω ∧
      b.head = a.head ∧ a.head = U.physicalSite ∧
      Disjoint (TraceSegment.support (st.trace ω)) (TraceSegment.support (circuitTrace ω tag)) := by
  intro slab ψ a b
  obtain ⟨st,hst,hOld⟩ := U.physicalOldTrace
  refine ⟨st,hst,U.physicalCircuit_eq_circuitTrace.1,?_,?_,?_,?_,?_⟩
  · rw [hOld]
    exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_append_right _ (List.mem_singleton_self _)))
  · rw [hOld]
    apply List.mem_append_right
    have h : ψ (successor ω a) = successor C.field U.returnDart := by
      have hstep := (rotate_successor_iterate C.turn.val 1 ω a).symm
      rw [iterate_one,iterate_one] at hstep
      change ψ (successor ω a) = successor C.field (ψ a) at hstep
      exact hstep.trans (congrArg (successor C.field) (ψ.apply_symm_apply _))
    have h' : ψ.symm (successor C.field U.returnDart) = successor ω a := (Equiv.symm_apply_eq _).mpr h.symm
    exact List.mem_map.mpr ⟨_,List.mem_cons_self,h'⟩
  · apply rotateVertex.injective.iterate C.turn.val
    rw [← iterated_rotatedDart_head,← iterated_rotatedDart_head]
    change (ψ b).head = (ψ a).head
    rw [ψ.apply_symm_apply,ψ.apply_symm_apply,U.same_head]
  · apply rotateVertex.injective.iterate C.turn.val
    have hV : Function.RightInverse (rotateVertex.symm^[C.turn.val]) (rotateVertex^[C.turn.val]) :=
      Function.RightInverse.iterate (Equiv.apply_symm_apply rotateVertex) _
    rw [← iterated_rotatedDart_head]
    change (ψ a).head = (rotateVertex^[C.turn.val]) U.physicalSite
    rw [ψ.apply_symm_apply]
    exact (hV _).symm
  · apply circuitTrace_disjoint_terminal ω tag C.periodic_original st
    intro e he
    let d := (Dart.rotate^[C.turn.val]) e
    have hMap := (circuitTrace_rotate_iterate_of_periodic C.periodic_original C.turn.val).2
    have hd : d ∈ circuitTrace C.field C.start := hMap.symm ▸ List.mem_map_of_mem he
    have hc := C.confined_depthSlab hb hv k d hd
    exact ⟨(mem_orientedDepthSlab _ _ _ _ _ _).mpr (by rw [← iterated_rotatedDart_head]; exact hc.1),
      (mem_orientedDepthSlab _ _ _ _ _ _).mpr (by rw [← iterated_rotatedDart_tail]; exact hc.2)⟩

/-- Distinct returns of the chosen rounded family cannot have the same
physical contact. Their return bonds are disjoint, and the circuit and
one return already use all four ports at that vertex. -/
theorem return_eq_of_physicalSite_eq {ret' : (C.returns k).returns}
    (U : SlabContact C k ret) (V : SlabContact C k ret')
    (hsite : U.physicalSite = V.physicalSite) : ret = ret' := by
  by_contra hn
  let ζ := C.field
  let a := U.circuitDart
  let b := U.returnDart
  let d := V.returnDart
  have hs : 0 < transportRouteUnit v k := by unfold transportRouteUnit; positivity
  have hDisR := (C.returns k).disjoint hs ret ret' hn
  have hDisC := circuitTrace_disjoint_terminal ζ C.start C.periodic ret.val (C.confined k)
  have hDisC' := circuitTrace_disjoint_terminal ζ C.start C.periodic ret'.val (C.confined k)
  have ha : a ∈ circuitTrace ζ C.start := U.actual_circuit _ (List.mem_append_right _ (List.mem_singleton_self _))
  have ha' : successor ζ a ∈ circuitTrace ζ C.start := U.actual_circuit _ (by simp [a,ζ])
  have hb : b ∈ ret.val.trace ζ := by rw [← U.old_trace,U.old_split]; simp [b]
  have hb' : successor ζ b ∈ ret.val.trace ζ := by rw [← U.old_trace,U.old_split]; simp [b,ζ]
  have hd : d ∈ ret'.val.trace ζ := by rw [← V.old_trace,V.old_split]; simp [d]
  have hab : a.head = b.head := U.same_head.symm
  have had : d.head = a.head := by
    have hV : Function.RightInverse (rotateVertex.symm^[C.turn.val]) (rotateVertex^[C.turn.val]) :=
      Function.RightInverse.iterate (Equiv.apply_symm_apply rotateVertex) _
    have he : b.head = d.head := (hV b.head).symm.trans
      ((congrArg (rotateVertex^[C.turn.val]) hsite).trans (hV d.head))
    exact he.symm.trans hab.symm
  obtain ⟨hne,hsep⟩ := contact_port_hypotheses_of_disjoint ζ _ _ a b ha ha' hb hab hDisC.symm
  have hBond : d.bond ∈ TraceSegment.support (ret'.val.trace ζ) := List.mem_toFinset.mpr (List.mem_map_of_mem hd)
  have contraCircuit (e : Dart) (he : e ∈ circuitTrace ζ C.start) (heq : d.bond = e.bond) : False :=
    Finset.disjoint_left.mp hDisC'.symm (List.mem_toFinset.mpr (List.mem_map_of_mem he)) (heq ▸ hBond)
  have contraReturn (e : Dart) (he : e ∈ ret.val.trace ζ) (heq : d.bond = e.bond) : False :=
    Finset.disjoint_left.mp hDisR (List.mem_toFinset.mpr (List.mem_map_of_mem he)) (heq ▸ hBond)
  rcases contact_consumes_bonds ζ a b d hab had hne hsep with h | h | h | h
  · exact contraCircuit a ha h
  · exact contraReturn b hb h
  · exact contraCircuit (successor ζ a) ha' h
  · exact contraReturn (successor ζ b) hb' h

end SlabContact

end RetainedContactChart

end Lorentz.Transport
