module

public import Lorentz.Transport.ContactCatalog
public import Lorentz.Transport.ContactRetention
public import Lorentz.Transport.OutputInverse

@[expose] public section

namespace Lorentz.Transport

open Geometry Surgery

/-- Each actual rounded return at a supporting extremum produces its
erased first contact with the physical circuit. This choice is available
before any startup or auxiliary clocks are inspected. -/
theorem transportReturn_firstContact {cut : Finset Vertex} {ω : Config} {near far : Vertex}
    {s : ℕ} (R : LowerGridReturns cut ω near s) (hs : 0 < s) (tag : Dart)
    (hp : Periodic ω tag) (walk : List Dart) (hw : EdgeWalk near walk far)
    (hsub : ∀ d ∈ walk, d ∈ circuitTrace ω tag)
    (hinner : ∀ d ∈ walk, near.2 ≤ d.tail.2 ∧ near.2 ≤ d.head.2)
    (hspan : near.2 + 8 * (s : ℤ) ≤ far.2) (ret : R.returns) :
    ∃ base : Arrival, contactWith ((circuitTrace ω tag).map Dart.head).toFinset
      (indexedArrivals (ret.val.trace ω).dropLast) = some base := by
  refine supporting_return_firstContact_circuit ret.val ω tag (R.last ret) hp (R.last_eq ret)
    near far walk hw hsub s (lowerSupportOrigin near s).1 (lowerSupportOrigin near s).2
    (by exact_mod_cast hs) (R.line_eq ret) (R.bracket hs ret)
    (lowerSupport_near_geometry near s hs).1 (lowerSupport_near_geometry near s hs).2.1
    (R.tube ret) (fun d hd ↦ supportTube_midpoint_far_row near far s hs hspan d (R.tube ret d hd)) ?_
  intro d hd
  exact R.inner hs ret d (hinner d hd)

/-- The supporting return's endpoint vertices stay close to its row.
This bound includes a half-step beyond the midpoint tube. -/
theorem transportReturn_vertex_row_le {cut : Finset Vertex} {ω : Config} {near : Vertex} {s : ℕ}
    (R : LowerGridReturns cut ω near s) (ret : R.returns)
    (d : Dart) (hd : d ∈ ret.val.trace ω) (x : Vertex) (hx : x = d.tail ∨ x = d.head) :
    (x.2 : ℝ) ≤ (lowerSupportRow near.2 s : ℝ) + 23 * s / 4 + 1/2 := by
  have hm := R.tube ret d hd
  have hrow : (d.point (1/2)).2 - (lowerSupportRow near.2 s : ℝ) ≤ 23 * (s : ℝ) / 4 := by
    rcases hm with ⟨_,_,h⟩ | ⟨_,_,h⟩ | ⟨_,h⟩
    · exact h
    · exact h
    · have hY := (abs_le.mp h).2
      change (d.point (1/2)).2 - (lowerSupportRow near.2 s : ℝ) - 11 * (s : ℝ)/2 ≤ (s : ℝ)/4 at hY
      linarith only [hY]
  have hdist := (le_max_right _ _).trans (dart_midpoint_distance d x hx)
  change |(x.2 : ℝ) - (d.point (1/2)).2| ≤ 1/2 at hdist
  linarith only [hrow,(abs_le.mp hdist).2]

/-- On either end of its dyadic band, the concrete transport return is
strictly shallower than the source's first-depth line. -/
theorem transportReturn_shallow {cut : Finset Vertex} {ω : Config} {near : Vertex} {s : ℕ}
    (R : LowerGridReturns cut ω near s) (hs : 0 < s) (ret : R.returns)
    (depth : CutLine) (haxis : depth.axis = .vertical)
    (hlevel : depth.level = (lowerSupportRow near.2 s : ℝ) + 12 * s + 1 / 2)
    (d : Dart) (hd : d ∈ ret.val.trace ω) : ¬ depth.Straddles d := by
  have hs₁ : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hend (x : Vertex) (hx : x = d.tail ∨ x = d.head) : (x.2 : ℝ) < depth.level := by
    have hb := transportReturn_vertex_row_le R ret d hd x hx
    rw [hlevel]
    linarith only [hb,hs₁]
  unfold CutLine.Straddles
  rw [haxis]
  change ¬ (((d.tail.2 : ℝ) < depth.level ∧ depth.level < (d.head.2 : ℝ)) ∨
    ((d.head.2 : ℝ) < depth.level ∧ depth.level < (d.tail.2 : ℝ)))
  exact fun h ↦ h.elim (fun h ↦ (hend d.head (Or.inr rfl)).not_gt h.2)
    (fun h ↦ (hend d.tail (Or.inl rfl)).not_gt h.2)

private theorem edgeWalk_straddles_of_span (line : CutLine) {a b : Vertex} {walk : List Dart}
    (h : EdgeWalk a walk b) (ha : line.axis.coord a.toPoint < line.level)
    (hb : line.level < line.axis.coord b.toPoint) : ∃ e ∈ walk, line.Straddles e := by
  induction h with
  | nil v => exact (lt_asymm ha hb).elim
  | @cons e l v h ih =>
    by_cases he : line.level < line.axis.coord e.head.toPoint
    · exact ⟨e, List.mem_cons_self, Or.inl ⟨ha, he⟩⟩
    · have hn : line.axis.coord e.head.toPoint < line.level :=
        lt_of_le_of_ne (le_of_not_gt he) (line.no_vertex e.head)
      obtain ⟨d,hd,hcross⟩ := ih hn hb
      exact ⟨d, List.mem_cons_of_mem _ hd, hcross⟩

theorem transport_dart_row_step (d : Dart) :
    (d.head.2 : ℝ) ≤ (d.tail.2 : ℝ) + 1 ∧ (d.tail.2 : ℝ) ≤ (d.head.2 : ℝ) + 1 := by
  rcases d with ⟨⟨x,y⟩,dir⟩
  cases dir <;> simp [Dart.head, Direction.step] <;> linarith

/-- The actual supporting contact produces both physical inserted
traversals and both first-depth inverses. A 16-unit circuit span gives
a crossing of the 12-unit depth line safely inside the inserted part. -/
theorem transportReturn_register_two_outputs {cut : Finset Vertex} {ω : Config} {near far : Vertex}
    {s : ℕ} (R : LowerGridReturns cut ω near s) (hs : 0 < s) (tag : Dart) (hp : Periodic ω tag)
    (hconfined : ∀ d ∈ circuitTrace ω tag, d.head ∈ cut ∧ d.tail ∈ cut)
    (walk : List Dart) (hw : EdgeWalk near walk far)
    (hsub : ∀ d ∈ walk, d ∈ circuitTrace ω tag)
    (hinner : ∀ d ∈ walk, near.2 ≤ d.tail.2 ∧ near.2 ≤ d.head.2)
    (hspan : near.2 + 16 * (s : ℤ) ≤ far.2) (ret : R.returns)
    (depth : CutLine) (haxis : depth.axis = .vertical)
    (hlevel : depth.level = (lowerSupportRow near.2 s : ℝ) + 12 * s + 1/2) :
    ∃ (base : Arrival) (a b : Dart) (pre post middle : List Dart) (p p' : Pairing),
      contactWith ((circuitTrace ω tag).map Dart.head).toFinset
        (indexedArrivals ((ret.val.trace ω).dropLast)) = some base ∧ base.dart = a ∧
      ret.val.trace ω = pre ++ a :: successor ω a :: post ∧
      p ≠ ω a.head ∧ p' ≠ ω a.head ∧ switch ω a.head p ≠ switch ω a.head p' ∧
      ret.val.trace (switch ω a.head p) =
        (pre ++ [a]) ++ ((successor ω b :: middle) ++ [b]) ++ (successor ω a :: post) ∧
      ret.val.trace (switch ω a.head p') =
        (pre ++ [a]) ++ (((successor ω b :: middle) ++ [b]).reverse.map Dart.reverse) ++
          (successor ω a :: post) ∧
      ω ∈ depthMarkedCircuitCandidates ret.val (switch ω a.head p) depth ∧
      ω ∈ depthMarkedCircuitCandidates ret.val (switch ω a.head p') depth ∧
      (∀ d ∈ (successor ω b :: middle) ++ [b], d.head ≠ a.head →
        ω ∈ passageHeadCircuitCandidates cut (switch ω a.head p) d.head) ∧
      (∀ d ∈ ((successor ω b :: middle) ++ [b]).reverse.map Dart.reverse, d.head ≠ a.head →
        ω ∈ passageHeadCircuitCandidates cut (switch ω a.head p') d.head) ∧
      a.head = b.head ∧ TraceSegment.follows ω ((successor ω b :: middle) ++ [b]) ∧
      (((successor ω b :: middle) ++ [b]).map Dart.bond).Nodup ∧
      Disjoint (TraceSegment.support (ret.val.trace ω))
        (TraceSegment.support ((successor ω b :: middle) ++ [b])) ∧
      (∀ d ∈ ((successor ω b :: middle) ++ [b]), d ∈ circuitTrace ω tag) ∧
      circuitTrace ω (successor ω b) = (successor ω b :: middle) ++ [b] ∧
      (∃ d ∈ middle, depth.Straddles d) ∧
      (∀ y, y ≠ a.head → (∃ d ∈ circuitTrace ω tag, d.head = y) →
        ω ∈ passageHeadCircuitCandidates cut (switch ω a.head p) y ∧
        ω ∈ passageHeadCircuitCandidates cut (switch ω a.head p') y) := by
  let C := circuitTrace ω tag
  let sites := (C.map Dart.head).toFinset
  obtain ⟨base, hfirst⟩ := transportReturn_firstContact R hs tag hp walk hw hsub hinner
    (show near.2 + 8 * (s : ℤ) ≤ far.2 by omega) ret
  let a := base.dart
  have hkeep : base ∈ eraseCutTrace ret.val ω := List.mem_of_find?_eq_some hfirst
  have hmem := (eraseCutTrace_sublist ret.val ω).subset hkeep
  have ha := arrivals_mem_dart hmem
  have hsite : base.site ∈ sites := by
    have hm := List.find?_some (p := fun x : Arrival ↦ decide (x.site ∈ sites)) hfirst
    exact of_decide_eq_true hm
  obtain ⟨b,hb,hhead⟩ := List.mem_map.mp (List.mem_toFinset.mp hsite)
  have hh : a.head = b.head := hhead.symm
  obtain ⟨pre,post,htrace⟩ := terminal_trace_split_at ret.val ω a ha
  obtain ⟨middle,hrotate,hmemRot,hclosed⟩ := circuitTrace_after_contact hp hb
  let C' := (successor ω b :: middle) ++ [b]
  have hmemC (d : Dart) : d ∈ C' ↔ d ∈ C := by
    change d ∈ ((successor ω b :: middle) ++ [b]) ↔ _
    rw [← hrotate]
    exact hmemRot d
  have hsites : (C'.map Dart.head).toFinset = sites := by
    ext x
    simp only [List.mem_toFinset, List.mem_map, sites, hmemC]
  have htime : base = ⟨a,pre.length+1⟩ := by
    have hsplit : (ret.val.trace ω).dropLast = pre ++ a :: (successor ω a :: post).dropLast := by
      rw [htrace, List.dropLast_append_cons, List.dropLast_cons_cons]
    rw [hsplit, indexedArrivals_split, List.mem_append, List.mem_cons] at hmem
    rcases hmem with h | h | h
    · have hdup : a ∈ pre := arrivals_mem_dart h
      have hn := ret.val.trace_bond_nodup ω
      rw [htrace, List.map_append, List.nodup_append] at hn
      exact (hn.2.2 a.bond (List.mem_map_of_mem hdup) a.bond (by simp) rfl).elim
    · exact h
    · have hdup : a ∈ successor ω a :: post :=
        List.mem_of_mem_dropLast (arrivalsFrom_mem_dart h)
      have hn := ret.val.trace_bond_nodup ω
      rw [htrace, List.map_append, List.nodup_append, List.map_cons, List.nodup_cons] at hn
      exact (hn.2.1.1 (List.mem_map_of_mem hdup)).elim
  have hfirst' : contactWith (C'.map Dart.head).toFinset (indexedArrivals (ret.val.trace ω).dropLast) =
      some ⟨a,pre.length+1⟩ := by rw [hsites, hfirst, ← htime]
  have hfollows : TraceSegment.follows ω C' := by
    rw [hrotate] at hclosed
    exact (List.isChain_append.mp hclosed).1
  have hnodup : (C'.map Dart.bond).Nodup := by
    dsimp only [C']
    rw [← hrotate]
    exact circuitTrace_bond_nodup ω (successor ω b)
  have hdis : Disjoint (TraceSegment.support (ret.val.trace ω)) (TraceSegment.support C') := by
    apply (circuitTrace_disjoint_terminal ω tag hp ret.val hconfined).mono_right
    intro bond h
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    exact List.mem_toFinset.mpr (List.mem_map_of_mem ((hmemC e).mp he))
  have hshallow (d : Dart) (hd : d ∈ pre ++ [a]) : ¬ depth.Straddles d :=
    transportReturn_shallow R hs ret depth haxis hlevel d (by
      rw [htrace]
      rcases List.mem_append.mp hd with hm | hm
      · simp [hm]
      · have heq := List.mem_singleton.mp hm
        subst d
        simp)
  have hs₁ : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hmargin := lowerSupportRow_margin near.2 s hs
  have hlo : (s : ℝ) < (near.2 : ℝ) - lowerSupportRow near.2 s := by exact_mod_cast hmargin.1
  have hhi : (near.2 : ℝ) - lowerSupportRow near.2 s ≤ 2 * (s : ℝ) := by exact_mod_cast hmargin.2
  have hfar : (near.2 : ℝ) + 16 * (s : ℝ) ≤ far.2 := by exact_mod_cast hspan
  have hlowLine : depth.axis.coord near.toPoint < depth.level := by
    rw [haxis,hlevel]
    change (near.2 : ℝ) < _
    linarith only [hhi,hs₁]
  have hhighLine : depth.level < depth.axis.coord far.toPoint := by
    rw [haxis,hlevel]
    change _ < (far.2 : ℝ)
    linarith only [hfar,hlo,hs₁]
  obtain ⟨e,he,heDeep⟩ := edgeWalk_straddles_of_span depth hw hlowLine hhighLine
  have he' := (hmemC e).mpr (hsub e he)
  have hbLow : ((b.head.2 : ℤ) : ℝ) + 1 < depth.level := by
    have haa : a ∈ ret.val.trace ω := List.mem_of_mem_dropLast ha
    have hb := transportReturn_vertex_row_le R ret a haa a.head (Or.inr rfl)
    rw [← hh,hlevel]
    linarith only [hb,hs₁]
  have hnot (d : Dart) (hlo : (d.tail.2 : ℝ) < depth.level) (hhi : (d.head.2 : ℝ) < depth.level) :
      ¬ depth.Straddles d := by
    unfold CutLine.Straddles
    rw [haxis]
    exact fun h ↦ h.elim (fun h ↦ hhi.not_gt h.2) (fun h ↦ hlo.not_gt h.2)
  have hdeep : ∃ d ∈ middle, depth.Straddles d := by
    rcases List.mem_append.mp he' with h | h
    · rcases List.mem_cons.mp h with h | h
      · subst e
        have hh₁ : ((successor ω b).tail.2 : ℝ) + 1 < depth.level := by rwa [successor_tail]
        exact (hnot _ (by linarith only [hh₁]) ((transport_dart_row_step _).1.trans_lt hh₁) heDeep).elim
      · exact ⟨e,h,heDeep⟩
    · have heq : e = b := List.mem_singleton.mp h
      subst e
      exact (hnot _ ((transport_dart_row_step _).2.trans_lt hbLow) (by linarith only [hbLow]) heDeep).elim
  obtain ⟨hne,hne',hneq,hout,hout',hinv,hinv',hpass,hpass'⟩ :=
    terminal_cycle_insert_two_depth_inverses ret.val ω a b pre post middle depth htrace
      hfollows hnodup (fun d hd ↦ (hconfined d ((hmemC d).mp hd)).1) hh hdis hfirst' hshallow hdeep
  refine ⟨base,a,b,pre,post,middle,_,_,hfirst,rfl,htrace,hne,hne',hneq,hout,hout',hinv,hinv',hpass,hpass',
    hh,hfollows,hnodup,hdis,fun d hd ↦ (hmemC d).mp hd,hrotate,hdeep,?_⟩
  intro y hy hvisit
  obtain ⟨d,hd,hy'⟩ := hvisit
  have hsucc : successor ω d ∈ circuitTrace ω tag := by
    obtain ⟨n,hn⟩ := (mem_circuitTrace_iff hp).mp hd
    exact (mem_circuitTrace_iff hp).mpr ⟨n+1,by
      rw [Function.iterate_succ_apply',hn]⟩
  have hrev : (successor ω d).reverse ∈ C'.reverse.map Dart.reverse :=
    List.mem_map_of_mem (List.mem_reverse.mpr ((hmemC _).mpr hsucc))
  have hhead : ((successor ω d).reverse).head = y := by
    rwa [Dart.head_reverse, successor_tail]
  exact ⟨hy' ▸ hpass d ((hmemC _).mpr hd) (hy' ▸ hy),
    hhead ▸ hpass' _ hrev (hhead ▸ hy)⟩

end Lorentz.Transport
