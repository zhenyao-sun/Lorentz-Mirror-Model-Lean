module

public import Lorentz.ExposureCells
public import Lorentz.ExposureForwardArrival
public import Mathlib.Combinatorics.SimpleGraph.Paths

@[expose] public section

namespace Lorentz.Exposure

open Classical Function SimpleGraph

/-- Assign lattice vertices to their nearest cell center, breaking ties
toward the larger index in each coordinate. -/
def entranceCellOfVertex (origin : Vertex) (step : ℕ) (v : Vertex) : Vertex :=
  ((v.1 - origin.1 + (step / 2 : ℕ)) / (step : ℤ),
    (v.2 - origin.2 + (step / 2 : ℕ)) / (step : ℤ))

theorem mem_entranceCellOfVertex_core {origin v : Vertex} {step : ℕ} (ht : 0 < step) :
    v ∈ square (entranceCellCenter origin step (entranceCellOfVertex origin step v)) (step / 2) := by
  have ht' : (0 : ℤ) < step := by exact_mod_cast ht
  have hh : (step : ℤ) ≤ 2 * ((step / 2 : ℕ) : ℤ) + 1 := by omega
  have hcoord (z c : ℤ) :
      c + (step : ℤ) * ((z - c + ((step / 2 : ℕ) : ℤ)) / (step : ℤ)) - (step / 2 : ℕ) ≤ z ∧
      z ≤ c + (step : ℤ) * ((z - c + ((step / 2 : ℕ) : ℤ)) / (step : ℤ)) + (step / 2 : ℕ) := by
    let x := z - c + ((step / 2 : ℕ) : ℤ)
    have h := Int.mul_ediv_add_emod x (step : ℤ)
    have hn := Int.emod_nonneg x ht'.ne'
    have hl := Int.emod_lt_of_pos x ht'
    dsimp only [x] at *
    omega
  rw [mem_square]
  exact ⟨(hcoord v.1 origin.1).1, (hcoord v.1 origin.1).2,
    (hcoord v.2 origin.2).1, (hcoord v.2 origin.2).2⟩

private theorem ediv_close {x y t : ℤ} (ht : 0 < t) (h₁ : x ≤ y + 1) (h₂ : y ≤ x + 1) :
    -1 ≤ y / t - x / t ∧ y / t - x / t ≤ 1 := by
  have hx := Int.ediv_le_ediv ht (show x ≤ y + t by omega)
  have hy := Int.ediv_le_ediv ht (show y ≤ x + t by omega)
  rw [Int.add_ediv_of_dvd_right (dvd_refl t), Int.ediv_self ht.ne'] at hx hy
  omega

private theorem entranceCellOfVertex_dart {origin : Vertex} {step : ℕ} (ht : 0 < step)
    (d : Dart) :
    entranceCellOfVertex origin step d.tail = entranceCellOfVertex origin step d.head ∨
      entranceCellGraph.Adj (entranceCellOfVertex origin step d.tail)
        (entranceCellOfVertex origin step d.head) := by
  by_cases h : entranceCellOfVertex origin step d.tail = entranceCellOfVertex origin step d.head
  · exact Or.inl h
  · refine Or.inr ⟨?_, h⟩
    have ht' : (0 : ℤ) < step := by exact_mod_cast ht
    have hd : -1 ≤ d.head.1 - d.tail.1 ∧ d.head.1 - d.tail.1 ≤ 1 ∧
        -1 ≤ d.head.2 - d.tail.2 ∧ d.head.2 - d.tail.2 ≤ 1 := by
      cases d with
      | mk v dir => cases dir <;> simp [Dart.head, Direction.step]
    have hx := ediv_close (x := d.tail.1 - origin.1 + (step / 2 : ℕ))
      (y := d.head.1 - origin.1 + (step / 2 : ℕ)) ht' (by omega) (by omega)
    have hy := ediv_close (x := d.tail.2 - origin.2 + (step / 2 : ℕ))
      (y := d.head.2 - origin.2 + (step / 2 : ℕ)) ht' (by omega) (by omega)
    simpa only [mem_square, Int.zero_sub, Int.zero_add, Int.natCast_one, entranceCellOfVertex, Prod.fst_sub,
      Prod.snd_sub] using And.intro hx.1 (And.intro hx.2 (And.intro hy.1 hy.2))

private theorem connected_cells_of_chain (l : List Vertex)
    (h : l.IsChain (fun x y ↦ x = y ∨ entranceCellGraph.Adj x y)) :
    EntranceCellsConnected l.toFinset := by
  classical
  induction l with
  | nil => simp [EntranceCellsConnected]
  | cons a l ih =>
    rw [List.isChain_cons] at h
    have hc := ih h.2
    have hwalk (b : Vertex) (hb : b ∈ l.toFinset) :
        ∃ p : entranceCellGraph.Walk a b, p.support.toFinset ⊆ (a :: l).toFinset := by
      cases l with
      | nil => simp at hb
      | cons c l =>
        obtain ⟨p, hp⟩ := hc c (by simp) b hb
        have hp' : p.support.toFinset ⊆ (a :: c :: l).toFinset :=
          hp.trans (fun _ hv ↦ List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp hv)))
        rcases h.1 c (by simp) with he | ha
        · subst c
          exact ⟨p, hp'⟩
        · refine ⟨p.cons ha, ?_⟩
          simpa only [SimpleGraph.Walk.support_cons, List.toFinset_cons, Finset.insert_subset_iff]
            using And.intro (show a ∈ (a :: c :: l).toFinset by simp) hp'
    intro x hx y hy
    rw [List.toFinset_cons, Finset.mem_insert] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact ⟨.nil, by simp⟩
    · exact hwalk y hy
    · obtain ⟨p, hp⟩ := hwalk x hx
      exact ⟨p.reverse, by simpa using hp⟩
    · obtain ⟨p, hp⟩ := hc x hx y hy
      exact ⟨p, hp.trans (by simp)⟩

/-- Cells met by the heads of a contiguous terminal band. Every head
lies in the core of the cell that owns it. -/
noncomputable def entranceBandCells (origin : Vertex) (step : ℕ) (band : List Dart) : Finset Vertex :=
  (band.map (fun d ↦ entranceCellOfVertex origin step d.head)).toFinset

theorem entranceBandCells_connected {origin : Vertex} {step : ℕ} (ht : 0 < step)
    {ω : Config} {band : List Dart} (h : TraceSegment.follows ω band) :
    EntranceCellsConnected (entranceBandCells origin step band) := by
  unfold entranceBandCells
  apply connected_cells_of_chain
  apply (List.isChain_map _).mpr
  apply h.imp
  intro a b hab
  have he : a.head = b.tail := by rw [← hab, successor_tail]
  simpa only [he] using entranceCellOfVertex_dart (origin := origin) ht b

private theorem entranceBand_indices {outer : Finset Vertex} (start : CutStub outer)
    (ω : Config) (depth : Point → ℝ) (low high : ℝ) {band : List Dart}
    (h : entranceBand start ω depth low high = some band) :
    ∃ top, (start.trace ω).findIdx? (fun d ↦ decide
      (∃ t ∈ Set.Icc (0 : ℝ) 1, depth (d.point t) = high)) = some top ∧
      ∃ bottom, band = ((start.trace ω).drop bottom).take (top + 1 - bottom) := by
  classical
  let trace := start.trace ω
  let hit (level : ℝ) (d : Dart) : Bool :=
    decide (∃ t ∈ Set.Icc (0 : ℝ) 1, depth (d.point t) = level)
  change ((trace.findIdx? (hit high)).bind fun top ↦
    ((trace.take top).reverse.findIdx? (hit low)).bind fun fromEnd ↦
      some ((trace.drop (top - (fromEnd + 1))).take (fromEnd + 2))) = some band at h
  simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨top, htop, fromEnd, hfromEnd, rfl⟩ := h
  have hlength := (List.findIdx?_eq_some_iff_findIdx_eq.mp hfromEnd).1
  simp only [List.length_reverse, List.length_take] at hlength
  have hlt := hlength.trans_le (Nat.min_le_left _ _)
  exact ⟨top, htop, top - (fromEnd + 1), by rw [show top + 1 - (top - (fromEnd + 1)) = fromEnd + 2 by omega]⟩

theorem entranceBandCells_connected_of_band {origin : Vertex} {step : ℕ} (ht : 0 < step)
    {outer : Finset Vertex} (start : CutStub outer) (ω : Config) (depth : Point → ℝ)
    (low high : ℝ) {band : List Dart} (h : entranceBand start ω depth low high = some band) :
    EntranceCellsConnected (entranceBandCells origin step band) := by
  obtain ⟨_, _, bottom, rfl⟩ := entranceBand_indices start ω depth low high h
  exact entranceBandCells_connected ht (((start.trace_follows ω).drop bottom).take _)

/-- Every occupied cell supplies an actual fixed visit in the original
boundary trace. The selected dart is computed by the first-visit rule. -/
theorem entranceBandCells_has_fixed_visit {origin : Vertex} {step : ℕ} (ht : 0 < step)
    {outer : Finset Vertex} (start : CutStub outer) (ω : Config) (depth : Point → ℝ)
    (low high : ℝ) {band : List Dart} (h : entranceBand start ω depth low high = some band)
    {cell : Vertex} (hc : cell ∈ entranceBandCells origin step band) :
    ∃ i, firstEntranceVisit start ω depth low high
      (squarePoints (entranceCellCenter origin step cell) (step / 2)) = some i := by
  classical
  let core := squarePoints (entranceCellCenter origin step cell) (step / 2)
  obtain ⟨d, hd, he⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
  have hcore : d.point 1 ∈ core := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := (mem_square _ _ _).mp (mem_entranceCellOfVertex_core
      (origin := origin) (v := d.head) ht)
    rw [he] at h₁ h₂ h₃ h₄
    simp only [core, Dart.point, sub_self, zero_smul, one_smul, zero_add, squarePoints,
      Set.mem_ofPred_eq, Vertex.toPoint]
    exact ⟨by simpa only [Int.cast_sub, Int.cast_natCast] using (Int.cast_le.mpr h₁ : (_ : ℝ) ≤ _),
      by simpa only [Int.cast_add, Int.cast_natCast] using (Int.cast_le.mpr h₂ : (_ : ℝ) ≤ _),
      by simpa only [Int.cast_sub, Int.cast_natCast] using (Int.cast_le.mpr h₃ : (_ : ℝ) ≤ _),
      by simpa only [Int.cast_add, Int.cast_natCast] using (Int.cast_le.mpr h₄ : (_ : ℝ) ≤ _)⟩
  have hfirst : (firstBandVisit band core).isSome := by
    unfold firstBandVisit
    rw [List.findIdx?_isSome, List.any_eq_true]
    exact ⟨d, hd, decide_eq_true ⟨1, ⟨by norm_num, le_rfl⟩, hcore⟩⟩
  obtain ⟨visit, hvisit⟩ := Option.isSome_iff_exists.mp hfirst
  obtain ⟨top, htop, _, _⟩ := entranceBand_indices start ω depth low high h
  refine ⟨top + 1 - band.length + visit, ?_⟩
  change ((entranceBand start ω depth low high).bind fun b ↦
    ((start.trace ω).findIdx? (fun d ↦ decide (∃ t ∈ Set.Icc (0 : ℝ) 1,
      depth (d.point t) = high))).bind fun i ↦
        (firstBandVisit b core).bind fun n ↦ some (i + 1 - b.length + n)) = _
  simp only [h, htop, hvisit, Option.bind_some]

theorem dist_toPoint_le_of_mem_square {center v : Vertex} {r : ℕ}
    (h : v ∈ square center r) : dist center.toPoint v.toPoint ≤ r := by
  rw [mem_square] at h
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff, abs_le, abs_le]
  simp only [Vertex.toPoint]
  have cast_le {a b : ℤ} (hab : a ≤ b) : (a : ℝ) ≤ b := Int.cast_le.mpr hab
  have h₁ := cast_le h.1
  have h₂ := cast_le h.2.1
  have h₃ := cast_le h.2.2.1
  have h₄ := cast_le h.2.2.2
  push_cast at h₁ h₂ h₃ h₄
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private theorem entranceCellCenter_dist_le_of_adj (origin : Vertex) (step : ℕ)
    {x y : Vertex} (h : entranceCellGraph.Adj x y) :
    dist (entranceCellCenter origin step x).toPoint (entranceCellCenter origin step y).toPoint ≤ step := by
  apply dist_toPoint_le_of_mem_square
  have hs := h.1
  rw [mem_square] at hs ⊢
  change -1 ≤ y.1 - x.1 ∧ y.1 - x.1 ≤ 1 ∧ -1 ≤ y.2 - x.2 ∧ y.2 - x.2 ≤ 1 at hs
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hs
  have hnn : (0 : ℤ) ≤ step := Int.natCast_nonneg _
  simp only [entranceCellCenter]
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left h₁ hnn]
  · nlinarith [mul_le_mul_of_nonneg_left h₂ hnn]
  · nlinarith [mul_le_mul_of_nonneg_left h₃ hnn]
  · nlinarith [mul_le_mul_of_nonneg_left h₄ hnn]

private theorem entranceCellCenter_dist_le_walk (origin : Vertex) (step : ℕ)
    {x y : Vertex} (p : entranceCellGraph.Walk x y) :
    dist (entranceCellCenter origin step x).toPoint (entranceCellCenter origin step y).toPoint ≤
      (step : ℝ) * p.length := by
  induction p with
  | nil => simp
  | @cons x z y hz p ih =>
    refine (dist_triangle _ (entranceCellCenter origin step z).toPoint _).trans ?_
    have hp := entranceCellCenter_dist_le_of_adj origin step hz
    simpa only [Walk.length_cons, Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_comm] using
      add_le_add hp ih

/-- The actual cells occupied by the depth band are numerous enough to
cover any displacement between heads in the band. Cycle erasure limits
the number of intervening neighboring centers by the number of cells. -/
theorem entranceBandCells_card_mul_ge_dist {origin : Vertex} {step : ℕ} (ht : 0 < step)
    {outer : Finset Vertex} (start : CutStub outer) (ω : Config) (depth : Point → ℝ)
    (low high : ℝ) {band : List Dart} (h : entranceBand start ω depth low high = some band)
    {a b : Dart} (ha : a ∈ band) (hb : b ∈ band) :
    dist a.head.toPoint b.head.toPoint ≤ (step : ℝ) * (entranceBandCells origin step band).card := by
  let cells := entranceBandCells origin step band
  let x := entranceCellOfVertex origin step a.head
  let y := entranceCellOfVertex origin step b.head
  have hx : x ∈ cells := List.mem_toFinset.mpr (List.mem_map.mpr ⟨a, ha, rfl⟩)
  have hy : y ∈ cells := List.mem_toFinset.mpr (List.mem_map.mpr ⟨b, hb, rfl⟩)
  obtain ⟨p, hp⟩ := entranceBandCells_connected_of_band ht start ω depth low high h x hx y hy
  have hsub : p.bypass.support.toFinset ⊆ cells := fun v hv ↦ hp
    (List.mem_toFinset.mpr (p.support_bypass_subset_support (List.mem_toFinset.mp hv)))
  have hlength := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup p.bypass_isPath.support_nodup, Walk.length_support] at hlength
  have hmul := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hlength : (_ : ℝ) ≤ _) (Nat.cast_nonneg step)
  have hdx := dist_toPoint_le_of_mem_square (mem_entranceCellOfVertex_core (origin := origin) (v := a.head) ht)
  have hdy := dist_toPoint_le_of_mem_square (mem_entranceCellOfVertex_core (origin := origin) (v := b.head) ht)
  change dist (entranceCellCenter origin step x).toPoint a.head.toPoint ≤
    ((step / 2 : ℕ) : ℝ) at hdx
  change dist (entranceCellCenter origin step y).toPoint b.head.toPoint ≤
    ((step / 2 : ℕ) : ℝ) at hdy
  have hcent := entranceCellCenter_dist_le_walk origin step p.bypass
  have hhalf : (2 : ℝ) * ((step / 2 : ℕ) : ℝ) ≤ step := by exact_mod_cast (show 2 * (step / 2) ≤ step by omega)
  have htriangle := dist_triangle a.head.toPoint (entranceCellCenter origin step x).toPoint b.head.toPoint
  have htriangle' := dist_triangle (entranceCellCenter origin step x).toPoint
    (entranceCellCenter origin step y).toPoint b.head.toPoint
  rw [dist_comm a.head.toPoint (entranceCellCenter origin step x).toPoint] at htriangle
  change dist a.head.toPoint b.head.toPoint ≤ (step : ℝ) * cells.card
  push_cast at hmul
  linarith only [htriangle, htriangle', hdx, hdy, hcent, hhalf, hmul]

/-- Outside the occupancy exception, at least half the actual visited
cells are good. The chosen cells all admit the fixed-visit rule. -/
theorem entranceBandCells_good_half {Ω : Type*} (bad : Vertex → Set Ω) (domain : Finset Vertex)
    (m : ℕ) {z : Ω} (hz : z ∉ ⋃ n : ℕ, badConnectedCellEvent bad domain (882 + m + n))
    {origin : Vertex} {step : ℕ} (ht : 0 < step)
    {outer : Finset Vertex} (start : CutStub outer) (ω : Config) (depth : Point → ℝ)
    (low high : ℝ) {band : List Dart} (h : entranceBand start ω depth low high = some band)
    (hsub : entranceBandCells origin step band ⊆ domain)
    (hcount : 882 + m ≤ (entranceBandCells origin step band).card) :
    ∃ cells : Finset Vertex, cells ⊆ entranceBandCells origin step band ∧
      (entranceBandCells origin step band).card ≤ 2 * cells.card ∧
      ∀ cell ∈ cells, z ∉ bad cell ∧ ∃ i, firstEntranceVisit start ω depth low high
        (squarePoints (entranceCellCenter origin step cell) (step / 2)) = some i := by
  classical
  let visited := entranceBandCells origin step band
  let failed := visited.filter (fun cell ↦ z ∈ bad cell)
  let good := visited.filter (fun cell ↦ z ∉ bad cell)
  have hconnected := entranceBandCells_connected_of_band (origin := origin) ht start ω depth low high h
  change 882 + m ≤ visited.card at hcount
  have hless : 2 * failed.card < visited.card := by
    by_contra! hhalf
    apply hz
    let n := visited.card - (882 + m)
    have hn : 882 + m + n = visited.card := by dsimp [n]; omega
    refine Set.mem_iUnion.mpr ⟨n, ?_⟩
    rw [hn]
    have hvis : visited ∈ connectedEntranceCells domain visited.card :=
      mem_connectedEntranceCells.mpr ⟨hsub, rfl, hconnected⟩
    have hf : failed ∈ visited.powerset.filter (fun b ↦ visited.card ≤ 2 * b.card) :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), hhalf⟩
    exact Set.mem_iUnion.mpr ⟨visited, Set.mem_iUnion.mpr ⟨hvis, Set.mem_iUnion.mpr
      ⟨failed, Set.mem_iUnion.mpr ⟨hf, Set.mem_iInter.mpr fun cell ↦
      Set.mem_iInter.mpr fun hc ↦ (Finset.mem_filter.mp hc).2⟩⟩⟩⟩
  have hpartition : failed.card + good.card = visited.card := Finset.card_filter_add_card_filter_not (s := visited) _
  change ∃ cells : Finset Vertex, cells ⊆ visited ∧ visited.card ≤ 2 * cells.card ∧ _
  refine ⟨good, Finset.filter_subset _ _, by omega, ?_⟩
  intro cell hc
  exact ⟨(Finset.mem_filter.mp hc).2, entranceBandCells_has_fixed_visit ht start ω depth low high h
    (Finset.mem_filter.mp hc).1⟩

/-- The selected depth band contains bonds hitting both of its levels. -/
theorem entranceBand_hits_levels {outer : Finset Vertex} (start : CutStub outer)
    (ω : Config) (depth : Point → ℝ) (low high : ℝ) {band : List Dart}
    (h : entranceBand start ω depth low high = some band) :
    (∃ a ∈ band, ∃ t ∈ Set.Icc (0 : ℝ) 1, depth (a.point t) = low) ∧
      ∃ b ∈ band, ∃ t ∈ Set.Icc (0 : ℝ) 1, depth (b.point t) = high := by
  classical
  let path := start.trace ω
  let hit (level : ℝ) (e : Dart) : Bool :=
    decide (∃ t ∈ Set.Icc (0 : ℝ) 1, depth (e.point t) = level)
  change ((path.findIdx? (hit high)).bind fun top ↦
    ((path.take top).reverse.findIdx? (hit low)).bind fun fromEnd ↦
      some ((path.drop (top - (fromEnd + 1))).take (fromEnd + 2))) = some band at h
  simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨top, htop, fromEnd, hend, rfl⟩ := h
  obtain ⟨htopLen, htopEq⟩ := List.findIdx?_eq_some_iff_findIdx_eq.mp htop
  obtain ⟨hendLen, hendEq⟩ := List.findIdx?_eq_some_iff_findIdx_eq.mp hend
  have hendLt : fromEnd < top := by
    simpa only [List.length_reverse, List.length_take, min_eq_left htopLen.le] using hendLen
  let bottom := top - (fromEnd + 1)
  let segment := (path.drop bottom).take (fromEnd + 2)
  have hblen : segment.length = fromEnd + 2 := by
    simp only [segment, List.length_take, List.length_drop]
    exact min_eq_left (by dsimp [bottom]; omega)
  have hbLen : bottom < path.length := by dsimp [bottom]; omega
  have hbotMem : path[bottom] ∈ segment := by
    have hb := List.getElem_mem (l := segment) (n := 0) (by omega)
    simpa only [segment, List.getElem_take, List.getElem_drop, Nat.add_zero] using hb
  have htopMem : path[top] ∈ segment := by
    have ht := List.getElem_mem (l := segment) (n := fromEnd + 1) (by omega)
    have he : bottom + (fromEnd + 1) = top := by dsimp [bottom]; omega
    simpa only [segment, List.getElem_take, List.getElem_drop, he] using ht
  have hlowHit := (List.findIdx_eq hendLen).mp hendEq |>.1
  have he : (path.take top).length - 1 - fromEnd = bottom := by
    simp only [List.length_take, min_eq_left htopLen.le, bottom]
    omega
  have hlowHit' : hit low path[bottom] = true := by
    simpa only [List.getElem_reverse, List.getElem_take, he] using hlowHit
  exact ⟨⟨path[bottom], hbotMem, of_decide_eq_true hlowHit'⟩,
    ⟨path[top], htopMem, of_decide_eq_true ((List.findIdx_eq htopLen).mp htopEq).1⟩⟩

private theorem dist_dart_point_head_le_one (d : Dart) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist (d.point t) d.head.toPoint ≤ 1 := by
  rcases d with ⟨⟨x, y⟩, dir⟩
  cases dir <;>
    simp only [Dart.point, Dart.head, Direction.step, Vertex.toPoint, Prod.dist_eq,
      Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Int.cast_add, Int.cast_zero, Int.cast_one, Int.cast_neg, Real.dist_eq, max_le_iff, abs_le] <;>
    exact ⟨⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩,
      ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩⟩

/-- A unit-Lipschitz depth range in the actual band costs at least one
cell per cell width, with two lattice units for the endpoint bonds. -/
theorem entranceBandCells_card_mul_ge_depth_range {origin : Vertex} {step : ℕ} (ht : 0 < step)
    {outer : Finset Vertex} (start : CutStub outer) (ω : Config) (depth : Point → ℝ)
    (hdepth : ∀ p q, depth q - depth p ≤ dist p q) (low high : ℝ) {band : List Dart}
    (h : entranceBand start ω depth low high = some band) :
    high - low ≤ (step : ℝ) * (entranceBandCells origin step band).card + 2 := by
  obtain ⟨⟨a, ha, s, hs, hlow⟩, b, hb, t, ht', hhigh⟩ := entranceBand_hits_levels start ω depth low high h
  have hspan := hdepth (a.point s) (b.point t)
  rw [hlow, hhigh] at hspan
  have h₁ := dist_dart_point_head_le_one a hs
  have h₂ := dist_dart_point_head_le_one b ht'
  have h₃ := entranceBandCells_card_mul_ge_dist (origin := origin) ht start ω depth low high h ha hb
  have h₄ := dist_triangle (a.point s) a.head.toPoint (b.point t)
  have h₅ := dist_triangle a.head.toPoint b.head.toPoint (b.point t)
  rw [dist_comm b.head.toPoint (b.point t)] at h₅
  linarith only [hspan, h₁, h₂, h₃, h₄, h₅]

/-- The depth used for concentric square entrances in the physical
embedding is the radius minus the distance in the sup metric. -/
noncomputable def entranceSquareDepth (origin : Vertex) (R : ℕ) (p : Point) : ℝ :=
  (R : ℝ) - dist origin.toPoint p

theorem entranceSquareDepth_sub_le_dist (origin : Vertex) (R : ℕ) (p q : Point) :
    entranceSquareDepth origin R q - entranceSquareDepth origin R p ≤ dist p q := by
  have h := dist_triangle origin.toPoint q p
  rw [dist_comm q p] at h
  unfold entranceSquareDepth
  linarith only [h]

/-- The manuscript's middle band occupies at least a third as many cells
as its width parameter, whenever that parameter is at least twelve. -/
theorem entranceBandCells_card_ge_middle_band (origin : Vertex) (R step l w : ℕ)
    (ht : 0 < step) (hw : 12 ≤ w) (start : CutStub (square origin R)) (ω : Config)
    {band : List Dart} (h : entranceBand start ω (entranceSquareDepth origin R)
      (((l : ℝ) + (w : ℝ) / 4) * step) (((l : ℝ) + 3 * (w : ℝ) / 4) * step) = some band) :
    (w : ℝ) / 3 ≤ (entranceBandCells origin step band).card := by
  have hcount := entranceBandCells_card_mul_ge_depth_range (origin := origin) ht start ω
    (entranceSquareDepth origin R) (entranceSquareDepth_sub_le_dist origin R) _ _ h
  have ht₁ : (1 : ℝ) ≤ step := by exact_mod_cast ht
  have hw' : (12 : ℝ) ≤ w := by exact_mod_cast hw
  have hprod := mul_nonneg (sub_nonneg.mpr ht₁) (sub_nonneg.mpr hw')
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < step by exact_mod_cast ht)
  nlinarith only [hcount, hprod, ht₁, hw']

private theorem entranceSquareDepth_mem_square_iff {origin v : Vertex} {R d : ℕ}
    (hd : d ≤ R) :
    (d : ℝ) ≤ entranceSquareDepth origin R v.toPoint ↔ v ∈ square origin (R - d) := by
  unfold entranceSquareDepth
  rw [le_sub_comm, ← Nat.cast_sub hd]
  constructor
  · intro h
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff, abs_le, abs_le] at h
    simp only [Vertex.toPoint] at h
    rw [mem_square]
    have h₁ : (origin.1 : ℝ) - ((R - d : ℕ) : ℝ) ≤ v.1 := by linarith [h.1.2]
    have h₂ : (v.1 : ℝ) ≤ origin.1 + ((R - d : ℕ) : ℝ) := by linarith [h.1.1]
    have h₃ : (origin.2 : ℝ) - ((R - d : ℕ) : ℝ) ≤ v.2 := by linarith [h.2.2]
    have h₄ : (v.2 : ℝ) ≤ origin.2 + ((R - d : ℕ) : ℝ) := by linarith [h.2.1]
    exact ⟨Int.cast_le.mp (by simpa only [Int.cast_sub, Int.cast_natCast] using h₁),
      Int.cast_le.mp (by simpa only [Int.cast_add, Int.cast_natCast] using h₂),
      Int.cast_le.mp (by simpa only [Int.cast_sub, Int.cast_natCast] using h₃),
      Int.cast_le.mp (by simpa only [Int.cast_add, Int.cast_natCast] using h₄)⟩
  · exact dist_toPoint_le_of_mem_square

private theorem entranceSquareDepth_crossing_between (origin : Vertex) (R : ℕ)
    (ω : Config) (start : Dart) (level : ℝ) {m n : ℕ} (hmn : m ≤ n)
    (hbefore : entranceSquareDepth origin R ((successor ω)^[m] start).tail.toPoint ≤ level)
    (hafter : level ≤ entranceSquareDepth origin R ((successor ω)^[n] start).head.toPoint) :
    ∃ i, m ≤ i ∧ i ≤ n ∧ ∃ t ∈ Set.Icc (0 : ℝ) 1,
      entranceSquareDepth origin R (((successor ω)^[i] start).point t) = level := by
  classical
  let F (i : ℕ) := m ≤ i ∧ level ≤ entranceSquareDepth origin R ((successor ω)^[i] start).head.toPoint
  have hex : ∃ i, F i := ⟨n, hmn, hafter⟩
  let i := Nat.find hex
  let e := (successor ω)^[i] start
  have hi := Nat.find_spec hex
  have hin := Nat.find_min' hex (show F n from ⟨hmn, hafter⟩)
  have htail : entranceSquareDepth origin R e.tail.toPoint ≤ level := by
    by_cases h : i = m
    · simpa only [e, h] using hbefore
    · have hp : m ≤ i - 1 := by have := hi.1; omega
      have hlt : i - 1 < i := by omega
      have hprev : entranceSquareDepth origin R ((successor ω)^[i-1] start).head.toPoint < level :=
        lt_of_not_ge fun hd ↦ Nat.find_min hex hlt ⟨hp, hd⟩
      have he : e.tail = ((successor ω)^[i-1] start).head := by
        dsimp only [e]
        conv_lhs => rw [show i = (i - 1) + 1 by omega, iterate_succ_apply', successor_tail]
      exact he ▸ hprev.le
  let f (t : ℝ) := entranceSquareDepth origin R (e.point t)
  have hcf : Continuous f := by
    unfold f entranceSquareDepth Dart.point
    fun_prop
  have h₀ : f 0 ≤ level := by simpa [f, Dart.point] using htail
  have h₁ : level ≤ f 1 := by simpa [f, Dart.point] using hi.2
  obtain ⟨t, ht, heq⟩ := intermediate_value_Icc zero_le_one hcf.continuousOn
    (show level ∈ Set.Icc (f 0) (f 1) from ⟨h₀, h₁⟩)
  exact ⟨i, hi.1, hin, t, ht, heq⟩

/-- Any deep inactive entrance supplies the actual fixed middle band.
Its first high bond occurs no later than the original inactive witness. -/
theorem entranceBand_exists_of_reachesCore {origin : Vertex} {R d : ℕ}
    (hd : d ≤ R) (start : CutStub (square origin R)) (ω : Config) (active : Set Vertex)
    (hreach : reachesCore start ω (square origin (R - d)) active) {low high : ℝ}
    (hlow : 0 ≤ low) (hsteps : low + 1 < high) (hhigh : high ≤ d) :
    ∃ (band : List Dart) (n : ℕ),
      entranceBand start ω (entranceSquareDepth origin R) low high = some band ∧
      n < start.exitIndex ω ∧ (d : ℝ) ≤ entranceSquareDepth origin R
        ((successor ω)^[n] start.dart).head.toPoint ∧
      (∀ i ≤ n, ((successor ω)^[i] start.dart).head ∉ active) ∧
      ∃ j ≤ n, (start.trace ω).findIdx? (fun e ↦ decide (∃ t ∈ Set.Icc (0 : ℝ) 1,
        entranceSquareDepth origin R (e.point t) = high)) = some j := by
  classical
  obtain ⟨n, hdeep, hinactive⟩ := hreach
  have hn : n < start.exitIndex ω := by
    by_contra! h
    exact start.head_exitIndex ω (hinactive _ h).1
  have hstart : entranceSquareDepth origin R start.dart.tail.toPoint ≤ 0 := by
    by_contra! h
    have hs := (entranceSquareDepth_mem_square_iff (d := 0) (Nat.zero_le R)).mp (by exact_mod_cast h.le)
    exact start.tail_outside (by simpa using hs)
  let depth := entranceSquareDepth origin R
  let path := start.trace ω
  let hit (level : ℝ) (a : Dart) : Bool := decide (∃ t ∈ Set.Icc (0 : ℝ) 1, depth (a.point t) = level)
  obtain ⟨j, _, hjn, t, ht, ht'⟩ := entranceSquareDepth_crossing_between origin R ω start.dart high
    (m := 0) (Nat.zero_le n) (by simpa using hstart.trans (by linarith : (0 : ℝ) ≤ high))
    (hhigh.trans ((entranceSquareDepth_mem_square_iff hd).mpr hdeep))
  have hjLen : j < path.length := by simp only [path, CutStub.trace_length]; omega
  have hj : hit high path[j] = true := by
    rw [CutStub.trace_getElem]
    exact decide_eq_true ⟨t, ht, ht'⟩
  let top := path.findIdx (hit high)
  have htopLe : top ≤ j := by
    by_contra! hjtop
    have hn := List.not_of_lt_findIdx (p := hit high) hjtop
    rw [hj] at hn
    contradiction
  have htopLen : top < path.length := htopLe.trans_lt hjLen
  have htop : path.findIdx? (hit high) = some top := List.findIdx?_eq_some_iff_findIdx_eq.mpr ⟨htopLen, rfl⟩
  obtain ⟨s, hs, hlevel⟩ := of_decide_eq_true ((List.findIdx_eq htopLen).mp rfl).1
  let b := path[top]
  have hnear : dist b.tail.toPoint (b.point s) ≤ 1 := by
    have hrev := dist_dart_point_head_le_one b.reverse
      (t := 1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    rw [Dart.point_reverse, Dart.head_reverse, dist_comm] at hrev
    exact hrev
  have htail := entranceSquareDepth_sub_le_dist origin R b.tail.toPoint (b.point s)
  change depth (b.point s) = high at hlevel
  change depth (b.point s) - depth b.tail.toPoint ≤ _ at htail
  have hlowTail : low < depth b.tail.toPoint := by linarith only [hsteps, hlevel, htail, hnear]
  have htopPos : 0 < top := by
    by_contra! hz
    have he : b = start.dart := by
      dsimp only [b]
      rw [CutStub.trace_getElem, Nat.eq_zero_of_le_zero hz, iterate_zero_apply]
    rw [he] at hlowTail
    exact (not_lt_of_ge (hstart.trans hlow)) hlowTail
  have hbtail : b.tail = ((successor ω)^[top - 1] start.dart).head := by
    dsimp only [b]
    rw [CutStub.trace_getElem]
    conv_lhs => rw [show top = (top - 1) + 1 by omega, iterate_succ_apply', successor_tail]
  obtain ⟨i, _, hi, r, hr, hr'⟩ := entranceSquareDepth_crossing_between origin R ω start.dart low
    (m := 0) (Nat.zero_le (top - 1)) (by simpa using hstart.trans hlow)
    (by rw [← hbtail]; exact hlowTail.le)
  have hiTake : i < (path.take top).length := by rw [List.length_take, min_eq_left htopLen.le]; omega
  have hbottomSome : ((path.take top).reverse.findIdx? (hit low)).isSome := by
    rw [List.findIdx?_isSome, List.any_eq_true]
    refine ⟨(path.take top)[i], List.mem_reverse.mpr (List.getElem_mem hiTake), ?_⟩
    rw [List.getElem_take, CutStub.trace_getElem]
    exact decide_eq_true ⟨r, hr, hr'⟩
  obtain ⟨bottom, hbottom⟩ := Option.isSome_iff_exists.mp hbottomSome
  refine ⟨(path.drop (top - (bottom + 1))).take (bottom + 2), n, ?_, hn,
    (entranceSquareDepth_mem_square_iff hd).mpr hdeep, fun i hi ↦ (hinactive i hi).2,
    top, htopLe.trans hjn, htop⟩
  change ((path.findIdx? (hit high)).bind fun j ↦
    ((path.take j).reverse.findIdx? (hit low)).bind fun i ↦
      some ((path.drop (j - (i + 1))).take (i + 2))) = _
  simp only [htop, hbottom, Option.bind_some]

/-- Heads assigned to the actual middle band lie between its depth
levels up to the one-bond endpoint margins. -/
theorem entranceBand_head_depth_bounds {origin : Vertex} {R : ℕ}
    (start : CutStub (square origin R)) (ω : Config) {low high : ℝ}
    (hlow : 0 ≤ low) (hsep : low + 1 < high) {band : List Dart}
    (hband : entranceBand start ω (entranceSquareDepth origin R) low high = some band)
    {a : Dart} (ha : a ∈ band) :
    low - 1 ≤ entranceSquareDepth origin R a.head.toPoint ∧
      entranceSquareDepth origin R a.head.toPoint ≤ high + 1 := by
  classical
  let path := start.trace ω
  let depth := entranceSquareDepth origin R
  let hit (level : ℝ) (e : Dart) : Bool := decide (∃ t ∈ Set.Icc (0 : ℝ) 1, depth (e.point t) = level)
  have h := hband
  change ((path.findIdx? (hit high)).bind fun top ↦
    ((path.take top).reverse.findIdx? (hit low)).bind fun fromEnd ↦
      some ((path.drop (top - (fromEnd + 1))).take (fromEnd + 2))) = some band at h
  simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨top, htop, fromEnd, hend, rfl⟩ := h
  obtain ⟨htopLen, htopEq⟩ := List.findIdx?_eq_some_iff_findIdx_eq.mp htop
  obtain ⟨hendLen, hendEq⟩ := List.findIdx?_eq_some_iff_findIdx_eq.mp hend
  let bottom := top - (fromEnd + 1)
  have hendLt : fromEnd < top := by
    simpa only [List.length_reverse, List.length_take, min_eq_left htopLen.le] using hendLen
  have hbLen : bottom < path.length := by dsimp [bottom]; omega
  have hbtop : bottom < top := by dsimp [bottom]; omega
  change a ∈ ((path.drop bottom).take (fromEnd + 2)) at ha
  obtain ⟨k, hk, ha'⟩ := List.getElem_of_mem ha
  let i := bottom + k
  have hitop : i ≤ top := by
    have hk' : k < fromEnd + 2 :=
      hk.trans_le (by simpa only [List.length_take] using
        (Nat.min_le_left (fromEnd + 2) (path.drop bottom).length))
    dsimp [i, bottom]
    omega
  have hiLen := hitop.trans_lt htopLen
  have haEq : a = path[i] := by
    simpa only [List.getElem_take, List.getElem_drop, i] using ha'.symm
  have hlowHit := (List.findIdx_eq hendLen).mp hendEq |>.1
  have he : (path.take top).length - 1 - fromEnd = bottom := by
    simp only [List.length_take, min_eq_left htopLen.le, bottom]
    omega
  have hbottomHit : hit low path[bottom] = true := by
    simpa only [List.getElem_reverse, List.getElem_take, he] using hlowHit
  obtain ⟨s, hs, hslev⟩ := of_decide_eq_true ((List.findIdx_eq htopLen).mp htopEq).1
  obtain ⟨t, ht, htlev⟩ := of_decide_eq_true hbottomHit
  let b := path[top]
  change depth (b.point s) = high at hslev
  have htailTop : low < depth b.tail.toPoint := by
    have hrev := dist_dart_point_head_le_one b.reverse
      (t := 1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    rw [Dart.point_reverse, Dart.head_reverse, dist_comm] at hrev
    have hd := entranceSquareDepth_sub_le_dist origin R b.tail.toPoint (b.point s)
    change depth (b.point s) - depth b.tail.toPoint ≤ _ at hd
    linarith only [hsep, hslev, hd, hrev]
  have hstart : depth start.dart.tail.toPoint ≤ 0 := by
    by_contra! hneg
    have hz : (0 : ℝ) ≤ entranceSquareDepth origin R start.dart.tail.toPoint := hneg.le
    have hsquare := (entranceSquareDepth_mem_square_iff (d := 0) (Nat.zero_le R)).mp (by simpa using hz)
    exact start.tail_outside (by simpa using hsquare)
  have htopHead : high - 1 ≤ depth b.head.toPoint ∧ depth b.head.toPoint ≤ high + 1 := by
    have hnear := dist_dart_point_head_le_one b hs
    have h₁ := entranceSquareDepth_sub_le_dist origin R b.head.toPoint (b.point s)
    have h₂ := entranceSquareDepth_sub_le_dist origin R (b.point s) b.head.toPoint
    change depth (b.point s) - depth b.head.toPoint ≤ _ at h₁
    change depth b.head.toPoint - depth (b.point s) ≤ _ at h₂
    rw [dist_comm b.head.toPoint (b.point s)] at h₁
    exact ⟨by linarith only [hnear, h₁, hslev], by linarith only [hnear, h₂, hslev]⟩
  constructor
  · by_cases hb : i = bottom
    · have haBot : a = path[bottom] := by simpa only [hb] using haEq
      have hnear := dist_dart_point_head_le_one path[bottom] ht
      have hd := entranceSquareDepth_sub_le_dist origin R (path[bottom]).head.toPoint
        (path[bottom].point t)
      rw [dist_comm (path[bottom]).head.toPoint] at hd
      rw [haBot]
      change depth (path[bottom].point t) - depth (path[bottom]).head.toPoint ≤ _ at hd
      change low - 1 ≤ depth (path[bottom]).head.toPoint
      linarith only [hnear, hd, htlev]
    by_cases hi : i = top
    · have haTop : a = b := by simpa only [hi, b] using haEq
      rw [haTop]
      linarith only [hsep, htopHead.1]
    have hitop' : i < top := lt_of_le_of_ne hitop hi
    by_contra! hbad
    have hbad' : depth ((successor ω)^[i] start.dart).head.toPoint < low := by
      rw [haEq, CutStub.trace_getElem] at hbad
      linarith only [hbad]
    have heTail : b.tail = ((successor ω)^[top - 1] start.dart).head := by
      dsimp only [b]
      rw [CutStub.trace_getElem]
      conv_lhs => rw [show top = (top - 1) + 1 by omega, iterate_succ_apply', successor_tail]
    have hgap : i + 1 ≤ top - 1 := by
      by_contra! hn
      have heq : i = top - 1 := by omega
      rw [heq, ← heTail] at hbad'
      exact (not_lt_of_ge htailTop.le) hbad'
    obtain ⟨j, hij, hj, r, hr, hlevel⟩ := entranceSquareDepth_crossing_between origin R ω start.dart low
      hgap (by rw [iterate_succ_apply', successor_tail]; exact hbad'.le)
      (by rw [← heTail]; exact htailTop.le)
    have hjtop : j < top := by omega
    have hjLen := hjtop.trans htopLen
    have hjHit : hit low path[j] = true := by
      rw [CutStub.trace_getElem]
      exact decide_eq_true ⟨r, hr, hlevel⟩
    let k' := top - 1 - j
    have hk' : k' < fromEnd := by dsimp [i, k', bottom] at *; omega
    have hn := List.not_of_lt_findIdx (p := hit low) (xs := (path.take top).reverse)
      (show k' < (path.take top).reverse.findIdx (hit low) by rw [hendEq]; exact hk')
    have he' : (path.take top).length - 1 - k' = j := by
      simp only [List.length_take, min_eq_left htopLen.le, k']
      omega
    have hfalse : hit low path[j] = false := by
      simpa only [List.getElem_reverse, List.getElem_take, he'] using hn
    rw [hjHit] at hfalse
    contradiction
  · by_cases hi : i = top
    · have haTop : a = b := by simpa only [hi, b] using haEq
      exact haTop ▸ htopHead.2
    by_contra! hbad
    have hbad' : high ≤ depth ((successor ω)^[i] start.dart).head.toPoint := by
      rw [haEq, CutStub.trace_getElem] at hbad
      linarith only [hbad]
    obtain ⟨j, _, hj, r, hr, hlevel⟩ := entranceSquareDepth_crossing_between origin R ω start.dart high
      (Nat.zero_le i) (by simpa using hstart.trans (by linarith : (0 : ℝ) ≤ high)) hbad'
    have hjtop : j < top := hj.trans_lt (lt_of_le_of_ne hitop hi)
    have hjLen := hjtop.trans htopLen
    have hjHit : hit high path[j] = true := by
      rw [CutStub.trace_getElem]
      exact decide_eq_true ⟨r, hr, hlevel⟩
    have hn := List.not_of_lt_findIdx (p := hit high) (xs := path)
      (show j < path.findIdx (hit high) by rw [htopEq]; exact hjtop)
    rw [hjHit] at hn
    contradiction

/-- The enlarged test square of an occupied cell stays between the
shallow and deep entrance boundaries. -/
theorem entranceBandCell_neighborhood {origin : Vertex} {R step l w : ℕ}
    (hstep : 0 < step) (hw : 44 ≤ w) (hd : (l + w) * step ≤ R)
    (start : CutStub (square origin R)) (ω : Config) {band : List Dart}
    (hband : entranceBand start ω (entranceSquareDepth origin R)
      (((l : ℝ) + (w : ℝ) / 4) * step) (((l : ℝ) + 3 * (w : ℝ) / 4) * step) = some band)
    {cell : Vertex} (hc : cell ∈ entranceBandCells origin step band) :
    square (entranceCellCenter origin step cell) (8 * step + 1) ⊆
      square origin (R - l * step) \ square origin (R - (l + w) * step) := by
  obtain ⟨a, ha, he⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
  have ht₁ : (1 : ℝ) ≤ step := by exact_mod_cast hstep
  have hw' : (44 : ℝ) ≤ w := by exact_mod_cast hw
  have hl : (0 : ℝ) ≤ ((l : ℝ) + (w : ℝ) / 4) * step := by positivity
  have hsep : ((l : ℝ) + (w : ℝ) / 4) * step + 1 <
      ((l : ℝ) + 3 * (w : ℝ) / 4) * step := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ht₁) (sub_nonneg.mpr hw')]
  obtain ⟨ha₁, ha₂⟩ := entranceBand_head_depth_bounds start ω hl hsep hband ha
  have hcenter := dist_toPoint_le_of_mem_square
    (mem_entranceCellOfVertex_core (origin := origin) (v := a.head) hstep)
  rw [he] at hcenter
  intro v hv
  have hnear := dist_toPoint_le_of_mem_square hv
  have hdist := dist_triangle a.head.toPoint (entranceCellCenter origin step cell).toPoint v.toPoint
  rw [dist_comm a.head.toPoint (entranceCellCenter origin step cell).toPoint] at hdist
  have hdepth₁ := entranceSquareDepth_sub_le_dist origin R a.head.toPoint v.toPoint
  have hdepth₂ := entranceSquareDepth_sub_le_dist origin R v.toPoint a.head.toPoint
  rw [dist_comm v.toPoint a.head.toPoint] at hdepth₂
  have hhalf : (2 : ℝ) * ((step / 2 : ℕ) : ℝ) ≤ step := by
    exact_mod_cast (show 2 * (step / 2) ≤ step by omega)
  have hshallow : l * step ≤ R :=
    (Nat.mul_le_mul_right step (Nat.le_add_right l w)).trans hd
  have hprod := mul_nonneg (sub_nonneg.mpr ht₁) (sub_nonneg.mpr hw')
  push_cast at hnear
  rw [Finset.mem_sdiff, ← entranceSquareDepth_mem_square_iff hshallow,
    ← entranceSquareDepth_mem_square_iff hd]
  push_cast
  constructor
  · nlinarith only [ha₁, hcenter, hnear, hdist, hdepth₂, hhalf, ht₁, hw', hprod]
  · intro he
    nlinarith only [ha₂, hcenter, hnear, hdist, hdepth₁, hhalf, ht₁, hw', hprod, he]

private theorem firstEntranceVisit_le_high_hit {outer : Finset Vertex} (start : CutStub outer)
    (ω : Config) (depth : Point → ℝ) (low high : ℝ) (belongs : Point → Prop) {n j : ℕ}
    (hvisit : firstEntranceVisit start ω depth low high belongs = some n)
    (hhigh : (start.trace ω).findIdx? (fun e ↦ decide
      (∃ t ∈ Set.Icc (0 : ℝ) 1, depth (e.point t) = high)) = some j) :
    n ≤ j := by
  obtain ⟨_, top, _, _, _, hle, _, hprior, _⟩ :=
    firstEntranceVisit_spec start ω depth low high belongs hvisit
  obtain ⟨hj, hjFind⟩ := List.findIdx?_eq_some_iff_findIdx_eq.mp hhigh
  have hhit := of_decide_eq_true (((List.findIdx_eq hj).mp hjFind).1)
  exact hle.trans (not_lt.mp fun h ↦ hprior j h hhit)

/-- A deep entrance outside the bad connected-cell event has at least
a sixth of the width parameter in good cells. Its fixed visits finish
their local passages by a common inactive index outside every test
square. The enlarged test squares lie within the shallow core. -/
theorem reachesCore_has_good_fixed_visits {Ω : Type*} (bad : Vertex → Set Ω)
    (domain : Finset Vertex) (m : ℕ) {z : Ω}
    (hz : z ∉ ⋃ n : ℕ, badConnectedCellEvent bad domain (882 + m + n))
    (origin : Vertex) (R step l w : ℕ) (hstep : 0 < step) (hw : 3 * (882 + m) ≤ w)
    (hd : (l + w) * step ≤ R) (start : CutStub (square origin R))
    (ω : Config) (active : Set Vertex)
    (hreach : reachesCore start ω (square origin (R - (l + w) * step)) active)
    (hdomain : ∀ band, entranceBand start ω (entranceSquareDepth origin R)
      (((l : ℝ) + (w : ℝ) / 4) * step) (((l : ℝ) + 3 * (w : ℝ) / 4) * step) = some band →
      entranceBandCells origin step band ⊆ domain) :
    ∃ (cells : Finset Vertex) (J : ℕ),
      (w : ℝ) / 6 ≤ cells.card ∧ J < start.exitIndex ω ∧
      (∀ i ≤ J, ((successor ω)^[i] start.dart).head ∉ active) ∧
      ∀ cell ∈ cells, z ∉ bad cell ∧
        square (entranceCellCenter origin step cell) (8 * step + 1) ⊆ square origin (R - l * step) ∧
        ((successor ω)^[J] start.dart).head ∉ square (entranceCellCenter origin step cell) (8 * step + 1) ∧
        ∃ n ≤ J, firstEntranceVisit start ω (entranceSquareDepth origin R)
          (((l : ℝ) + (w : ℝ) / 4) * step) (((l : ℝ) + 3 * (w : ℝ) / 4) * step)
          (squarePoints (entranceCellCenter origin step cell) (step / 2)) = some n := by
  let low := ((l : ℝ) + (w : ℝ) / 4) * step
  let high := ((l : ℝ) + 3 * (w : ℝ) / 4) * step
  have ht₁ : (1 : ℝ) ≤ step := by exact_mod_cast hstep
  have hw₄₄ : 44 ≤ w := by omega
  have hw' : (44 : ℝ) ≤ w := by exact_mod_cast hw₄₄
  have hl : 0 ≤ low := by dsimp [low]; positivity
  have hsep : low + 1 < high := by
    dsimp [low, high]
    nlinarith [mul_nonneg (sub_nonneg.mpr ht₁) (sub_nonneg.mpr hw')]
  have hhigh : high ≤ (((l + w) * step : ℕ) : ℝ) := by
    dsimp [high]
    push_cast
    nlinarith
  obtain ⟨band, J, hb, hJ, hdeep, hinactive, top, htopJ, htop⟩ :=
    entranceBand_exists_of_reachesCore hd start ω active hreach hl hsep hhigh
  have hwcard := entranceBandCells_card_ge_middle_band origin R step l w hstep (by omega) start ω hb
  have hmin : 882 + m ≤ (entranceBandCells origin step band).card := by
    exact_mod_cast (show ((882 + m : ℕ) : ℝ) ≤ (entranceBandCells origin step band).card by
      have hwReal : ((3 * (882 + m) : ℕ) : ℝ) ≤ w := by exact_mod_cast hw
      push_cast at hwReal ⊢
      linarith)
  obtain ⟨cells, hsub, hcount, hgood⟩ :=
    entranceBandCells_good_half bad domain m hz hstep start ω _ low high hb (hdomain band hb) hmin
  have hcountReal : ((entranceBandCells origin step band).card : ℝ) ≤ 2 * cells.card := by
    exact_mod_cast hcount
  refine ⟨cells, J, by linarith only [hwcard, hcountReal], hJ, hinactive, ?_⟩
  intro cell hc
  obtain ⟨hgoodCell, n, hv⟩ := hgood cell hc
  have hcontain := entranceBandCell_neighborhood hstep hw₄₄ hd start ω hb (hsub hc)
  have hdeepMem := (entranceSquareDepth_mem_square_iff hd).mp hdeep
  exact ⟨hgoodCell, fun _ h ↦ (Finset.mem_sdiff.mp (hcontain h)).1,
    fun h ↦ (Finset.mem_sdiff.mp (hcontain h)).2 hdeepMem, n,
    (firstEntranceVisit_le_high_hit start ω _ _ _ _ hv htop).trans htopJ, hv⟩

/-- A fixed finite cell domain for an entrance square. Its cardinality
is quadratic in the radius measured in cell widths. -/
def entranceBandCellDomain (R step : ℕ) : Finset Vertex :=
  square (0, 0) (R / step + 1)

theorem card_entranceBandCellDomain (R step : ℕ) :
    (entranceBandCellDomain R step).card = (2 * (R / step + 1) + 1) ^ 2 := by
  rw [entranceBandCellDomain, square, Finset.card_product, Int.card_Icc, pow_two]
  congr 1 <;> omega

private theorem entranceCellOfVertex_mem_domain {origin v : Vertex} {R step : ℕ}
    (ht : 0 < step) (hv : v ∈ square origin R) :
    entranceCellOfVertex origin step v ∈ entranceBandCellDomain R step := by
  rw [entranceBandCellDomain, mem_square]
  have ht' : (0 : ℤ) < step := by exact_mod_cast ht
  obtain ⟨h₁, h₂, h₃, h₄⟩ := (mem_square _ _ _).mp hv
  have hb (x : ℤ) (hlo : -(R : ℤ) ≤ x) (hhi : x ≤ (R : ℤ)) :
      -((R / step + 1 : ℕ) : ℤ) ≤ (x + (step / 2 : ℕ)) / (step : ℤ) ∧
      (x + (step / 2 : ℕ)) / (step : ℤ) ≤ ((R / step + 1 : ℕ) : ℤ) := by
    have hp := Int.ediv_le_ediv ht' (show -(R : ℤ) ≤ x + (step / 2 : ℕ) by omega)
    have hq := Int.ediv_le_ediv ht' (show x + (step / 2 : ℕ) ≤ (R : ℤ) + step by omega)
    rw [Int.neg_ediv, Int.sign_eq_one_of_pos ht'] at hp
    rw [Int.add_ediv_of_dvd_right (dvd_refl (step : ℤ)), Int.ediv_self ht'.ne'] at hq
    rw [Nat.cast_add, Int.natCast_ediv, Nat.cast_one]
    split at hp <;> omega
  have hx := hb (v.1 - origin.1) (by omega) (by omega)
  have hy := hb (v.2 - origin.2) (by omega) (by omega)
  simpa only [entranceCellOfVertex, Int.zero_sub, Int.zero_add] using
    And.intro hx.1 (And.intro hx.2 (And.intro hy.1 hy.2))

/-- The actual middle-band cells lie in the fixed quadratic cell domain. -/
theorem entranceBandCells_subset_domain {origin : Vertex} {R step l w : ℕ}
    (hstep : 0 < step) (hw : 44 ≤ w) (start : CutStub (square origin R)) (ω : Config)
    {band : List Dart} (hband : entranceBand start ω (entranceSquareDepth origin R)
      (((l : ℝ) + (w : ℝ) / 4) * step) (((l : ℝ) + 3 * (w : ℝ) / 4) * step) = some band) :
    entranceBandCells origin step band ⊆ entranceBandCellDomain R step := by
  have ht₁ : (1 : ℝ) ≤ step := by exact_mod_cast hstep
  have hw' : (44 : ℝ) ≤ w := by exact_mod_cast hw
  have hl : (0 : ℝ) ≤ ((l : ℝ) + (w : ℝ) / 4) * step := by positivity
  have hp := mul_nonneg (sub_nonneg.mpr ht₁) (sub_nonneg.mpr hw')
  have hsep : ((l : ℝ) + (w : ℝ) / 4) * step + 1 <
      ((l : ℝ) + 3 * (w : ℝ) / 4) * step := by nlinarith only [hp, ht₁, hw']
  intro cell hc
  obtain ⟨a, ha, he⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
  rw [← he]
  apply entranceCellOfVertex_mem_domain hstep
  have hdepth := (entranceBand_head_depth_bounds start ω hl hsep hband ha).1
  have hnonneg : (0 : ℝ) ≤ entranceSquareDepth origin R a.head.toPoint := by
    have hl' : (0 : ℝ) ≤ l := Nat.cast_nonneg _
    have hm := mul_nonneg hl' (Nat.cast_nonneg step : (0 : ℝ) ≤ step)
    nlinarith only [hdepth, hp, ht₁, hw', hm]
  have hmem := (entranceSquareDepth_mem_square_iff (d := 0) (Nat.zero_le R)).mp (by simpa using hnonneg)
  simpa using hmem

end Lorentz.Exposure
