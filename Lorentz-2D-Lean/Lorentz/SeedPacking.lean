module

public import Lorentz.TraceDiameter

@[expose] public section

namespace Lorentz.Geometry

open Function Lorentz.Surgery MeasureTheory
open scoped BigOperators

theorem dartInterval_sublist (l : List Dart) (i j : ℕ) : (dartInterval l i j).Sublist l :=
  (List.take_prefix _ _).sublist.trans (List.drop_sublist _ _)

theorem traceSupport_mono {l u : List Dart} (h : l.Sublist u) :
    TraceSegment.support l ⊆ TraceSegment.support u := by
  intro d hd
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hd)
  exact List.mem_toFinset.mpr (List.mem_map_of_mem (h.subset he))

theorem traceSupport_nonempty {l : List Dart} (h : l ≠ []) :
    (TraceSegment.support l).Nonempty := by
  obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil l h
  exact ⟨d.bond, List.mem_toFinset.mpr (List.mem_map_of_mem hd)⟩

/-- All points of a bond with endpoints in a closed square belong to that square. -/
theorem dartPoint_mem_squarePoints (center : Vertex) (r : ℕ) (d : Dart) (t : ℝ)
    (h : d ∈ windowDarts (square center r)) (ht : t ∈ Set.Icc 0 1) :
    d.point t ∈ squarePoints center r := by
  obtain ⟨ha, hb⟩ := mem_windowDarts _ _ |>.mp h
  obtain ⟨ha₁, ha₂, ha₃, ha₄⟩ := (mem_square _ _ _).mp ha
  obtain ⟨hb₁, hb₂, hb₃, hb₄⟩ := (mem_square _ _ _).mp hb
  have ha₁' : (center.1 : ℝ) - r ≤ d.tail.1 := by exact_mod_cast ha₁
  have ha₂' : (d.tail.1 : ℝ) ≤ center.1 + r := by exact_mod_cast ha₂
  have ha₃' : (center.2 : ℝ) - r ≤ d.tail.2 := by exact_mod_cast ha₃
  have ha₄' : (d.tail.2 : ℝ) ≤ center.2 + r := by exact_mod_cast ha₄
  have hb₁' : (center.1 : ℝ) - r ≤ d.head.1 := by exact_mod_cast hb₁
  have hb₂' : (d.head.1 : ℝ) ≤ center.1 + r := by exact_mod_cast hb₂
  have hb₃' : (center.2 : ℝ) - r ≤ d.head.2 := by exact_mod_cast hb₃
  have hb₄' : (d.head.2 : ℝ) ≤ center.2 + r := by exact_mod_cast hb₄
  simp only [squarePoints, Set.mem_ofPred_eq, Dart.point, Vertex.toPoint, Prod.fst_add,
    Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have h0 := ht.1
  have h1 := sub_nonneg.mpr ht.2
  exact ⟨by nlinarith only [mul_le_mul_of_nonneg_left ha₁' h1, mul_le_mul_of_nonneg_left hb₁' h0],
    by nlinarith only [mul_le_mul_of_nonneg_left ha₂' h1, mul_le_mul_of_nonneg_left hb₂' h0],
    by nlinarith only [mul_le_mul_of_nonneg_left ha₃' h1, mul_le_mul_of_nonneg_left hb₃' h0],
    by nlinarith only [mul_le_mul_of_nonneg_left ha₄' h1, mul_le_mul_of_nonneg_left hb₄' h0]⟩

theorem iterate_tail_mem_window (ω : Config) (e : Dart) (l : List Dart) (W : Finset Vertex)
    (hhead : l.head? = some e) (hf : TraceSegment.follows ω l) (hne : l ≠ [])
    (hw : ∀ d ∈ l, d ∈ windowDarts W) (i : ℕ) (hi : i ≤ l.length) :
    ((successor ω)^[i] e).tail ∈ W := by
  rcases hi.eq_or_lt with he | hlt
  · have hlen : 0 < l.length := List.length_pos_iff.mpr hne
    let j := l.length - 1
    have hj : j < l.length := by dsimp [j]; omega
    rw [he, show l.length = j + 1 by dsimp [j]; omega, iterate_succ_apply', successor_tail,
      ← follows_getElem_iterate ω e l hhead hf]
    exact (mem_windowDarts _ _ |>.mp (hw _ (List.getElem_mem hj))).2
  · rw [← follows_getElem_iterate ω e l hhead hf i hlt]
    exact (mem_windowDarts _ _ |>.mp (hw _ (List.getElem_mem hlt))).1

/-- Keep whole bonds between consecutive cuts as an admissible packing piece. -/
theorem admissible_whole_dartInterval (ω : Config) (e : Dart) (l : List Dart)
    (hhead : l.head? = some e) (hf : TraceSegment.follows ω l) (hn : (l.map Dart.bond).Nodup)
    (region : Set Point) (r : ℝ) {i j : ℕ} (hij : i < j) (hj : j ≤ l.length)
    (hin : ∀ d ∈ l, ∀ t ∈ Set.Icc (0 : ℝ) 1, d.point t ∈ region)
    (hspan : r ≤ euclideanDistance (Vertex.toPoint ((successor ω)^[i] e).tail)
      (Vertex.toPoint ((successor ω)^[j] e).tail)) :
    TraceSegment.admissible ω region r (dartInterval l i j) := by
  let L := dartInterval l i j
  have hlen : L.length = j - i := dartInterval_length _ hj
  have hpos : 0 < L.length := by omega
  let X (k : ℕ) := Vertex.toPoint ((successor ω)^[k] e).tail
  refine ⟨List.length_pos_iff.mp hpos, dartInterval_bond_nodup hn _ _,
    follows_dartInterval ω hf i j, 0, 1, ⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩, ?_, ?_,
      X i, ?_, X j, ?_, hspan⟩
  · intro k
    simp [TraceSegment.lower, TraceSegment.upper]
  · rintro p ⟨k, t, ht, rfl⟩
    exact hin _ ((dartInterval_sublist _ _ _).subset (List.get_mem _ _)) _ (by
      simpa [TraceSegment.lower, TraceSegment.upper] using ht)
  · refine ⟨⟨0, hpos⟩, 0, by simp [TraceSegment.lower, TraceSegment.upper], ?_⟩
    change L[0].point 0 = X i
    rw [dartInterval_getElem _ hj hpos, follows_getElem_iterate ω e l hhead hf]
    simp [Dart.point, X]
  · let k := L.length - 1
    have hk : k < L.length := by dsimp [k]; omega
    refine ⟨⟨k, hk⟩, 1, by simp [TraceSegment.lower, TraceSegment.upper], ?_⟩
    change L[k].point 1 = X j
    rw [dartInterval_getElem _ hj, follows_getElem_iterate ω e l hhead hf]
    have he : i + k + 1 = j := by dsimp [k]; omega
    simp only [Dart.point, sub_self, zero_smul, one_smul, zero_add, X, ← he,
      iterate_succ_apply', successor_tail]

/-- For an admissible square packing path, either keep an actual elongated
subtrace, or charge the path to m disjoint admissible pieces at scale r/16. -/
theorem packing_trace_seed_or_small_pieces_at
    (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 10000)
    (m : ℕ) (hcount : 999 / 1000 + 4 * (m : ℝ) * δ ≤ 1)
    (center : Vertex) (R r : ℕ) (hr : 0 < r) (hmesh : 1 / (r : ℝ) ≤ δ)
    (mesh : ℝ) (hm : 0 < mesh) (hunit : (3/4 : ℝ) ≤ mesh * r)
    (hbox : mesh * ((R+1 : ℕ) : ℝ) ≤ 8) (ω : Config) (l : List Dart)
    (hw : ∀ d ∈ l, d ∈ windowDarts (square center (R + 1)))
    (hadm : TraceSegment.admissible ω (squarePoints center R) r l) :
    (∃ u : List Dart, u.Sublist l ∧
      LatticeSeedWitness δ (square center (R+1)) (Vertex.toPoint center) mesh ω u) ∨
    ∃ piece : Fin m → List Dart,
      (∀ i, (piece i).Sublist l ∧
        TraceSegment.admissible ω (squarePoints center (R+1)) ((r : ℝ)/16) (piece i)) ∧
      Pairwise (fun i j ↦ Disjoint (TraceSegment.support (piece i)) (TraceSegment.support (piece j))) := by
  rcases l with _ | ⟨e, rest⟩
  · exact (hadm.1 rfl).elim
  have hl₀ : (e :: rest).head? = some e := rfl
  let u := e :: rest
  have hhead : u.head? = some e := hl₀
  have hf : TraceSegment.follows ω u := hadm.2.2.1
  have hr' : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  let X (k : ℕ) := Vertex.toPoint ((successor ω)^[k] e).tail
  obtain ⟨i, j, hij, hj, hlen, hmax⟩ := exists_trace_diameter_indices ω e u hhead hf _ _ hr' hadm
  let d := (successor ω)^[i] e
  let L := dartInterval u i j
  have hL : L.length = j - i := dartInterval_length _ hj
  let lim (k : ℕ) := ((successor ω)^[k] d).tail
  have htime (k : ℕ) : lim k = ((successor ω)^[k+i] e).tail := by
    exact congrArg Dart.tail (iterate_add_apply (successor ω) k i e).symm
  have htime₀ : d.tail = ((successor ω)^[i] e).tail := rfl
  have htime₁ : lim L.length = ((successor ω)^[j] e).tail := by
    rw [htime, hL, Nat.sub_add_cancel hij.le]
  let D := euclideanDistance (X i) (X j)
  have hrD : (r : ℝ) ≤ D := hlen
  have hD : 0 < D := hr'.trans_le hrD
  have hscale : (3/4 : ℝ) ≤ mesh * D :=
    hunit.trans (mul_le_mul_of_nonneg_left hrD hm.le)
  have hmeshD : 1 / D ≤ δ := (one_div_le_one_div_of_le hr' hrD).trans hmesh
  have hD_eq : euclideanDistance d.tail.toPoint (lim L.length).toPoint = D := by
    rw [htime₀, htime₁]
  have hlocal (k : ℕ) (hk : k ≤ L.length) :
      let p := seedLatticePoint (Vertex.toPoint center) mesh (lim k)
      lim k ∈ square center (R+1) ∧ |p.1| ≤ 8 ∧ |p.2| ≤ 8 := by
    have hmem : lim k ∈ square center (R+1) := by
      rw [htime]
      exact iterate_tail_mem_window ω e u _ hhead hf hadm.1 hw _ (by omega)
    obtain ⟨h₁, h₂, h₃, h₄⟩ := (mem_square _ _ _).mp hmem
    have h₁' : (center.1 : ℝ) - ((R+1 : ℕ) : ℝ) ≤ (lim k).1 := by exact_mod_cast h₁
    have h₂' : ((lim k).1 : ℝ) ≤ center.1 + ((R+1 : ℕ) : ℝ) := by exact_mod_cast h₂
    have h₃' : (center.2 : ℝ) - ((R+1 : ℕ) : ℝ) ≤ (lim k).2 := by exact_mod_cast h₃
    have h₄' : ((lim k).2 : ℝ) ≤ center.2 + ((R+1 : ℕ) : ℝ) := by exact_mod_cast h₄
    have h₅ : |((lim k).1 : ℝ) - center.1| ≤ ((R+1 : ℕ) : ℝ) :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have h₆ : |((lim k).2 : ℝ) - center.2| ≤ ((R+1 : ℕ) : ℝ) :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    refine ⟨hmem, ?_, ?_⟩ <;> simp only [seedLatticePoint, Vertex.toPoint, abs_mul, abs_of_pos hm]
    · exact (mul_le_mul_of_nonneg_left h₅ hm.le).trans hbox
    · exact (mul_le_mul_of_nonneg_left h₆ hm.le).trans hbox
  rcases seed_or_many_diameter_intervals δ hδ hδ' m hcount (square center (R+1))
    (Vertex.toPoint center) mesh hm ω d L
    (dartInterval_head?_eq ω e u hhead hf hij hj) (follows_dartInterval ω hf i j)
    hlocal (by
      change 0 < euclideanDistance d.tail.toPoint (lim L.length).toPoint ∧ _ ∧ _
      rw [hD_eq]
      exact ⟨hD, hscale, hmeshD⟩)
    (by
      intro k hk
      change euclideanDistance d.tail.toPoint (lim k).toPoint ≤
        euclideanDistance d.tail.toPoint (lim L.length).toPoint ∧
        euclideanDistance (lim L.length).toPoint (lim k).toPoint ≤
          euclideanDistance d.tail.toPoint (lim L.length).toPoint
      rw [hD_eq, htime₁, htime₀, htime k]
      exact ⟨hmax i (k+i) (hij.le.trans hj) (by omega), hmax j (k+i) hj (by omega)⟩)
    with ⟨a, b, _, _, hseed⟩ | ⟨hit, last, hmono, hbound, hsmall⟩
  · exact Or.inl ⟨dartInterval L a b, (dartInterval_sublist _ _ _).trans (dartInterval_sublist _ _ _), hseed⟩
  · let piece (a : Fin m) := dartInterval L (hit a.castSucc) (last a)
    have hLnodup : (L.map Dart.bond).Nodup := dartInterval_bond_nodup hadm.2.1 _ _
    refine Or.inr ⟨piece, ?_, ?_⟩
    · intro a
      obtain ⟨ha, hb, hdist⟩ := hsmall a
      refine ⟨(dartInterval_sublist _ _ _).trans (dartInterval_sublist _ _ _), ?_⟩
      apply admissible_whole_dartInterval ω d L (dartInterval_head?_eq ω e u hhead hf hij hj)
        (follows_dartInterval ω hf i j) hLnodup _ _ ha (hb.trans (hbound _))
      · intro edge he t ht
        exact dartPoint_mem_squarePoints center (R+1) edge t
          (hw _ ((dartInterval_sublist _ _ _).subset he)) ht
      · change (r : ℝ)/16 ≤ euclideanDistance (lim (hit a.castSucc)).toPoint (lim (last a)).toPoint
        change euclideanDistance d.tail.toPoint (lim L.length).toPoint / 16 < _ at hdist
        rw [htime₀, htime₁] at hdist
        exact (div_le_div_of_nonneg_right hrD (by norm_num)).trans hdist.le
    · intro a b hab
      rcases lt_or_gt_of_ne hab with hlt | hlt
      · have hh : a.succ ≤ b.castSucc := Nat.succ_le_of_lt hlt
        exact dartInterval_support_disjoint hLnodup
          ((hsmall a).2.1.trans (hmono.monotone hh))
          ((hsmall a).2.1.trans (hbound _)) ((hsmall b).2.1.trans (hbound _))
      · have hh : b.succ ≤ a.castSucc := Nat.succ_le_of_lt hlt
        exact (dartInterval_support_disjoint hLnodup
          ((hsmall b).2.1.trans (hmono.monotone hh))
          ((hsmall b).2.1.trans (hbound _)) ((hsmall a).2.1.trans (hbound _))).symm


/-- The radius-span specialization with mesh `1/r`. -/
theorem packing_trace_seed_or_small_pieces
    (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 10000)
    (m : ℕ) (hcount : 999 / 1000 + 4 * (m : ℝ) * δ ≤ 1)
    (center : Vertex) (r : ℕ) (hr : 0 < r) (hmesh : 1 / (r : ℝ) ≤ δ)
    (ω : Config) (l : List Dart)
    (hw : ∀ d ∈ l, d ∈ windowDarts (square center (r + 1)))
    (hadm : TraceSegment.admissible ω (squarePoints center r) r l) :
    (∃ u : List Dart, u.Sublist l ∧
      LatticeSeedWitness δ (square center (r+1)) (Vertex.toPoint center) (1/(r : ℝ)) ω u) ∨
    ∃ piece : Fin m → List Dart,
      (∀ i, (piece i).Sublist l ∧
        TraceSegment.admissible ω (squarePoints center (r+1)) ((r : ℝ)/16) (piece i)) ∧
      Pairwise (fun i j ↦ Disjoint (TraceSegment.support (piece i)) (TraceSegment.support (piece j))) := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hunit : (3/4 : ℝ) ≤ (1 / (r : ℝ)) * r := by
    rw [div_mul_cancel₀ _ hr'.ne']
    norm_num
  have hbox : (1 / (r : ℝ)) * ((r+1 : ℕ) : ℝ) ≤ 8 := by
    push_cast
    rw [one_div, inv_mul_eq_div]
    apply (div_le_iff₀ hr').mpr
    have h₁ : (1 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  exact packing_trace_seed_or_small_pieces_at δ hδ hδ' m hcount center r r hr hmesh
    (1/(r : ℝ)) (one_div_pos.mpr hr') hunit hbox ω l hw hadm

end Lorentz.Geometry
