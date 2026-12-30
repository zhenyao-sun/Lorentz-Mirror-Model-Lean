module

public import Lorentz.NetworkExterior
public import Mathlib.Combinatorics.SimpleGraph.Metric

@[expose] public section

namespace Lorentz.Network.Exterior

/-- The vertex adjacency of the multigraph. Wire names are retained
separately for the forest and for short circuit supports. -/
def simpleGraph (G : Exterior V E) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ e, (G.tail e = u ∧ G.head e = v) ∨ (G.tail e = v ∧ G.head e = u)
  symm := ⟨by
    rintro u v ⟨hne, e, h | h⟩
    · exact ⟨hne.symm, e, Or.inr h⟩
    · exact ⟨hne.symm, e, Or.inl h⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

noncomputable def rootCandidates (G : Exterior V E) (root : Fin 4 ↪ V) (v : V) : Finset (Fin 4) := by
  classical
  exact Finset.univ.filter (fun i => G.simpleGraph.Reachable v (root i))

theorem mem_rootCandidates (G : Exterior V E) (root : Fin 4 ↪ V) (v : V) (i : Fin 4) :
    i ∈ G.rootCandidates root v ↔ G.simpleGraph.Reachable v (root i) := by
  classical
  simp [rootCandidates]

/-- Minimizing four times distance plus the root index implements the
common lexicographic tie order. Unreachable roots are excluded. -/
noncomputable def nearestCell (G : Exterior V E) (root : Fin 4 ↪ V) (v : V) : Fin 4 := by
  classical
  exact if h : (G.rootCandidates root v).Nonempty then
    ((G.rootCandidates root v).exists_min_image
      (fun i => 4 * G.simpleGraph.dist v (root i) + i.val) h).choose
    else 0

noncomputable def nearestDepth (G : Exterior V E) (root : Fin 4 ↪ V) (v : V) : ℕ :=
  G.simpleGraph.dist v (root (G.nearestCell root v))

theorem nearestCell_spec (G : Exterior V E) (root : Fin 4 ↪ V) {v : V}
    (hv : (G.rootCandidates root v).Nonempty) :
    G.simpleGraph.Reachable v (root (G.nearestCell root v)) ∧
      ∀ i, G.simpleGraph.Reachable v (root i) →
        4 * G.nearestDepth root v + (G.nearestCell root v).val ≤
          4 * G.simpleGraph.dist v (root i) + i.val := by
  classical
  unfold nearestDepth nearestCell
  rw [dite_eq_left hv]
  let p := (G.rootCandidates root v).exists_min_image
    (fun i => 4 * G.simpleGraph.dist v (root i) + i.val) hv
  exact ⟨(G.mem_rootCandidates root v _).mp p.choose_spec.1,
    fun i hi => p.choose_spec.2 i ((G.mem_rootCandidates root v i).mpr hi)⟩

theorem nearestDepth_min (G : Exterior V E) (root : Fin 4 ↪ V) {v : V}
    {i : Fin 4} (hi : G.simpleGraph.Reachable v (root i)) :
    G.nearestDepth root v ≤ G.simpleGraph.dist v (root i) := by
  have hv : (G.rootCandidates root v).Nonempty := ⟨i, (G.mem_rootCandidates root v i).mpr hi⟩
  have hk := (G.nearestCell_spec root hv).2 i hi
  have hn := i.isLt
  omega

theorem nearestDepth_delimits_root (G : Exterior V E) (root : Fin 4 ↪ V) {v : V}
    (hv : (G.rootCandidates root v).Nonempty) (hd : G.nearestDepth root v = 0) :
    v = root (G.nearestCell root v) :=
  ((G.nearestCell_spec root hv).1.dist_eq_zero_iff).mp hd

theorem nearestDepth_root (G : Exterior V E) (root : Fin 4 ↪ V) (i : Fin 4) :
    G.nearestDepth root (root i) = 0 := by
  have h := G.nearestDepth_min root (SimpleGraph.Reachable.refl (G := G.simpleGraph) (root i))
  simpa using h

theorem nearestCell_root (G : Exterior V E) (root : Fin 4 ↪ V) (i : Fin 4) :
    G.nearestCell root (root i) = i := by
  have h : (G.rootCandidates root (root i)).Nonempty := ⟨i, (G.mem_rootCandidates root _ _).mpr
    (SimpleGraph.Reachable.refl (root i))⟩
  exact (root.injective (G.nearestDepth_delimits_root root h (G.nearestDepth_root root i))).symm

/-- A shortest walk to the selected root starts with a step in the same
cell. The tie rule is needed at both ends of the step. -/
theorem nearestCell_predecessor (G : Exterior V E) (root : Fin 4 ↪ V) {v : V}
    (hv : (G.rootCandidates root v).Nonempty) (hd : 0 < G.nearestDepth root v) :
    ∃ w, G.simpleGraph.Adj v w ∧ G.nearestCell root w = G.nearestCell root v ∧
      G.nearestDepth root w + 1 = G.nearestDepth root v := by
  let i := G.nearestCell root v
  have hvr : G.simpleGraph.Reachable v (root i) := (G.nearestCell_spec root hv).1
  obtain ⟨p, hp⟩ := hvr.exists_walk_length_eq_dist
  have hpn : ¬p.Nil := by
    intro hnil
    have hzero := hnil.length_eq_zero
    change p.length = G.nearestDepth root v at hp
    omega
  let w := p.snd
  have hadj : G.simpleGraph.Adj v w := p.adj_snd hpn
  have hwr : G.simpleGraph.Reachable w (root i) := p.tail.reachable
  have hw : (G.rootCandidates root w).Nonempty := ⟨i, (G.mem_rootCandidates root w i).mpr hwr⟩
  let j := G.nearestCell root w
  have hwj : G.simpleGraph.Reachable w (root j) := (G.nearestCell_spec root hw).1
  have hvj := hadj.reachable.trans hwj
  have h₁ := G.nearestDepth_min root hwr
  have h₂ := G.nearestDepth_min root hvj
  have h₃ := hadj.reachable.dist_triangle_left (root j)
  have h₄ := hadj.reachable.dist_triangle_left (root i)
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj] at h₃ h₄
  have hrest := G.simpleGraph.dist_le p.tail
  change G.simpleGraph.dist w (root i) ≤ p.tail.length at hrest
  have ht := p.length_tail_add_one hpn
  change p.length = G.nearestDepth root v at hp
  change G.nearestDepth root v ≤ _ at h₄
  change _ ≤ 1 + G.nearestDepth root w at h₃
  have heq : G.nearestDepth root w + 1 = G.nearestDepth root v := by omega
  have hei : G.simpleGraph.dist w (root i) = G.nearestDepth root w := by omega
  have hej : G.simpleGraph.dist v (root j) = G.nearestDepth root v := by omega
  have hi := (G.nearestCell_spec root hv).2 j hvj
  have hj := (G.nearestCell_spec root hw).2 i hwr
  rw [hej] at hi
  rw [hei] at hj
  exact ⟨w, hadj, Fin.ext (by dsimp [i, j] at hi hj ⊢; omega), heq⟩

/-- Orient the ordinary wires by nondecreasing distance from the root
set. This changes neither incidences nor vertex degrees. -/
def orientAway (G : Exterior V E) (depth : V → ℕ) : Exterior V E where
  tail e := if depth (G.tail e) ≤ depth (G.head e) then G.tail e else G.head e
  head e := if depth (G.tail e) ≤ depth (G.head e) then G.head e else G.tail e

theorem orientAway_degree [Fintype E] [DecidableEq V] (G : Exterior V E) (depth : V → ℕ) (v : V) :
    (G.orientAway depth).degree v = G.degree v := by
  unfold degree
  simp only [Finset.card_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : depth (G.tail e) ≤ depth (G.head e)
  · simp [orientAway, he]
  · simp [orientAway, he, Nat.add_comm]


noncomputable def nearestReach [Fintype V] (G : Exterior V E) (root : Fin 4 ↪ V) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => (G.rootCandidates root v).Nonempty)

theorem mem_nearestReach [Fintype V] (G : Exterior V E) (root : Fin 4 ↪ V) (v : V) :
    v ∈ G.nearestReach root ↔ (G.rootCandidates root v).Nonempty := by
  classical
  simp [nearestReach]

private theorem edge_nearest_info (G : Exterior V E) (root : Fin 4 ↪ V) (e : E) :
    ((G.rootCandidates root (G.tail e)).Nonempty ↔ (G.rootCandidates root (G.head e)).Nonempty) ∧
      ((G.rootCandidates root (G.tail e)).Nonempty →
        G.nearestDepth root (G.tail e) ≤ G.nearestDepth root (G.head e) + 1 ∧
        G.nearestDepth root (G.head e) ≤ G.nearestDepth root (G.tail e) + 1) := by
  by_cases he : G.tail e = G.head e
  · simp [he]
  · have ha : G.simpleGraph.Adj (G.tail e) (G.head e) :=
      ⟨he, e, Or.inl ⟨rfl, rfl⟩⟩
    have hreach {v w : V} (h : G.simpleGraph.Adj v w)
        (hv : (G.rootCandidates root v).Nonempty) : (G.rootCandidates root w).Nonempty := by
      obtain ⟨i, hi⟩ := hv
      exact ⟨i, (G.mem_rootCandidates root w i).mpr
        (h.symm.reachable.trans ((G.mem_rootCandidates root v i).mp hi))⟩
    refine ⟨⟨hreach ha, hreach ha.symm⟩, fun ht => ?_⟩
    have hb {v w : V} (h : G.simpleGraph.Adj v w)
        (hw : (G.rootCandidates root w).Nonempty) :
        G.nearestDepth root v ≤ G.nearestDepth root w + 1 := by
      let i := G.nearestCell root w
      have hwi : G.simpleGraph.Reachable w (root i) := (G.nearestCell_spec root hw).1
      have hv := G.nearestDepth_min root (h.reachable.trans hwi)
      have ht := h.reachable.dist_triangle_left (root i)
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr h] at ht
      change _ ≤ 1 + G.nearestDepth root w at ht
      omega
    exact ⟨hb ha (hreach ha ht), hb ha.symm ht⟩

theorem oriented_nearest_info (G : Exterior V E) (root : Fin 4 ↪ V) (e : E) :
    let D := G.orientAway (G.nearestDepth root)
    ((G.rootCandidates root (D.tail e)).Nonempty ↔ (G.rootCandidates root (D.head e)).Nonempty) ∧
      ((G.rootCandidates root (D.tail e)).Nonempty →
        G.nearestDepth root (D.tail e) ≤ G.nearestDepth root (D.head e) + 1 ∧
        G.nearestDepth root (D.head e) ≤ G.nearestDepth root (D.tail e) + 1) := by
  dsimp only
  have h := G.edge_nearest_info root e
  by_cases hle : G.nearestDepth root (G.tail e) ≤ G.nearestDepth root (G.head e)
  · simpa [orientAway, hle] using h
  · simpa [orientAway, hle] using
      (show ((G.rootCandidates root (G.head e)).Nonempty ↔ (G.rootCandidates root (G.tail e)).Nonempty) ∧
        ((G.rootCandidates root (G.head e)).Nonempty →
          G.nearestDepth root (G.head e) ≤ G.nearestDepth root (G.tail e) + 1 ∧
          G.nearestDepth root (G.tail e) ≤ G.nearestDepth root (G.head e) + 1) from
        ⟨h.1.symm, fun hv => (h.2 (h.1.mpr hv)).symm⟩)

theorem exists_oriented_parent (G : Exterior V E) (root : Fin 4 ↪ V) {v : V}
    (hv : (G.rootCandidates root v).Nonempty) (hd : 0 < G.nearestDepth root v) :
    let D := G.orientAway (G.nearestDepth root)
    ∃ e, D.head e = v ∧ (G.rootCandidates root (D.tail e)).Nonempty ∧
      G.nearestCell root (D.tail e) = G.nearestCell root v ∧
      G.nearestDepth root (D.tail e) + 1 = G.nearestDepth root v := by
  obtain ⟨w, hadj, hc, hdep⟩ := G.nearestCell_predecessor root hv hd
  have hw : (G.rootCandidates root w).Nonempty := by
    obtain ⟨i, hi⟩ := hv
    exact ⟨i, (G.mem_rootCandidates root w i).mpr
      (hadj.symm.reachable.trans ((G.mem_rootCandidates root v i).mp hi))⟩
  have hwire : ∃ e, (G.tail e = v ∧ G.head e = w) ∨ (G.tail e = w ∧ G.head e = v) := hadj.2
  obtain ⟨e, h | h⟩ := hwire
  · refine ⟨e, ?_⟩
    have hn : ¬G.nearestDepth root v ≤ G.nearestDepth root w := by omega
    simpa [orientAway, h.1, h.2, hn] using And.intro hw (And.intro hc hdep)
  · refine ⟨e, ?_⟩
    have hn : G.nearestDepth root w ≤ G.nearestDepth root v := by omega
    simpa [orientAway, h.1, h.2, hn] using And.intro hw (And.intro hc hdep)

/-- The nearest-root forest is constructed from the named exterior
wires. No shortest-path or cell consistency certificate is assumed.
The only capacity assumptions are the actual vertex degrees of the
exterior graph. -/
noncomputable def nearestRootForest [Fintype V] [Fintype E] [DecidableEq V]
    (G : Exterior V E) (root : Fin 4 ↪ V) (terminal : Finset V)
    (hdegree : ∀ v, G.degree v + (if v ∈ terminal then 3 else 0) ≤
      if v ∈ Finset.univ.map root then 3 else 4) :
    RootForest (G.orientAway (G.nearestDepth root)) := by
  classical
  let D := G.orientAway (G.nearestDepth root)
  let reach := G.nearestReach root
  let children := reach.filter fun v => 0 < G.nearestDepth root v
  let selected (v : children) : E :=
    (G.exists_oriented_parent root ((G.mem_nearestReach root _).mp
      (Finset.mem_filter.mp v.property).1) (Finset.mem_filter.mp v.property).2).choose
  have hselected (v : children) :
      D.head (selected v) = v.val ∧ (G.rootCandidates root (D.tail (selected v))).Nonempty ∧
        G.nearestCell root (D.tail (selected v)) = G.nearestCell root v.val ∧
        G.nearestDepth root (D.tail (selected v)) + 1 = G.nearestDepth root v.val :=
    (G.exists_oriented_parent root ((G.mem_nearestReach root _).mp
      (Finset.mem_filter.mp v.property).1) (Finset.mem_filter.mp v.property).2).choose_spec
  let t := Finset.univ.image selected
  have hroot (i : Fin 4) : root i ∈ reach := (G.mem_nearestReach root _).mpr
    ⟨i, (G.mem_rootCandidates root _ _).mpr (SimpleGraph.Reachable.refl _)⟩
  have hsupport (v : V) (hv : v ∈ reach) :
      v ∈ Finset.univ.map root ↔ G.nearestDepth root v = 0 := by
    constructor
    · intro h
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp h
      exact G.nearestDepth_root root i
    · intro h
      exact Finset.mem_map.mpr ⟨_, Finset.mem_univ _, (G.nearestDepth_delimits_root root
        ((G.mem_nearestReach root _).mp hv) h).symm⟩
  refine
    { reachable := reach
      root := root
      cell := G.nearestCell root
      depth := G.nearestDepth root
      tree := t
      terminal := terminal
      root_reachable := hroot
      root_cell := G.nearestCell_root root
      root_depth := G.nearestDepth_root root
      depth_zero := fun v hv => G.nearestDepth_delimits_root root ((G.mem_nearestReach root v).mp hv)
      tree_head_inj := ?_
      tree_child := ?_
      tree_tail := ?_
      tree_cell := ?_
      tree_depth := ?_
      edge_reach := ?_
      edge_depth := ?_
      degree_le := ?_ }
  · intro e he f hf heq
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hf
    have hvw := (hselected v).1.symm.trans (heq.trans (hselected w).1)
    exact congrArg selected (Subtype.ext hvw)
  · change t.image D.head = children
    ext v
    constructor
    · intro he
      obtain ⟨e, he, hev⟩ := Finset.mem_image.mp he
      obtain ⟨w, _, hew⟩ := Finset.mem_image.mp he
      have hval : w.val = v := (hselected w).1.symm.trans ((congrArg D.head hew).trans hev)
      exact hval ▸ w.property
    · intro hv
      let w : children := ⟨v, hv⟩
      exact Finset.mem_image.mpr ⟨selected w, Finset.mem_image_of_mem _ (Finset.mem_univ _),
        (hselected w).1⟩
  · intro e he
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp he
    exact (G.mem_nearestReach root _).mpr (hselected v).2.1
  · intro e he
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp he
    rw [(hselected v).1]
    exact (hselected v).2.2.1
  · intro e he
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp he
    rw [(hselected v).1]
    exact (hselected v).2.2.2
  · intro e
    change D.tail e ∈ G.nearestReach root ↔ D.head e ∈ G.nearestReach root
    simp only [mem_nearestReach]
    exact (G.oriented_nearest_info root e).1
  · intro e he
    exact (G.oriented_nearest_info root e).2 ((G.mem_nearestReach root _).mp he)
  · intro v hv
    rw [orientAway_degree]
    have hd := hdegree v
    by_cases h : G.nearestDepth root v = 0
    · have hs := (hsupport v hv).mpr h
      simpa only [ite_eq_left h, ite_eq_left hs] using hd
    · have hs : v ∉ Finset.univ.map root := fun H => h ((hsupport v hv).mp H)
      simpa only [ite_eq_right h, ite_eq_right hs] using hd

end Lorentz.Network.Exterior
