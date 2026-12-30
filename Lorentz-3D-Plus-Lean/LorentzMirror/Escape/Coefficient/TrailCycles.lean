import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Multiset.Basic

open SimpleGraph

namespace LorentzMirror.Escape.Coefficient

variable {V : Type*} {G : SimpleGraph V}

abbrev RootedCycle (G : SimpleGraph V) := Σ v : V, {w : G.Walk v v // w.IsCycle}

def cycleVertices (c : RootedCycle G) : Set V := {v | v ∈ c.2.val.support}

def cycleEdges (c : RootedCycle G) : Multiset (Sym2 V) := c.2.val.edges

def walkVertices (w : G.Walk u v) : Set V := {x | x ∈ w.support}

/-- Each cycle is rooted at a vertex present in the starting set or in a
previous cycle. This order lets its arcs between old vertices be added as ears. -/
inductive AttachedCycles (G : SimpleGraph V) : Set V → List (RootedCycle G) → Prop
  | nil (S : Set V) : AttachedCycles G S []
  | cons {S : Set V} {c : RootedCycle G} {cs : List (RootedCycle G)}
      (h : c.1 ∈ S) (ht : AttachedCycles G (S ∪ cycleVertices c) cs) :
      AttachedCycles G S (c :: cs)

theorem AttachedCycles.mono {S T : Set V} {cs : List (RootedCycle G)}
    (h : AttachedCycles G S cs) (hST : S ⊆ T) : AttachedCycles G T cs := by
  induction h generalizing T with
  | nil _ => exact .nil _
  | cons h ht ih => exact .cons (hST h) (ih (Set.union_subset_union_left _ hST))

private theorem walkVertices_cons {u v w : V} (h : G.Adj u v) (p : G.Walk v w) :
    walkVertices (.cons h p) = insert u (walkVertices p) := by
  ext x
  simp [walkVertices]

theorem walkVertices_append (p : G.Walk u v) (q : G.Walk v w) :
    walkVertices (p.append q) = walkVertices p ∪ walkVertices q := by
  ext x
  simp [walkVertices, Walk.mem_support_append_iff]

/-- Loop erasure preserves the remaining edges as a list of attached simple
cycles. The order is the reverse of deletion. This proof works without any
assumption on degree or ambient finiteness. -/
theorem bypass_attachedCycles [DecidableEq V] {u v : V} (w : G.Walk u v) (ht : w.IsTrail) :
    ∃ cs : List (RootedCycle G), AttachedCycles G (walkVertices w.bypass) cs ∧
      (w.edges : Multiset (Sym2 V)) = (w.bypass.edges : Multiset (Sym2 V)) + (cs.map cycleEdges).sum := by
  induction w with
  | nil => exact ⟨[], .nil _, by simp [Walk.bypass]⟩
  | cons h w ih =>
    obtain ⟨htrail, hhead⟩ := (Walk.isTrail_cons h w).mp ht
    obtain ⟨cs, hcs, hedges⟩ := ih htrail
    rw [Walk.bypass]
    split_ifs with hp
    · let p := w.bypass.takeUntil _ hp
      let q := w.bypass.dropUntil _ hp
      have happ : p.append q = w.bypass := Walk.take_spec _ _
      have hc : (Walk.cons h p).IsCycle := (Walk.cons_isCycle_iff p h).mpr
        ⟨w.bypass_isPath.takeUntil hp, fun he =>
          hhead (w.edges_bypass_subset_edges (w.bypass.edges_takeUntil_subset_edges hp he))⟩
      let c : RootedCycle G := ⟨_, Walk.cons h p, hc⟩
      refine ⟨c :: cs, .cons q.start_mem_support (hcs.mono ?_), ?_⟩
      · change walkVertices w.bypass ⊆ walkVertices q ∪ cycleVertices c
        conv_lhs => rw [← happ, walkVertices_append]
        exact Set.union_subset (fun x hx => Or.inr (by simp [c,cycleVertices,walkVertices] at *; exact Or.inr hx))
          (fun x hx => Or.inl hx)
      · rw [← happ, Walk.edges_append, ← Multiset.coe_add] at hedges
        simp only [Walk.edges_cons, ← Multiset.cons_coe, List.map_cons, List.sum_cons,
          cycleEdges, c]
        rw [hedges]
        simp only [← Multiset.singleton_add]
        ac_rfl
    · refine ⟨cs, hcs.mono ?_, ?_⟩
      · rw [walkVertices_cons]
        exact Set.subset_insert _ _
      · simp only [Walk.edges_cons, ← Multiset.cons_coe]
        rw [hedges]
        simp only [← Multiset.singleton_add]
        ac_rfl

/-- A nonempty closed trail has a simple cycle containing its first edge;
all other edges can then be processed by successively attaching cycles. -/
theorem closedTrail_attachedCycles [DecidableEq V] {u : V} (w : G.Walk u u) (ht : w.IsCircuit) :
    ∃ c : RootedCycle G, c.2.val.edges.head? = w.edges.head? ∧
      ∃ cs : List (RootedCycle G), AttachedCycles G (cycleVertices c) cs ∧
        (w.edges : Multiset (Sym2 V)) = cycleEdges c + (cs.map cycleEdges).sum := by
  cases w with
  | nil => exact (ht.not_nil (by simp)).elim
  | cons h w =>
    have hh := (Walk.isTrail_cons h w).mp ht.isTrail
    let c : RootedCycle G :=
      ⟨_, Walk.cons h w.bypass, ht.isCycle_cycleBypass⟩
    obtain ⟨cs, ha, he⟩ := bypass_attachedCycles w hh.1
    refine ⟨c,rfl,cs,ha.mono ?_,?_⟩
    · exact fun v hv => List.mem_cons_of_mem _ hv
    · simp only [Walk.edges_cons, cycleEdges, c, ← Multiset.cons_coe]
      rw [he]
      simp only [← Multiset.singleton_add, add_assoc]

end LorentzMirror.Escape.Coefficient
