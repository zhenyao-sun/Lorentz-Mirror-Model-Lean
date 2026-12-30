import LorentzMirror.Moments.ExitGreen
import LorentzMirror.Escape.Retention.SpliceCount

open Filter
open scoped BigOperators Matrix Topology

namespace LorentzMirror.Moments.DirectedNetwork

variable {I T E : Type*} [Fintype I] [Fintype E] (G : DirectedNetwork I T E)

omit [Fintype I] in
theorem interiorOption_eq_some_iff (v : I ⊕ T) (x : I) :
    interiorOption v = some x ↔ v = .inl x := by
  cases v <;> simp [interiorOption]

def exitArrowEquiv (x : I) : G.arrowGraph.ExitArrow x ≃ G.InteriorExit x where
  toFun e := ⟨e.val, (interiorOption_eq_some_iff _ _).1 e.property⟩
  invFun e := ⟨e.val, (interiorOption_eq_some_iff _ _).2 e.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem arrowGraph_degree_counts (x : I) : by
    classical
    exact ((G.arrowGraph.outgoing Finset.univ (.some x)).card : ℝ) = G.outDegree x ∧
      ((G.arrowGraph.incoming Finset.univ (.some x)).card : ℝ) = G.inDegree x := by
  classical
  have hcount (f : E → I ⊕ T) :
      ((Finset.univ.filter (fun e => interiorOption (f e) = some x)).card : ℝ) =
        ∑ e, if f e = .inl x then 1 else 0 := by
    simp_rw [interiorOption_eq_some_iff]
    rw [← Finset.sum_filter (s := Finset.univ) (fun e => f e = .inl x) (fun _ => (1 : ℝ))]
    simp
  exact ⟨hcount G.tail, hcount G.head⟩

theorem arrowGraph_balanced (hb : G.Balanced) (x : I) : by
    classical
    exact (G.arrowGraph.outgoing Finset.univ (.some x)).card =
      (G.arrowGraph.incoming Finset.univ (.some x)).card := by
  classical
  have h := G.arrowGraph_degree_counts x
  exact_mod_cast h.1.trans ((hb x).trans h.2.symm)

theorem arrowGraph_exit_nonempty (hs : G.ReachesSink) (x : I) :
    Nonempty (G.arrowGraph.ExitArrow x) := by
  classical
  have h := (G.arrowGraph_degree_counts x).1
  have hp : 0 < (G.arrowGraph.outgoing Finset.univ (.some x)).card := by
    exact_mod_cast h.symm ▸ G.positive_outDegree hs x
  obtain ⟨e, he⟩ := Finset.card_pos.mp hp
  exact ⟨⟨e, (Finset.mem_filter.mp he).2⟩⟩

open Classical in
theorem arrowGraph_laplacian_eq_counting :
    ((Retention.exitLaplacian
      (fun x (e : G.arrowGraph.ExitArrow x) => G.arrowGraph.head e.val)).map
      (Int.castRingHom ℝ)) = G.countingLaplacian := by
  change ((Retention.exitLaplacian (fun x e => G.exitTarget x (G.exitArrowEquiv x e))).map
    (Int.castRingHom ℝ)) = _
  rw [Retention.exitLaplacian_reindex]
  rfl

open Classical in
/-- With uniform acyclic assignments, the finite source-to-sink endpoint
probability equals the outgoing walk's Green value. This theorem binds the
retention splice count to this graph and makes no posterior-law assertion. -/
theorem uniform_assignment_exit_ratio (hg : G.ReachesGround) (hb : G.Balanced)
    {s t : E} {x y : I} {a b : T}
    (hs : G.tail s = .inr a) (hsh : G.head s = .inl x)
    (ht : G.head t = .inr b) (hth : G.tail t = .inl y)
    (hfeas : Nonempty {P : G.arrowGraph.DirectedAssignment // P.Acyclic G.arrowGraph}) :
    (Nat.card {P : G.arrowGraph.DirectedAssignment // P.Acyclic G.arrowGraph ∧
        Retention.EndsAt (P.next G.arrowGraph) s t} : ℝ) /
      Nat.card {P : G.arrowGraph.DirectedAssignment // P.Acyclic G.arrowGraph} =
        (G.countingLaplacian⁻¹) x y := by
  have h := G.arrowGraph.terminal_connection_ratio
    (show G.arrowGraph.tail s = none by change interiorOption (G.tail s) = _; rw [hs]; rfl)
    (show G.arrowGraph.head t = none by change interiorOption (G.head t) = _; rw [ht]; rfl)
    ((interiorOption_eq_some_iff _ _).2 hsh)
    ((interiorOption_eq_some_iff _ _).2 hth)
    (G.arrowGraph_exit_nonempty (G.reachesSink_of_balanced hb hg))
    (G.arrowGraph_balanced hb) hfeas
  rwa [G.arrowGraph_laplacian_eq_counting] at h

end LorentzMirror.Moments.DirectedNetwork

namespace LorentzMirror.Moments.CutVolume

variable {d : ℕ} (V : CutVolume d) (ω : Environment d) (core : Finset (Site d))
variable (c : V.PathSigns ω)

/-- There is no feasibility premise left for the actual finite cut graph:
its fully paired physical sample gives an acyclic assignment. -/
theorem physicalAssignment_nonempty : by
    classical
    exact Nonempty {P : (V.physicalGraph ω core c).DirectedAssignment //
      P.Acyclic (V.physicalGraph ω core c)} :=
  ⟨⟨V.physicalAssignment ω core c, V.physicalAssignment_acyclic ω core c⟩⟩

open Classical in
/-- On the physical graph, the normalized count of acyclic assignments
joining the specified two terminals is the outgoing walk's exit limit.
The uniform conditional sampling needed to interpret this count under the
original environment law is a separate step. -/
theorem physical_assignment_ratio_is_walk_limit :
    let O := V.orientationFromSigns ω core c
    let G := V.directed ω core O
    ∀ (s t : V.Arrow ω core O) (x y) (a b : V.Terminal),
    G.tail s = .inr a → G.head s = .inl x →
    G.head t = .inr b → G.tail t = .inl y →
    Tendsto (fun n => G.exitPrefix (DirectedNetwork.sinkPayoff b) n x) atTop
      (𝓝 ((Nat.card {P : G.arrowGraph.DirectedAssignment // P.Acyclic G.arrowGraph ∧
        Retention.EndsAt (P.next G.arrowGraph) s t} : ℝ) /
        Nat.card {P : G.arrowGraph.DirectedAssignment // P.Acyclic G.arrowGraph})) := by
  intro O G s t x y a b hs hsh ht hth
  have hg := V.reachesGround ω core O
  have hb := V.orientationFromSigns_balanced ω core c
  have hr := G.uniform_assignment_exit_ratio hg hb hs hsh ht hth
    (V.physicalAssignment_nonempty ω core c)
  rw [hr]
  apply G.exitPrefix_tendsto_green hg hb t b y ht hth
  intro e he
  exact Subtype.ext (((V.head_terminal_iff ω core O b e).1 he).trans
    ((V.head_terminal_iff ω core O b t).1 ht).symm)

end LorentzMirror.Moments.CutVolume
