import LorentzMirror.Escape.Retention.SpliceCount
import LorentzMirror.Escape.Retention.SplitAssignment

namespace LorentzMirror.Retention.ArrowGraph

open scoped BigOperators Classical

noncomputable section

variable {V E : Type*} [DecidableEq V] (G : ArrowGraph V E) (S : Set V)

abbrev KeptVertex := {v : V // v ∉ S}

private def keepVertex : Option V → Option (KeptVertex S)
  | none => none
  | some v => if h : v ∉ S then some ⟨v, h⟩ else none

/-- The split graph indexed only by the remaining interior vertices. -/
def splitReducedGraph : ArrowGraph (KeptVertex S) E :=
  ⟨fun a => keepVertex S (G.tail a), fun a => keepVertex S (G.head a)⟩

theorem keepVertex_some_iff (p : Option V) (v : KeptVertex S) :
    keepVertex S p = some v ↔ p = some v.val := by
  cases p with
  | none => simp [keepVertex]
  | some u =>
    constructor
    · by_cases hu : u ∉ S
      · intro h
        have he : (⟨u, hu⟩ : KeptVertex S) = v := by simpa [keepVertex, hu] using h
        exact congrArg (fun z : KeptVertex S => some z.val) he
      · simp [keepVertex, hu]
    · intro he
      have hv := Option.some.inj he
      subst u
      simp [keepVertex, v.property]

private theorem map_keepVertex (p : Option V) :
    (keepVertex S p).map Subtype.val = (p.filter fun v => v ∉ S) := by
  cases p with
  | none => rfl
  | some v => by_cases hv : v ∈ S <;> simp [keepVertex, Option.filter, hv]

private theorem keepVertex_injective : Function.Injective (Option.map (Subtype.val : KeptVertex S → V)) :=
  Option.map_injective Subtype.val_injective

private theorem splitReduced_tail (a : E) :
    ((G.splitReducedGraph S).tail a).map Subtype.val = (G.splitVertices S).tail a :=
  map_keepVertex S (G.tail a)

private theorem splitReduced_head (a : E) :
    ((G.splitReducedGraph S).head a).map Subtype.val = (G.splitVertices S).head a :=
  map_keepVertex S (G.head a)

private def reducedArrival :
    (G.splitVertices S).Arrival ≃ (G.splitReducedGraph S).Arrival :=
  (Equiv.refl E).subtypeEquiv fun a => by
    change (G.splitVertices S).head a ≠ none ↔ (G.splitReducedGraph S).head a ≠ none
    rw [← splitReduced_head G S]
    cases (G.splitReducedGraph S).head a <;> simp

private def reducedDeparture :
    (G.splitVertices S).Departure ≃ (G.splitReducedGraph S).Departure :=
  (Equiv.refl E).subtypeEquiv fun a => by
    change (G.splitVertices S).tail a ≠ none ↔ (G.splitReducedGraph S).tail a ≠ none
    rw [← splitReduced_tail G S]
    cases (G.splitReducedGraph S).tail a <;> simp

/-- Removing the split vertices from the vertex index does not change the
actual local pairings or trajectories. -/
def splitReducedAssignments :
    (G.splitVertices S).DirectedAssignment ≃ (G.splitReducedGraph S).DirectedAssignment where
  toFun P :=
    { pair := (reducedArrival G S).symm.trans (P.pair.trans (reducedDeparture G S))
      atVertex a := by
        apply keepVertex_injective S
        change ((G.splitReducedGraph S).tail (P.pair ((reducedArrival G S).symm a)).val).map Subtype.val =
          ((G.splitReducedGraph S).head a.val).map Subtype.val
        rw [splitReduced_tail, splitReduced_head]
        exact P.atVertex _ }
  invFun P :=
    { pair := (reducedArrival G S).trans (P.pair.trans (reducedDeparture G S).symm)
      atVertex a := by
        have h := congrArg (Option.map Subtype.val) (P.atVertex ((reducedArrival G S) a))
        change ((G.splitReducedGraph S).tail (P.pair ((reducedArrival G S) a)).val).map Subtype.val =
          ((G.splitReducedGraph S).head a.val).map Subtype.val at h
        rw [splitReduced_tail, splitReduced_head] at h
        exact h }
  left_inv P := by apply DirectedAssignment.ext_pair; ext a; simp
  right_inv P := by apply DirectedAssignment.ext_pair; ext a; simp

theorem splitReduced_next (P : (G.splitVertices S).DirectedAssignment) :
    ((G.splitReducedAssignments S) P).next (G.splitReducedGraph S) = P.next (G.splitVertices S) := by
  funext a
  by_cases ha : (G.splitVertices S).head a = none
  · have hb : (G.splitReducedGraph S).head a = none := by
      apply keepVertex_injective S
      change ((G.splitReducedGraph S).head a).map Subtype.val = none
      exact (splitReduced_head G S a).trans ha
    simp [DirectedAssignment.next, ha, hb]
  · have hb : (G.splitReducedGraph S).head a ≠ none := fun he =>
      ha (by rw [← splitReduced_head, he]; rfl)
    rw [DirectedAssignment.next, dite_eq_right hb, DirectedAssignment.next, dite_eq_right ha]
    rfl

def splitReducedAcyclicEquiv :
    {P : (G.splitVertices S).DirectedAssignment // P.Acyclic (G.splitVertices S)} ≃
      {P : (G.splitReducedGraph S).DirectedAssignment // P.Acyclic (G.splitReducedGraph S)} :=
  (G.splitReducedAssignments S).subtypeEquiv fun P => by
    unfold DirectedAssignment.Acyclic
    rw [splitReduced_next]

private def reducedExitEquiv (v : KeptVertex S) :
    (G.splitReducedGraph S).ExitArrow v ≃ G.ExitArrow v.val :=
  (Equiv.refl E).subtypeEquiv fun a => keepVertex_some_iff S (G.tail a) v

private def reducedEntranceEquiv (v : KeptVertex S) :
    {a : E // (G.splitReducedGraph S).head a = some v} ≃ {a : E // G.head a = some v.val} :=
  (Equiv.refl E).subtypeEquiv fun a => keepVertex_some_iff S (G.head a) v

variable [Fintype V] [Fintype E] [DecidableEq E]

theorem splitReduced_balanced
    (hb : ∀ v, (G.outgoing Finset.univ (some v)).card = (G.incoming Finset.univ (some v)).card) :
    ∀ v, ((G.splitReducedGraph S).outgoing Finset.univ v).card =
      ((G.splitReducedGraph S).incoming Finset.univ v).card := by
  apply balance_boundary
  intro v
  have hout := Fintype.card_congr (reducedExitEquiv G S v)
  have hin := Fintype.card_congr (reducedEntranceEquiv G S v)
  simp only [Fintype.card_subtype] at hout hin
  exact hout.trans ((hb v.val).trans hin.symm)

/-- The outgoing Laplacian of the split, reduced graph is exactly the
principal minor on unsplit vertices. -/
theorem splitReduced_laplacian :
    exitLaplacian (fun v (a : (G.splitReducedGraph S).ExitArrow v) => (G.splitReducedGraph S).head a.val) =
      (exitLaplacian (fun v (a : G.ExitArrow v) => G.head a.val)).submatrix Subtype.val Subtype.val := by
  ext x y
  simp only [exitLaplacian, Matrix.submatrix_apply, Finset.sum_apply]
  rw [← (reducedExitEquiv G S x).sum_comp (fun a => exitRow x.val (G.head a.val) y.val)]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hn := keepVertex_some_iff S (G.head a.val) y
  have he := (Subtype.val_injective (p := (· ∉ S))).eq_iff (a := x) (b := y)
  change exitRow x (keepVertex S (G.head a.val)) y = exitRow x.val (G.head a.val) y.val
  simp only [exitRow, hn, he]

/-- The exact split-network count is the determinant of the corresponding
principal minor times the original factorial factor. A split vertex with
one departure contributes `0!`, so that factor is unchanged. -/
theorem card_acyclicAssignments_split
    (hn : ∀ v, Nonempty (G.ExitArrow v))
    (hb : ∀ v, (G.outgoing Finset.univ (some v)).card = (G.incoming Finset.univ (some v)).card)
    (hS : ∀ v ∈ S, Fintype.card (G.ExitArrow v) = 1) :
    (Nat.card {P : (G.splitVertices S).DirectedAssignment // P.Acyclic (G.splitVertices S)} : ℤ) =
      ((exitLaplacian (fun v (a : G.ExitArrow v) => G.head a.val)).submatrix
        (Subtype.val : KeptVertex S → V) Subtype.val).det *
        ∏ v, ((Fintype.card (G.ExitArrow v) - 1).factorial : ℤ) := by
  rw [Nat.card_congr (G.splitReducedAcyclicEquiv S)]
  have hN (v : KeptVertex S) : Nonempty ((G.splitReducedGraph S).ExitArrow v) :=
    let ⟨a⟩ := hn v.val
    ⟨(reducedExitEquiv G S v).symm a⟩
  rw [card_acyclicAssignments_general _ hN (G.splitReduced_balanced S hb), G.splitReduced_laplacian S]
  congr 1
  let fact (v : V) := ((Fintype.card (G.ExitArrow v) - 1).factorial : ℤ)
  have he : (∏ v : KeptVertex S, fact v.val) = ∏ v, fact v := by
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun v => v ∉ S) fact]
    have hm : (∏ v : {v : V // ¬ v ∉ S}, fact v.val) = 1 := by
      refine Finset.prod_eq_one fun v _ => ?_
      simp [fact, hS _ (Classical.not_not.mp v.property)]
    rw [hm, mul_one]
  rw [← he]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Fintype.card_congr (reducedExitEquiv G S v)]

/-- The split/original count ratio is the principal minor determinant divided
by the original determinant. Feasibility makes the denominator nonzero. -/
theorem split_assignment_count_ratio
    (hn : ∀ v, Nonempty (G.ExitArrow v))
    (hb : ∀ v, (G.outgoing Finset.univ (some v)).card = (G.incoming Finset.univ (some v)).card)
    (hS : ∀ v ∈ S, Fintype.card (G.ExitArrow v) = 1)
    (hfeas : Nonempty {P : G.DirectedAssignment // P.Acyclic G}) :
    (Nat.card {P : (G.splitVertices S).DirectedAssignment // P.Acyclic (G.splitVertices S)} : ℝ) /
      Nat.card {P : G.DirectedAssignment // P.Acyclic G} =
        (((exitLaplacian (fun v (a : G.ExitArrow v) => G.head a.val)).submatrix
          (Subtype.val : KeptVertex S → V) Subtype.val).det : ℝ) /
            ((exitLaplacian (fun v (a : G.ExitArrow v) => G.head a.val)).det : ℝ) := by
  let X := {P : G.DirectedAssignment // P.Acyclic G}
  let Y := {P : (G.splitVertices S).DirectedAssignment // P.Acyclic (G.splitVertices S)}
  let L := exitLaplacian (fun v (a : G.ExitArrow v) => G.head a.val)
  let D : Matrix (KeptVertex S) (KeptVertex S) ℤ := L.submatrix Subtype.val Subtype.val
  let F := ∏ v, ((Fintype.card (G.ExitArrow v) - 1).factorial : ℤ)
  have hX : (Nat.card X : ℝ) = (L.det : ℝ) * F := by
    have h := G.card_acyclicAssignments_general hn (G.balance_boundary hb)
    change (Nat.card X : ℤ) = L.det * F at h
    exact_mod_cast h
  have hY : (Nat.card Y : ℝ) = (D.det : ℝ) * F := by
    have h := G.card_acyclicAssignments_split S hn hb hS
    change (Nat.card Y : ℤ) = D.det * F at h
    exact_mod_cast h
  let _ : Finite G.DirectedAssignment := Finite.of_injective
    (fun P : G.DirectedAssignment => P.pair) (fun _ _ h => DirectedAssignment.ext_pair G h)
  let _ : Fintype X := Fintype.ofFinite X
  have hpos : 0 < (Nat.card X : ℝ) := by
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast (Fintype.card_pos_iff.mpr hfeas)
  have hf : (F : ℝ) ≠ 0 := by
    intro hz
    rw [hX, hz, mul_zero] at hpos
    exact (lt_irrefl _ hpos)
  change (Nat.card Y : ℝ) / Nat.card X = (D.det : ℝ) / (L.det : ℝ)
  rw [hY, hX, mul_div_mul_right _ _ hf]

/-- The actual principal-minor ratio takes the Schur-complement form when the
retained principal minor is invertible. -/
theorem principalMinor_ratio_schur (L : Matrix V V ℝ)
    (hD : (L.submatrix (Subtype.val : KeptVertex S → V) (Subtype.val : KeptVertex S → V)).det ≠ 0) :
    (L.submatrix (Subtype.val : KeptVertex S → V) (Subtype.val : KeptVertex S → V)).det / L.det =
      ((L.submatrix (Subtype.val : S → V) (Subtype.val : S → V)) -
        (L.submatrix (Subtype.val : S → V) (Subtype.val : KeptVertex S → V)) *
          (L.submatrix (Subtype.val : KeptVertex S → V) (Subtype.val : KeptVertex S → V))⁻¹ *
          (L.submatrix (Subtype.val : KeptVertex S → V) (Subtype.val : S → V))).det⁻¹ := by
  let A := L.submatrix (Subtype.val : S → V) (Subtype.val : S → V)
  let B := L.submatrix (Subtype.val : S → V) (Subtype.val : KeptVertex S → V)
  let C := L.submatrix (Subtype.val : KeptVertex S → V) (Subtype.val : S → V)
  let D := L.submatrix (Subtype.val : KeptVertex S → V) (Subtype.val : KeptVertex S → V)
  let e : S ⊕ KeptVertex S ≃ V := Equiv.sumCompl (· ∈ S)
  have heq : Matrix.fromBlocks A B C D = L.submatrix e e := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> rfl
  have hdL : (Matrix.fromBlocks A B C D).det = L.det := by
    rw [heq, Matrix.det_submatrix_equiv_self]
  change D.det / L.det = (A - B * D⁻¹ * C).det⁻¹
  rw [← hdL]
  exact det_split_ratio A B C D hD

end
end LorentzMirror.Retention.ArrowGraph
