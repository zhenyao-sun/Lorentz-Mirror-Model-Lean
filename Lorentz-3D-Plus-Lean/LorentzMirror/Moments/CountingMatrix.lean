import LorentzMirror.Moments.ActualAssignment
import LorentzMirror.Moments.Dirichlet
import LorentzMirror.Escape.Retention.RecordReconstruction

open scoped BigOperators Matrix

namespace LorentzMirror.Moments.DirectedNetwork

variable {I T E : Type*} [Fintype I] [Fintype E] (G : DirectedNetwork I T E)

noncomputable section

abbrev InteriorExit (x : I) := {e : E // G.tail e = .inl x}

instance (x : I) : Fintype (G.InteriorExit x) := Fintype.ofFinite _

abbrev SourceArrow := {e : E // DirectedNetwork.interiorOption (G.tail e) = none}

instance : Fintype G.SourceArrow := Fintype.ofFinite _

def exitTarget (x : I) (e : G.InteriorExit x) : Option I := interiorOption (G.head e.val)

def sourceHead (e : G.SourceArrow) : Option I := interiorOption (G.head e.val)

private def toRecordArrow (e : E) : Retention.NetworkArrow G.SourceArrow G.InteriorExit := by
  classical
  by_cases h : interiorOption (G.tail e) = none
  · exact .inl ⟨e, h⟩
  · let hx := exists_interior_of_option_ne h
    exact .inr ⟨hx.choose, ⟨e, hx.choose_spec⟩⟩

/-- Keeping explicit source labels and indexing exits by their tail only
reindexes the actual arrow type. -/
def recordArrowEquiv : Retention.NetworkArrow G.SourceArrow G.InteriorExit ≃ E where
  toFun
    | .inl e => e.val
    | .inr ⟨_, e⟩ => e.val
  invFun := G.toRecordArrow
  left_inv e := by
    classical
    cases e with
    | inl e =>
      change G.toRecordArrow e.val = .inl e
      unfold toRecordArrow
      rw [dite_eq_left e.property]
    | inr a =>
      obtain ⟨x, e⟩ := a
      change G.toRecordArrow e.val = .inr ⟨x, e⟩
      unfold toRecordArrow
      split
      · rename_i ht
        simp only [e.property] at ht
        cases ht
      · rename_i h
        have he := (exists_interior_of_option_ne h).choose_spec
        have hx := Sum.inl.inj (he.symm.trans e.property)
        apply congrArg Sum.inr
        apply Sigma.ext hx
        refine (Subtype.heq_iff_coe_eq (fun b => ?_)).2 rfl
        change G.tail b = .inl (exists_interior_of_option_ne h).choose ↔ G.tail b = .inl x
        exact Iff.of_eq (congrArg (fun y : I => G.tail b = Sum.inl y) hx)
  right_inv e := by unfold toRecordArrow; split <;> rfl

omit [Fintype I] [Fintype E] in
theorem recordGraph_tail (e : Retention.NetworkArrow G.SourceArrow G.InteriorExit) :
    (Retention.recordGraph G.sourceHead G.exitTarget).tail e =
      G.arrowGraph.tail (G.recordArrowEquiv e) := by
  cases e with
  | inl e => exact e.property.symm
  | inr a =>
    have ha := a.2.property
    change some a.1 = interiorOption (G.tail a.2.val)
    rw [ha]
    rfl

omit [Fintype I] [Fintype E] in
theorem recordGraph_head (e : Retention.NetworkArrow G.SourceArrow G.InteriorExit) :
    (Retention.recordGraph G.sourceHead G.exitTarget).head e =
      G.arrowGraph.head (G.recordArrowEquiv e) := by
  cases e <;> rfl

/-- Determinant matrix from last-exit forest counting, on the actual
interior vertex set. -/
def countingLaplacian : Matrix I I ℝ := by
  classical
  exact (Retention.exitLaplacian G.exitTarget).map Int.cast

/-- The combinatorial count's matrix is the actual grounded outgoing
Dirichlet operator, including the loss of exits to labelled terminals. -/
theorem countingLaplacian_mulVec (u : I → ℝ) :
    G.countingLaplacian *ᵥ u = G.dirichlet u := by
  classical
  ext x
  rw [Matrix.mulVec]
  simp only [dotProduct, countingLaplacian, Matrix.map_apply, Retention.exitLaplacian,
    Finset.sum_apply, Int.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hsum : (∑ a : G.InteriorExit x,
      ∑ y, (((if x = y then 1 else 0) : ℤ) - (if G.exitTarget x a = some y then 1 else 0) : ℤ) * u y) =
      ∑ a : G.InteriorExit x, (u x - zeroExtend u (G.head a.val)) := by
    apply Finset.sum_congr rfl
    intro a _
    cases h : G.head a.val <;>
      simp [exitTarget, h, interiorOption, sub_mul, Finset.sum_sub_distrib, ite_mul]
  change (∑ a : G.InteriorExit x,
      ∑ y, (((if x = y then 1 else 0) : ℤ) - (if G.exitTarget x a = some y then 1 else 0) : ℤ) * u y) = _
  rw [hsum]
  unfold dirichlet outFlux
  rw [← Finset.sum_filter (s := Finset.univ) (fun e => G.tail e = .inl x)]
  have hfilter := Finset.sum_subtype_eq_sum_filter (s := (Finset.univ : Finset E))
    (p := fun e => G.tail e = .inl x) (fun e => u x - zeroExtend u (G.head e))
  simp only [Finset.subtype_univ] at hfilter
  rw [hfilter]
  apply Finset.sum_congr rfl
  intro e he
  have h := (Finset.mem_filter.mp he).2
  simp [gradient, h]

open Classical in
theorem countingLaplacian_det_ne_zero (hg : G.ReachesGround) (hb : G.Balanced) :
    G.countingLaplacian.det ≠ 0 := by
  classical
  apply isUnit_iff_ne_zero.mp
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro u v h
  exact G.dirichlet_injective hg hb (by simpa only [G.countingLaplacian_mulVec] using h)

end
end LorentzMirror.Moments.DirectedNetwork
