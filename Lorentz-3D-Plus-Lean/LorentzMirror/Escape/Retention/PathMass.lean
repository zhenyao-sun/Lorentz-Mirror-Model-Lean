import LorentzMirror.Escape.Retention.OrderedPathBound

namespace LorentzMirror.Retention.ArrowGraph

open scoped Classical BigOperators

variable {V E : Type*} [DecidableEq V] [DecidableEq E] (G : ArrowGraph V E)
  (P : G.DirectedAssignment)

theorem next_left_unique {a b c : E} (ha : P.next G a = some c) (hb : P.next G b = some c) :
    a = b := by
  unfold DirectedAssignment.next at ha hb
  split at ha
  · contradiction
  · split at hb
    · contradiction
    · exact congrArg Subtype.val (P.pair.injective (Subtype.ext (Option.some.inj (ha.trans hb.symm))))

theorem EndsAt.follows {a z : E} (h : EndsAt (P.next G) a z) : P.Follows G a z := by
  induction h with
  | terminal _ => exact .refl
  | step hh _ ih => exact ih.head hh

/-- Two oriented incidences on the same terminal path are comparable in
the traversal order. The unique incoming local pairing determines any
predecessor on that path. -/
theorem follows_or_follows_of_same_terminal {a b z : E}
    (ha : EndsAt (P.next G) a z) (hb : EndsAt (P.next G) b z) :
    P.Follows G a b ∨ P.Follows G b a := by
  induction ha with
  | terminal ht => exact Or.inr (EndsAt.follows G P hb)
  | @step x y z hxy hy ih =>
    rcases ih hb with hyb | hby
    · exact Or.inl (hyb.head hxy)
    · cases hby with
      | refl => exact Or.inl (.single hxy)
      | tail hx hlast =>
        exact Or.inr ((G.next_left_unique P hlast hxy) ▸ hx)

variable (hP : P.Acyclic G)

/-- The terminal label at the end of a particular assigned path. -/
noncomputable def terminalOf (a : E) : E :=
  (EndsAt.exists_of_reachesSink (hP a)).choose

theorem terminalOf_spec (a : E) : EndsAt (P.next G) a (G.terminalOf P hP a) :=
  (EndsAt.exists_of_reachesSink (hP a)).choose_spec

theorem terminalOf_eq_iff {a b : E} :
    G.terminalOf P hP a = G.terminalOf P hP b ↔ P.Follows G a b ∨ P.Follows G b a := by
  constructor
  · intro h
    exact G.follows_or_follows_of_same_terminal P (h ▸ G.terminalOf_spec P hP a)
      (G.terminalOf_spec P hP b)
  · have heq (a b : E) (h : P.Follows G a b) :
        G.terminalOf P hP a = G.terminalOf P hP b := by
      unfold DirectedAssignment.Follows at h
      induction h using Relation.ReflTransGen.head_induction_on with
      | refl => rfl
      | @head x y hxy hy ih =>
        have hyb : EndsAt (P.next G) y (G.terminalOf P hP b) := ih ▸ G.terminalOf_spec P hP y
        exact (G.terminalOf_spec P hP x).unique (.step hxy hyb)
    rintro (h | h)
    · exact heq _ _ h
    · exact (heq _ _ h).symm

variable [Fintype E] {I : Type*} [Fintype I] (label : I → E) (w : I → ℝ)

/-- Total weight on a physical directed terminal path, indexed by its
terminal label. Labels that are not terminal have weight zero. -/
noncomputable def terminalPathMass (z : E) : ℝ :=
  ∑ i, if G.terminalOf P hP (label i) = z then w i else 0

/-- Summing squared terminal-path masses counts precisely the pairs of
probe incidences lying on a common path. -/
theorem sum_terminalPathMass_sq :
    ∑ z, (G.terminalPathMass P hP label w z)^2 =
      ∑ i, ∑ j, if G.terminalOf P hP (label i) = G.terminalOf P hP (label j) then
        w i * w j else 0 := by
  unfold terminalPathMass
  simp only [pow_two, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, ite_mul, zero_mul]
  split <;> simp_all [eq_comm]


section Average

variable [Fintype {P : G.DirectedAssignment // P.Acyclic G}]

local notation "Completion" => {P : G.DirectedAssignment // P.Acyclic G}

/-- Ordered-pair probability for the actual uniform assignment law. -/
noncomputable def orderedPathProb (a b : E) : ℝ :=
  (∑ X : Completion, if X.val.Follows G a b then (1 : ℝ) else 0) / Fintype.card Completion

private theorem average_common_terminal_le (a b : E) :
    (∑ X : Completion, if G.terminalOf X.val X.property a = G.terminalOf X.val X.property b
      then (1 : ℝ) else 0) / Fintype.card Completion ≤
      G.orderedPathProb a b + G.orderedPathProb b a := by
  unfold orderedPathProb
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun X _ => ?_
  by_cases h : G.terminalOf X.val X.property a = G.terminalOf X.val X.property b
  · rcases (G.terminalOf_eq_iff X.val X.property).mp h with hp | hp
    · simp [h,hp] <;> positivity
    · simp [h,hp] <;> positivity
  · simp [h] <;> positivity

/-- Summing the two possible traversal orders bounds the squared total
path masses by twice the weighted quadratic form of any available
pointwise ordered-path probability bound. -/
theorem expected_terminalPathMass_sq_le (K : I → I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hK : ∀ i j, G.orderedPathProb (label i) (label j) ≤ K i j) :
    (∑ X : Completion, ∑ z, (G.terminalPathMass X.val X.property label w z)^2) /
      Fintype.card Completion ≤ 2 * ∑ i, ∑ j, w i * w j * K i j := by
  have hex (i j : I) :
      (∑ X : Completion,
        if G.terminalOf X.val X.property (label i) = G.terminalOf X.val X.property (label j)
        then w i * w j else 0) / Fintype.card Completion =
      (w i * w j) * ((∑ X : Completion,
        if G.terminalOf X.val X.property (label i) = G.terminalOf X.val X.property (label j)
        then (1 : ℝ) else 0) / Fintype.card Completion) := by
    rw [← mul_div_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun X _ => ?_
    split_ifs <;> simp
  have hprob (i j : I) :
      (∑ X : Completion,
        if G.terminalOf X.val X.property (label i) = G.terminalOf X.val X.property (label j)
        then w i * w j else 0) / Fintype.card Completion ≤
      (w i * w j) * (K i j + K j i) := by
    rw [hex]
    exact mul_le_mul_of_nonneg_left
      ((G.average_common_terminal_le (label i) (label j)).trans
        (add_le_add (hK i j) (hK j i))) (mul_nonneg (hw i) (hw j))
  calc
    _ = ∑ i, ∑ j, (∑ X : Completion,
        if G.terminalOf X.val X.property (label i) = G.terminalOf X.val X.property (label j)
        then w i * w j else 0) / Fintype.card Completion := by
      simp only [G.sum_terminalPathMass_sq, div_eq_mul_inv, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
    _ ≤ ∑ i, ∑ j, (w i * w j) * (K i j + K j i) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hprob i j
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib]
      have hs : (∑ i, ∑ j, w i * w j * K j i) = ∑ i, ∑ j, w i * w j * K i j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [mul_comm (w j) (w i)]
      rw [hs, two_mul]

end Average

end LorentzMirror.Retention.ArrowGraph
