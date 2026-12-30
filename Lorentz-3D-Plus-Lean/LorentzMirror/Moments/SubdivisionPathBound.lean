import LorentzMirror.Moments.Subdivision
import LorentzMirror.Moments.FiniteExitLaw
import LorentzMirror.Escape.Retention.PathDualBound

open scoped BigOperators Matrix

namespace LorentzMirror.Moments.DirectedNetwork

variable {I T E : Type*} (G : DirectedNetwork I T E)

theorem oldVertex_injective : Function.Injective (oldVertex (I := I) (T := T) (E := E)) := by
  intro x y h
  cases x <;> cases y <;> simp_all [oldVertex]

theorem oldVertex_not_midpoint (z : I ⊕ T) (e : E) :
    oldVertex z ≠ midpointVertex e := by
  cases z <;> simp [oldVertex, midpointVertex]

/-- Every original step lifts to a two-step path through its labelled midpoint. -/
theorem subdivide_path_of_adj {x y : I ⊕ T} (h : G.DirectedAdj x y) :
    Relation.ReflTransGen G.subdivide.DirectedAdj (oldVertex x) (oldVertex y) := by
  obtain ⟨e, hx, hy⟩ := h
  have h₁ : G.subdivide.DirectedAdj (oldVertex x) (midpointVertex e) :=
    ⟨.inl e, congrArg oldVertex hx, rfl⟩
  have h₂ : G.subdivide.DirectedAdj (midpointVertex e) (oldVertex y) :=
    ⟨.inr e, rfl, congrArg oldVertex hy⟩
  exact (Relation.ReflTransGen.single h₁).tail h₂

theorem subdivide_old_path {x y : I ⊕ T}
    (h : Relation.ReflTransGen G.DirectedAdj x y) :
    Relation.ReflTransGen G.subdivide.DirectedAdj (oldVertex x) (oldVertex y) := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.trans (G.subdivide_path_of_adj h)

theorem subdivide_reachesSink (hs : G.ReachesSink) : G.subdivide.ReachesSink := by
  intro x
  cases x with
  | inl x =>
    obtain ⟨t, ht⟩ := hs x
    exact ⟨t, G.subdivide_old_path ht⟩
  | inr e =>
    have he : G.subdivide.DirectedAdj (midpointVertex e) (oldVertex (G.head e)) :=
      ⟨.inr e, rfl, rfl⟩
    cases hh : G.head e with
    | inl x =>
      obtain ⟨t, ht⟩ := hs x
      refine ⟨t, (Relation.ReflTransGen.single he).trans ?_⟩
      rw [hh]
      exact G.subdivide_old_path ht
    | inr t =>
      refine ⟨t, Relation.ReflTransGen.single ?_⟩
      simpa only [hh, oldVertex, midpointVertex] using he

theorem reachesGround_of_reachesSink (hs : G.ReachesSink) : G.ReachesGround := by
  intro x
  obtain ⟨t, ht⟩ := hs x
  refine ⟨t, Relation.ReflTransGen.mono ?_ _ _ ht⟩
  rintro u v ⟨e, ht, hh⟩
  exact ⟨e, Or.inl ⟨ht, hh⟩⟩

variable [Fintype E]

theorem subdivide_outDegree_old (x : I) : G.subdivide.outDegree (.inl x) = G.outDegree x := by
  classical
  unfold outDegree outFlux
  rw [Fintype.sum_sum_type]
  have h (e : E) : oldVertex (E := E) (G.tail e) = .inl (.inl x) ↔ G.tail e = .inl x := by
    change oldVertex (E := E) _ = oldVertex (.inl x : I ⊕ T) ↔ _
    exact oldVertex_injective.eq_iff
  simp [subdivide, midpointVertex, h]

theorem subdivide_inDegree_old (x : I) : G.subdivide.inDegree (.inl x) = G.inDegree x := by
  classical
  unfold inDegree inFlux
  rw [Fintype.sum_sum_type]
  have h (e : E) : oldVertex (E := E) (G.head e) = .inl (.inl x) ↔ G.head e = .inl x := by
    change oldVertex (E := E) _ = oldVertex (.inl x : I ⊕ T) ↔ _
    exact oldVertex_injective.eq_iff
  simp [subdivide, midpointVertex, h]

theorem subdivide_balanced (hb : G.Balanced) : G.subdivide.Balanced := by
  classical
  intro x
  cases x with
  | inl x => rw [G.subdivide_outDegree_old, G.subdivide_inDegree_old, hb x]
  | inr e =>
    unfold outDegree inDegree outFlux inFlux
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    have hn (z : I ⊕ T) : oldVertex z ≠ (Sum.inl (Sum.inr e) : (I ⊕ E) ⊕ T) :=
      oldVertex_not_midpoint z e
    simp [subdivide, midpointVertex, hn, Finset.sum_ite_eq']

open Classical in
/-- The retention count's squared energy is the same edge sum as the
cut network's energy. The sign difference disappears on squaring. -/
theorem arrowGraph_edgeEnergy [Fintype I] (u : I → ℝ) :
    G.arrowGraph.edgeEnergy u = G.energy u := by
  have h (z : I ⊕ T) : Retention.ArrowGraph.grounded u (interiorOption z) = zeroExtend u z := by
    cases z <;> rfl
  unfold Retention.ArrowGraph.edgeEnergy energy energyPair
  apply Finset.sum_congr rfl
  intro e _
  change (Retention.ArrowGraph.grounded u (interiorOption (G.tail e)) -
    Retention.ArrowGraph.grounded u (interiorOption (G.head e))) ^ 2 =
    G.gradient (zeroExtend u) e * G.gradient (zeroExtend u) e
  rw [h, h]
  unfold gradient
  ring

open Classical in
theorem acyclic_nonempty_of_reachesSink [Fintype I]
    (hs : G.ReachesSink) (hb : G.Balanced) :
    Nonempty {P : G.arrowGraph.DirectedAssignment // P.Acyclic G.arrowGraph} := by
  classical
  have hcount := G.arrowGraph.card_acyclicAssignments_general
    (G.arrowGraph_exit_nonempty hs) (G.arrowGraph.balance_boundary (G.arrowGraph_balanced hb))
  have hL := G.countingLaplacian_det_ne_zero (G.reachesGround_of_reachesSink hs) hb
  have hd : (Retention.exitLaplacian
      (fun x (a : G.arrowGraph.ExitArrow x) => G.arrowGraph.head a.val)).det ≠ 0 := by
    intro hz
    rw [← G.arrowGraph_laplacian_eq_counting] at hL
    apply hL
    have hcast := congrArg (Int.castRingHom ℝ) hz
    change (((Retention.exitLaplacian
      (fun x (a : G.arrowGraph.ExitArrow x) => G.arrowGraph.head a.val)).det : ℤ) : ℝ) = ((0 : ℤ) : ℝ) at hcast
    change ((Retention.exitLaplacian
      (fun x (a : G.arrowGraph.ExitArrow x) => G.arrowGraph.head a.val)).map
        (fun x : ℤ => (x : ℝ))).det = 0
    simpa only [Int.cast_det, Int.cast_zero] using hcast
  have hn : (Nat.card {P : G.arrowGraph.DirectedAssignment // P.Acyclic G.arrowGraph} : ℤ) ≠ 0 := by
    rw [hcount]
    exact mul_ne_zero hd (Finset.prod_ne_zero_iff.mpr (fun _ _ => by positivity))
  exact Nat.card_pos_iff.mp (Nat.pos_of_ne_zero (by exact_mod_cast hn)) |>.1

@[instance_reducible]
private noncomputable def acyclicFintype [Fintype I] :
    Fintype {P : G.arrowGraph.DirectedAssignment // P.Acyclic G.arrowGraph} := by
  classical
  letI : Finite G.arrowGraph.DirectedAssignment :=
    Finite.of_injective (fun P : G.arrowGraph.DirectedAssignment => P.pair)
      (fun _ _ h => Retention.ArrowGraph.DirectedAssignment.ext_pair G.arrowGraph h)
  exact Fintype.ofFinite _

open Classical in
/-- Apply the verified factor-four path-mass theorem to the actual
labelled cut graph after subdividing its routes. Every probe is a distinct
midpoint with exactly one incoming and one outgoing half-arrow. -/
theorem subdivided_midpoint_pathMass_le [Fintype I] (hs : G.ReachesSink) (hb : G.Balanced)
    {F : Type*} [Fintype F] (e : F ↪ E) (w : F → ℝ) (C : ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (hdual : ∀ u : I ⊕ E → ℝ, (∑ i, w i * u (.inr (e i))) ^ 2 ≤ C * G.subdivide.energy u)
    (hC : 0 ≤ C) :
    let Q := G.subdivide.arrowGraph
    letI : DecidableEq (I ⊕ E) := Classical.decEq _
    letI : DecidableEq (E ⊕ E) := Classical.decEq _
    letI : Fintype {P : Q.DirectedAssignment // P.Acyclic Q} := G.subdivide.acyclicFintype
    (∑ P : {P : Q.DirectedAssignment // P.Acyclic Q},
       ∑ z, (Q.terminalPathMass P.val P.property (fun i => .inr (e i)) w z) ^ 2) /
      Fintype.card {P : Q.DirectedAssignment // P.Acyclic Q} ≤ 4 * C := by
  classical
  intro Q
  letI : DecidableEq (I ⊕ E) := Classical.decEq _
  letI : DecidableEq (E ⊕ E) := Classical.decEq _
  letI : Fintype {P : Q.DirectedAssignment // P.Acyclic Q} := G.subdivide.acyclicFintype
  let site : F ↪ I ⊕ E := ⟨fun i => .inr (e i), fun _ _ h => e.injective (Sum.inr.inj h)⟩
  have hs' := G.subdivide_reachesSink hs
  have hb' := G.subdivide_balanced hb
  have ha (i : F) : Q.head (.inl (e i)) = some (site i) := rfl
  have hd (i : F) : Q.tail (.inr (e i)) = some (site i) := rfl
  have hAu (i : F) (a : E ⊕ E) (h : Q.head a = some (site i)) : a = .inl (e i) := by
    cases a with
    | inl a => exact congrArg Sum.inl (Sum.inr.inj (Option.some.inj h))
    | inr a =>
      change interiorOption (oldVertex (G.head a)) = some (.inr (e i)) at h
      exact (oldVertex_not_midpoint (G.head a) (e i) ((interiorOption_eq_some_iff _ _).1 h)).elim
  have hDu (i : F) (a : E ⊕ E) (h : Q.tail a = some (site i)) : a = .inr (e i) := by
    cases a with
    | inr a => exact congrArg Sum.inr (Sum.inr.inj (Option.some.inj h))
    | inl a =>
      change interiorOption (oldVertex (G.tail a)) = some (.inr (e i)) at h
      exact (oldVertex_not_midpoint (G.tail a) (e i) ((interiorOption_eq_some_iff _ _).1 h)).elim
  have hdegree (i : F) : Fintype.card (Q.ExitArrow (site i)) = 1 := by
    letI : Unique (Q.ExitArrow (site i)) :=
      ⟨⟨⟨.inr (e i), hd i⟩⟩, fun a => Subtype.ext (hDu i a.val a.property)⟩
    exact Fintype.card_unique
  have hd' (u : I ⊕ E → ℝ) : (∑ i, w i * u (site i)) ^ 2 ≤ C * G.subdivide.arrowGraph.edgeEnergy u := by
    rw [G.subdivide.arrowGraph_edgeEnergy]
    exact hdual u
  exact @Retention.ArrowGraph.expected_path_mass_sq_le_four_dual
    (I ⊕ E) (E ⊕ E) inferInstance inferInstance (Classical.decEq _) (Classical.decEq _)
    G.subdivide.arrowGraph G.subdivide.acyclicFintype F inferInstance site
    (fun i => .inl (e i)) (fun i => .inr (e i)) w C hw ha hd hAu hDu hdegree
    (G.subdivide.arrowGraph_exit_nonempty hs') (G.subdivide.arrowGraph_balanced hb')
    (G.subdivide.acyclic_nonempty_of_reachesSink hs' hb') hd' hC

/-- A weighted midpoint test is controlled by its tail test plus the
energy of the selected first halves. Parallel labels stay distinct. -/
theorem midpoint_dual_le_of_tail {F : Type*} [Fintype F] (e : F ↪ E) (w : F → ℝ)
    (C : ℝ) (hC : 0 ≤ C)
    (htail : ∀ u : I → ℝ,
      (∑ i, w i * zeroExtend u (G.tail (e i))) ^ 2 ≤ C * G.energy u)
    (a : I ⊕ E → ℝ) :
    (∑ i, w i * a (.inr (e i))) ^ 2 ≤
      (2 * ∑ i, w i ^ 2) * G.subdivide.energy a + 4 * C * G.subdivide.energy a := by
  classical
  let u (x : I) := a (.inl x)
  let v (f : E) := a (.inr f)
  have ha : Sum.elim u v = a := by funext x; cases x <;> rfl
  let g (f : E) := v f - zeroExtend u (G.tail f)
  have hhalf : (∑ f, g f ^ 2) ≤ G.subdivide.energy a := by
    rw [← ha, energy, energyPair, Fintype.sum_sum_type]
    simp only [gradient, subdivide, zeroExtend_midpoint, zeroExtend_old, g, pow_two]
    exact le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => mul_self_nonneg _))
  have hrestrict : (∑ i, g (e i) ^ 2) ≤ G.subdivide.energy a := by
    apply le_trans _ hhalf
    calc
      _ = ∑ f ∈ Finset.univ.image e, g f ^ 2 :=
        (Finset.sum_image (fun _ _ _ _ h => e.injective h)).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  have hfirst : (∑ i, w i * g (e i)) ^ 2 ≤ (∑ i, w i ^ 2) * G.subdivide.energy a :=
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w (fun i => g (e i))).trans
      (mul_le_mul_of_nonneg_left hrestrict (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hsecond : (∑ i, w i * zeroExtend u (G.tail (e i))) ^ 2 ≤ C * (2 * G.subdivide.energy a) :=
    (htail u).trans (mul_le_mul_of_nonneg_left (by
      rw [← ha]
      exact G.energy_le_twice_subdivided u v) hC)
  have hsum : (∑ i, w i * a (.inr (e i))) =
      (∑ i, w i * g (e i)) + ∑ i, w i * zeroExtend u (G.tail (e i)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [g, v]
    ring
  rw [hsum]
  have hcomp := sq_drop_le_two_grounded (∑ i, w i * g (e i))
    (-(∑ i, w i * zeroExtend u (G.tail (e i))))
  rw [sub_neg_eq_add, neg_sq] at hcomp
  exact hcomp.trans (by linarith)

end LorentzMirror.Moments.DirectedNetwork
