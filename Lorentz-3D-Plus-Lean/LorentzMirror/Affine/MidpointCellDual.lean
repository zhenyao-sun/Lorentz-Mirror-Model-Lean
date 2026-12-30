import LorentzMirror.Moments.SubdivisionPathBound

open scoped BigOperators

namespace LorentzMirror.Moments.DirectedNetwork

variable {I T E Q F : Type*} [Fintype I] [Fintype E] [Fintype F]
    (G : DirectedNetwork I T E)

/-- Group the squared tail errors by the actual interior departure
incidences. Grounded terminal tails contribute zero. -/
theorem sum_tail_sq (u : I → ℝ) :
    ∑ e : E, (zeroExtend u (G.tail e)) ^ 2 = ∑ x : I, G.outDegree x * u x ^ 2 := by
  classical
  calc
    _ = ∑ e : E, ∑ x : I, if G.tail e = .inl x then u x ^ 2 else 0 := by
      apply Finset.sum_congr rfl
      intro e _
      cases h : G.tail e with
      | inl x => simp [h]
      | inr t => simp [h]
    _ = ∑ x : I, ∑ e : E, if G.tail e = .inl x then u x ^ 2 else 0 :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      rw [outDegree, outFlux, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro e _
      split <;> simp_all

/-- Use the actual tail degrees to lift the retained-cell residual
comparison and the individual cell-mean bound to a selected weighted
tail test. The two constants multiply the squared l2 weight and the
squared total mass, respectively. -/
theorem selected_tail_dual_of_cells (selected : F ↪ E) (w : F → ℝ) (hw : ∀ i, 0 ≤ w i)
    (cell : I → Q) (mean : (I → ℝ) → Q → ℝ)
    (D A C : ℝ) (hD : 0 ≤ D) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hdegree : ∀ x, G.outDegree x ≤ D)
    (hresidual : ∀ u, ∑ x, (u x - mean u (cell x))^2 ≤ A * G.energy u)
    (hmean : ∀ u q, (mean u q)^2 ≤ C * G.energy u) (u : I → ℝ) :
    (∑ i, w i * zeroExtend u (G.tail (selected i)))^2 ≤
      (2 * D * A * (∑ i, (w i)^2) + 2 * C * (∑ i, w i)^2) * G.energy u := by
  classical
  let dev (x : I) := u x - mean u (cell x)
  let mu (x : I) := mean u (cell x)
  let r (i : F) := zeroExtend dev (G.tail (selected i))
  let m (i : F) := zeroExtend mu (G.tail (selected i))
  have htail : ∑ i, w i * zeroExtend u (G.tail (selected i)) =
      (∑ i, w i * r i) + ∑ i, w i * m i := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases h : G.tail (selected i) <;> simp [r, m, h, dev, mu] <;> ring
  have hr : ∑ i, (r i)^2 ≤ D * A * G.energy u := by
    calc
      _ = ∑ e ∈ Finset.univ.image selected, (zeroExtend dev (G.tail e)) ^ 2 :=
        (Finset.sum_image (fun _ _ _ _ he => selected.injective he)).symm
      _ ≤ ∑ e : E, (zeroExtend dev (G.tail e)) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
      _ = ∑ x, G.outDegree x * (dev x)^2 := G.sum_tail_sq dev
      _ ≤ ∑ x, D * (dev x)^2 :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hdegree x) (sq_nonneg _)
      _ ≤ _ := by
        rw [← Finset.mul_sum, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hresidual u) hD
  have hs : (∑ i, w i * r i)^2 ≤ (∑ i, w i ^ 2) * (D * A * G.energy u) :=
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w r).trans
      (mul_le_mul_of_nonneg_left hr (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hf (i : F) : |m i| ≤ Real.sqrt (C * G.energy u) := by
    rw [← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    cases he : G.tail (selected i) with
    | inl x => simpa [m, mu, he] using hmean u (cell x)
    | inr t => simpa [m, he] using mul_nonneg hC (G.energy_nonneg u)
  have hm : (∑ i, w i * m i)^2 ≤ (∑ i, w i)^2 * (C * G.energy u) := by
    have hab : |∑ i, w i * m i| ≤ (∑ i, w i) * Real.sqrt (C * G.energy u) := by
      calc
        _ ≤ ∑ i, |w i * m i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i, w i * Real.sqrt (C * G.energy u) := by
          apply Finset.sum_le_sum
          intro i _
          rw [abs_mul, abs_of_nonneg (hw i)]
          exact mul_le_mul_of_nonneg_left (hf i) (hw i)
        _ = _ := by rw [Finset.sum_mul]
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hab 2
    simpa only [sq_abs, mul_pow, Real.sq_sqrt (mul_nonneg hC (G.energy_nonneg u))] using hsq
  rw [htail]
  have hadd := sq_drop_le_two_grounded (∑ i, w i * r i) (-(∑ i, w i * m i))
  rw [sub_neg_eq_add, neg_sq] at hadd
  refine hadd.trans ?_
  nlinarith only [hs, hm]

/-- The finite midpoint functional with constants separated into the
within-cell error term and the cell mean term. These are the inputs of
the verified factor-four path-mass theorem. -/
theorem selected_midpoint_dual_of_cells (selected : F ↪ E) (w : F → ℝ) (hw : ∀ i, 0 ≤ w i)
    (cell : I → Q) (mean : (I → ℝ) → Q → ℝ)
    (D A C : ℝ) (hD : 0 ≤ D) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hdegree : ∀ x, G.outDegree x ≤ D)
    (hresidual : ∀ u, ∑ x, (u x - mean u (cell x))^2 ≤ A * G.energy u)
    (hmean : ∀ u q, (mean u q)^2 ≤ C * G.energy u) (a : I ⊕ E → ℝ) :
    (∑ i, w i * a (.inr (selected i)))^2 ≤
      ((2 + 8 * D * A) * (∑ i, (w i)^2) + 8 * C * (∑ i, w i)^2) *
        G.subdivide.energy a := by
  let Ctail := 2 * D * A * (∑ i, w i ^ 2) + 2 * C * (∑ i, w i)^2
  have htail := G.selected_tail_dual_of_cells selected w hw cell mean D A C hD hA hC
    hdegree hresidual hmean
  have ht : 0 ≤ Ctail := by
    exact add_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      (mul_nonneg (by positivity) (sq_nonneg _))
  convert G.midpoint_dual_le_of_tail selected w Ctail ht htail a using 1
  dsimp [Ctail]
  ring

/-- The squared weighted mass on actual labelled midpoint paths, averaged
over uniform acyclic completions of the subdivided directed graph. -/
noncomputable def selectedMidpointMass (selected : F ↪ E) (w : F → ℝ) : ℝ := by
  classical
  let graph := G.subdivide.arrowGraph
  letI : DecidableEq (E ⊕ E) := Classical.decEq _
  letI : Finite graph.DirectedAssignment := Finite.of_injective
    (fun P : graph.DirectedAssignment => P.pair)
    (fun _ _ h => Retention.ArrowGraph.DirectedAssignment.ext_pair graph h)
  letI := Fintype.ofFinite {P : graph.DirectedAssignment // P.Acyclic graph}
  exact (∑ P : {P : graph.DirectedAssignment // P.Acyclic graph},
    ∑ z, (graph.terminalPathMass P.val P.property (fun i => .inr (selected i)) w z)^2) /
      Fintype.card {P : graph.DirectedAssignment // P.Acyclic graph}

/-- Apply the checked factor-four inequality to the selected labelled
midpoints using the retained-cell quadratic estimates. For unit weights,
the two terms are linear and quadratic in the actual number selected. -/
theorem selectedMidpointMass_le_of_cells (hs : G.ReachesSink) (hb : G.Balanced)
    (selected : F ↪ E) (w : F → ℝ) (hw : ∀ i, 0 ≤ w i)
    (cell : I → Q) (mean : (I → ℝ) → Q → ℝ)
    (D A C : ℝ) (hD : 0 ≤ D) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hdegree : ∀ x, G.outDegree x ≤ D)
    (hresidual : ∀ u, ∑ x, (u x - mean u (cell x))^2 ≤ A * G.energy u)
    (hmean : ∀ u q, (mean u q)^2 ≤ C * G.energy u) :
    G.selectedMidpointMass selected w ≤
      4 * ((2 + 8 * D * A) * (∑ i, (w i)^2) + 8 * C * (∑ i, w i)^2) := by
  let bound := (2 + 8 * D * A) * (∑ i, (w i)^2) + 8 * C * (∑ i, w i)^2
  have hbound : 0 ≤ bound := by
    exact add_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      (mul_nonneg (by positivity) (sq_nonneg _))
  simpa only [selectedMidpointMass, bound] using
    G.subdivided_midpoint_pathMass_le hs hb selected w bound hw
      (G.selected_midpoint_dual_of_cells selected w hw cell mean D A C hD hA hC hdegree hresidual hmean)
      hbound

end LorentzMirror.Moments.DirectedNetwork
