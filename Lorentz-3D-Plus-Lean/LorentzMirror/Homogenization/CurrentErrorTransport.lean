import LorentzMirror.Homogenization.PhysicalReportPolynomialError

open scoped Classical BigOperators Matrix

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments DirectedNetwork Function

variable {I J T U E F : Type*} [Fintype I] [Fintype J] [Fintype E] [Fintype F]
  [DecidableEq I] [DecidableEq J]

theorem currentReindex_mulVec (v : I ≃ J) (A : Matrix I I ℝ) (f : I → ℝ) :
    Matrix.reindex v v A *ᵥ (f ∘ v.symm) = (A *ᵥ f) ∘ v.symm := by
  funext x
  unfold Matrix.mulVec dotProduct
  apply Finset.sum_equiv v.symm (by simp)
  intro j _
  rfl

theorem heatTailPotential_reindex (G : DirectedNetwork I T E) (H : DirectedNetwork J U F)
    (v : I ≃ J) (h : ∀ t, Matrix.reindex v v (G.groundedHeat t) = H.groundedHeat t)
    (f : I → ℝ) (t : ℝ) :
    H.heatTailPotential (f ∘ v.symm) t = G.heatTailPotential f t ∘ v.symm := by
  funext x
  unfold heatTailPotential
  change (∫ r in Set.Ioi t, (H.groundedHeat r *ᵥ (f ∘ v.symm)) x) =
    ∫ r in Set.Ioi t, (G.groundedHeat r *ᵥ f) (v.symm x)
  congr 1
  funext r
  rw [← h, currentReindex_mulVec]
  rfl

theorem groundedPolynomialPotential_reindex (G : DirectedNetwork I T E) (H : DirectedNetwork J U F)
    (v : I ≃ J) (h : Matrix.reindex v v G.groundedMatrix = H.groundedMatrix)
    (f : I → ℝ) (N : ℕ) (coeff : ℕ → ℝ) (x : J) :
    (∑ k ∈ Finset.range N, coeff k * (H.groundedMatrix ^ k *ᵥ (f ∘ v.symm)) x) =
      ∑ k ∈ Finset.range N, coeff k * (G.groundedMatrix ^ k *ᵥ f) (v.symm x) := by
  apply Finset.sum_congr rfl
  intro k _
  have hp : Matrix.reindex v v (G.groundedMatrix ^ k) = H.groundedMatrix ^ k := by
    let A := Matrix.reindexAlgEquiv ℝ ℝ v
    change A (G.groundedMatrix ^ k) = H.groundedMatrix ^ k
    rw [map_pow]
    exact congrArg (· ^ k) h
  rw [← hp,currentReindex_mulVec]
  rfl

/-- The squared clipped current error is unchanged under a matched
relabeling of the actual signed graph, including ground endpoints. -/
theorem clippedCurrentError_reindex (G : DirectedNetwork I T E) (H : DirectedNetwork J U F)
    (v : I ≃ J) (g : T → U) (edge : E → F)
    (ht : ∀ e, H.tail (edge e) = (G.tail e).map v g)
    (hh : ∀ e, H.head (edge e) = (G.head e).map v g)
    (hA : Matrix.reindex v v G.groundedMatrix = H.groundedMatrix)
    (hheat : ∀ t, Matrix.reindex v v (G.groundedHeat t) = H.groundedHeat t)
    (f : I → ℝ) (N : ℕ) (coeff : ℕ → ℝ) (M : ℝ) (e : E) :
    (H.gradient (zeroExtend (H.heatTailPotential (f ∘ v.symm) 0)) (edge e) -
      clipIncidenceCurrent M (groundedPolynomialCurrent H N coeff (f ∘ v.symm) (edge e)))^2 =
    (G.gradient (zeroExtend (G.heatTailPotential f 0)) e -
      clipIncidenceCurrent M (groundedPolynomialCurrent G N coeff f e))^2 := by
  have hzero (u : I → ℝ) (x : I ⊕ T) :
      zeroExtend (u ∘ v.symm) (x.map v g) = zeroExtend u x := by cases x <;> simp
  have hgrad (u : I → ℝ) :
      H.gradient (zeroExtend (u ∘ v.symm)) (edge e) = G.gradient (zeroExtend u) e := by
    simp only [gradient,ht,hh,hzero]
  have hP : (fun x => ∑ k ∈ Finset.range N, coeff k *
      (H.groundedMatrix ^ k *ᵥ (f ∘ v.symm)) x) =
      (fun x => ∑ k ∈ Finset.range N, coeff k * (G.groundedMatrix ^ k *ᵥ f) x) ∘ v.symm :=
    funext (groundedPolynomialPotential_reindex G H v hA f N coeff)
  rw [heatTailPotential_reindex G H v hheat, hgrad]
  unfold groundedPolynomialCurrent
  rw [hP,hgrad]

end LorentzMirror.Homogenization
