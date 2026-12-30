import LorentzMirror.Escape.Retention.HierarchyMass
import LorentzMirror.Escape.Retention.CurrentEnergy

namespace LorentzMirror.Retention

open scoped Classical BigOperators

/-- A finite edge system at a given hierarchy level. -/
structure CurrentLevel where
  Vertex : Type
  Edge : Type
  finiteVertex : Fintype Vertex
  finiteEdge : Fintype Edge
  tail : Edge → Vertex
  head : Edge → Vertex

namespace CurrentLevel

instance (L : CurrentLevel) : Fintype L.Vertex := L.finiteVertex
instance (L : CurrentLevel) : Fintype L.Edge := L.finiteEdge

noncomputable abbrev divergence (L : CurrentLevel) (J : L.Edge → ℝ) :=
  currentDivergence L.tail L.head J

noncomputable def energy (L : CurrentLevel) (J : L.Edge → ℝ) : ℝ :=
  ∑ e, (J e)^2

private theorem divergence_scale (L : CurrentLevel) (J : L.Edge → ℝ) (r : ℝ) (x : L.Vertex) :
    L.divergence (fun e => r * J e) x = r * L.divergence J x := by
  simp only [divergence,currentDivergence,mul_sub,Finset.mul_sum,mul_ite,mul_zero]

private theorem refineWeights_sum {P C : Type*} [Fintype C] {I : Type*} [Fintype I]
    (parent : C → P) [Fintype P] (m : I → P → ℝ) (c : C) :
    refineWeights parent (fun p => ∑ i, m i p) c = ∑ i, refineWeights parent (m i) c := by
  simp [refineWeights,div_eq_mul_inv,Finset.sum_mul]

/-- A single parent edge is realized by a fine current carrying its
positive and negative masses to the uniform retained child distributions.
The collection has a simultaneous overlap and squared-norm bound. -/
structure Refinement (L M : CurrentLevel) (parent : M.Vertex → L.Vertex)
    (overlap : ℕ) (cost : ℝ) where
  transfer : L.Edge → M.Edge → ℝ
  transfersDivergence : ∀ e x,
    M.divergence (transfer e) x =
      refineWeights parent (fun p => (if L.tail e = p then (1 : ℝ) else 0) -
        (if L.head e = p then 1 else 0)) x
  energyBound : ∀ e, M.energy (transfer e) ≤ cost
  overlapBound : ∀ f, (Finset.univ.filter fun e => transfer e f ≠ 0).card ≤ overlap

namespace Refinement

/-- Local transfers supported on their two parents have overlap at
most the incidence degree of the parent graph. A fine edge can be
charged to the parent of either endpoint. -/
def of_local (L M : CurrentLevel) (parent : M.Vertex → L.Vertex)
    (degree : ℕ) (cost : ℝ) (transfer : L.Edge → M.Edge → ℝ)
    (hdiv : ∀ e x, M.divergence (transfer e) x =
      refineWeights parent (fun p => (if L.tail e = p then (1 : ℝ) else 0) -
        (if L.head e = p then 1 else 0)) x)
    (hE : ∀ e, M.energy (transfer e) ≤ cost)
    (hloc : ∀ e f, transfer e f ≠ 0 →
      parent (M.tail f) = L.tail e ∨ parent (M.tail f) = L.head e)
    (hdeg : ∀ x, (Finset.univ.filter fun e => x = L.tail e ∨ x = L.head e).card ≤ degree) :
    Refinement L M parent degree cost where
  transfer := transfer
  transfersDivergence := hdiv
  energyBound := hE
  overlapBound f := by
    refine (Finset.card_le_card ?_).trans (hdeg (parent (M.tail f)))
    intro e he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hloc e f (Finset.mem_filter.mp he).2⟩

variable {L M : CurrentLevel} {parent : M.Vertex → L.Vertex} {overlap : ℕ} {cost : ℝ}
  (R : Refinement L M parent overlap cost)

/-- Simultaneous refinement by superposing the individual parent-edge
transfers, weighted by their signed currents. -/
noncomputable def apply (J : L.Edge → ℝ) (f : M.Edge) : ℝ :=
  ∑ e, J e * R.transfer e f

theorem divergence_apply (J : L.Edge → ℝ) (x : M.Vertex) :
    M.divergence (R.apply J) x = refineWeights parent (L.divergence J) x := by
  change currentDivergence M.tail M.head (fun f => ∑ e, J e * R.transfer e f) x = _
  rw [currentDivergence_sum]
  have hscale (e : L.Edge) :
      currentDivergence M.tail M.head (fun f => J e * R.transfer e f) x =
        J e * refineWeights parent (fun p => (if L.tail e = p then (1 : ℝ) else 0) -
          (if L.head e = p then 1 else 0)) x :=
    (divergence_scale M (R.transfer e) (J e) x).trans (congrArg (J e * ·) (R.transfersDivergence e x))
  rw [Finset.sum_congr rfl (fun e _ => hscale e)]
  simp only [hscale,refineWeights,div_eq_mul_inv, ← mul_assoc,mul_sub,mul_ite,mul_one,mul_zero,
    Finset.sum_sub_distrib,Finset.sum_mul,currentDivergence,divergence]
  simp only [sub_mul,Finset.sum_sub_distrib,Finset.sum_mul]

/-- A uniform local energy bound and bounded overlap give the contraction
of the squared norm of the whole fine current. -/
theorem energy_apply (J : L.Edge → ℝ) :
    M.energy (R.apply J) ≤ ((overlap : ℝ) * cost) * L.energy J := by
  unfold energy apply
  have hO (f : M.Edge) :
      (Finset.univ.filter fun e => J e * R.transfer e f ≠ 0).card ≤ overlap :=
    (Finset.card_le_card (by
      intro e he
      have hp := (Finset.mem_filter.mp he).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun h => hp (by simp [h])⟩)).trans
      (R.overlapBound f)
  refine (current_superposition_energy (fun e f => J e * R.transfer e f) overlap hO).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  simp only [mul_pow, ← Finset.mul_sum, mul_comm cost]
  apply mul_le_mul_of_nonneg_left (R.energyBound e) (sq_nonneg _)

/-- Lower an entire retained current through successive levels. -/
noncomputable def down {levels : ℕ → CurrentLevel}
    {p : ∀ k, (levels (k+1)).Vertex → (levels k).Vertex}
    {K : ℕ → ℕ} {A : ℕ → ℝ}
    (refine : ∀ k, Refinement (levels k) (levels (k+1)) (p k) (K k) (A k))
    (initial : (levels 0).Edge → ℝ) : (k : ℕ) → (levels k).Edge → ℝ
  | 0 => initial
  | k+1 => (refine k).apply (down refine initial k)

theorem divergence_down {levels : ℕ → CurrentLevel}
    {p : ∀ k, (levels (k+1)).Vertex → (levels k).Vertex}
    {K : ℕ → ℕ} {A : ℕ → ℝ}
    (refine : ∀ k, Refinement (levels k) (levels (k+1)) (p k) (K k) (A k))
    (initial : (levels 0).Edge → ℝ) (k : ℕ) :
    (levels k).divergence (down refine initial k) =
        descendantWeights (L := fun j => (levels j).Vertex) p ((levels 0).divergence initial) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext x
    rw [down, (refine k).divergence_apply, descendantWeights, ih]

theorem energy_down {levels : ℕ → CurrentLevel}
    {p : ∀ k, (levels (k+1)).Vertex → (levels k).Vertex}
    {K : ℕ → ℕ} {A : ℕ → ℝ} (η : ℝ) (hη : 0 ≤ η)
    (refine : ∀ k, Refinement (levels k) (levels (k+1)) (p k) (K k) (A k))
    (hcontract : ∀ k, (K k : ℝ) * A k ≤ η)
    (initial : (levels 0).Edge → ℝ) (k : ℕ) :
    (levels k).energy (down refine initial k) ≤ η^k * (levels 0).energy initial := by
  induction k with
  | zero => simp [down]
  | succ k ih =>
    rw [down]
    calc
      _ ≤ ((K k : ℝ)*A k) * (levels k).energy (down refine initial k) :=
        (refine k).energy_apply _
      _ ≤ η * (levels k).energy (down refine initial k) :=
        mul_le_mul_of_nonneg_right (hcontract k) (Finset.sum_nonneg fun e _ => sq_nonneg _)
      _ ≤ η * (η^k * (levels 0).energy initial) := mul_le_mul_of_nonneg_left ih hη
      _ = _ := by rw [pow_succ']; ring

end Refinement
end CurrentLevel

end LorentzMirror.Retention
