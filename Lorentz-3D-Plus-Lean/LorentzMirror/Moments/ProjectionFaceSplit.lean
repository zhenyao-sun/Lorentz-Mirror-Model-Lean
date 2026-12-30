import LorentzMirror.Moments.GroundedProjectionRouting

namespace LorentzMirror.Moments

open LorentzMirror.Retention LorentzMirror.Retention.CurrentLevel
open scoped BigOperators Classical

/-- In the common comparison graph, all links between exterior
vertices have zero energy. The remaining charge splits into real
interior drops and one squared real value per boundary edge,
independently of the orientation chosen by the finite graph. -/
theorem projectionGround_energy_split {d : ℕ} (b top : ℕ) (roots real : Finset (Site d))
    (U : real → ℝ) :
    let M := tileCurrentLevel (projectionGroundSites b top roots real)
    let x := fun e : M.Edge => (M.tail e).val
    let y := fun e : M.Edge => (M.head e).val
    let v := projectionZeroExtend U
    (∑ e : M.Edge, (v (x e) - v (y e))^2) =
      (∑ e : M.Edge, if x e ∈ real ∧ y e ∈ real then (v (x e) - v (y e))^2 else 0) +
      (∑ e : M.Edge, if x e ∈ real ∧ y e ∉ real then (v (x e))^2 else 0) +
      (∑ e : M.Edge, if x e ∉ real ∧ y e ∈ real then (v (y e))^2 else 0) := by
  classical
  intro M x y v
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hx : x e ∈ real <;> by_cases hy : y e ∈ real <;>
    simp [hx, hy, v, projectionZeroExtend]

end LorentzMirror.Moments
