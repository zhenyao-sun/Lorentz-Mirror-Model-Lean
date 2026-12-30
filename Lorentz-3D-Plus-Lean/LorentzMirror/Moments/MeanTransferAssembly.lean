import LorentzMirror.Moments.PhysicalCoreCharges
import LorentzMirror.Moments.PhysicalOldProjectedDual
import LorentzMirror.Moments.CellMeanRestriction

namespace LorentzMirror.Moments

open scoped BigOperators Classical
variable {A C R : Type*} [Fintype A] [Fintype C] [Fintype R]

/-- Sum multiplicities over the fibres of a finite projection. -/
noncomputable def pushCellMass (q : A → C) (mass : A → ℝ) (j : C) : ℝ :=
  ∑ x, if q x = j then mass x else 0

theorem pushCellMass_test (q : A → C) (mass : A → ℝ) (test : C → ℝ) :
    (∑ j, pushCellMass q mass j * test j) = ∑ x, mass x * test (q x) := by
  classical
  simp only [pushCellMass, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The three deterministic replacements used in (14). The first
cost tests each core value against its new cell mean, the second
uses the old projection routes, and the last changes the family
of complete lines at the destination. -/
theorem oldMean_threeStage_sq (cell : A → C) (old : C → R)
    (weight value : A → ℝ) (newMean : C → ℝ) (newAtOld oldMean : R → ℝ)
    {coreCost routeCost lineCost : ℝ}
    (hcore : (∑ x, weight x * (value x - newMean (cell x)))^2 ≤ coreCost)
    (hroute : (∑ i, pushCellMass cell weight i * (newMean i - newAtOld (old i)))^2 ≤ routeCost)
    (hline : (∑ j, (newAtOld j - oldMean j)^2) ≤ lineCost) :
    let mass := pushCellMass old (pushCellMass cell weight)
    ((∑ x, weight x * value x) - ∑ j, mass j * oldMean j)^2 ≤
      3 * (coreCost + routeCost + (∑ j, (mass j)^2) * lineCost) := by
  classical
  intro mass
  let A₁ := ∑ x, weight x * (value x - newMean (cell x))
  let A₂ := ∑ i, pushCellMass cell weight i * (newMean i - newAtOld (old i))
  let A₃ := ∑ j, mass j * (newAtOld j - oldMean j)
  have hsplit : (∑ x, weight x * value x) - ∑ j, mass j * oldMean j = A₁ + A₂ + A₃ := by
    simp only [A₁, A₂, A₃, mul_sub, Finset.sum_sub_distrib]
    rw [pushCellMass_test cell weight newMean, show (∑ j, mass j * newAtOld j) =
      ∑ i, pushCellMass cell weight i * newAtOld (old i) from
        pushCellMass_test old (pushCellMass cell weight) newAtOld]
    ring
  have h₃ : A₃^2 ≤ (∑ j, (mass j)^2) * lineCost :=
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ mass (fun j => newAtOld j - oldMean j)).trans
      (mul_le_mul_of_nonneg_left hline (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  rw [hsplit]
  change A₁^2 ≤ coreCost at hcore
  change A₂^2 ≤ routeCost at hroute
  nlinarith only [hcore, hroute, h₃, sq_nonneg (A₁-A₂), sq_nonneg (A₁-A₃), sq_nonneg (A₂-A₃)]

end LorentzMirror.Moments
