import LorentzMirror.Escape.RootLate.RootFlightTape

open scoped BigOperators Classical

namespace LorentzMirror.Escape.RootLate

open Retention

variable {d : ℕ} {ι : Type*}

/-- Weight of a prescribed first transverse departure after k live
straight decisions. It retains the entire unnormalized prefix. -/
noncomputable def turnWordMass (L : ExteriorLinks ι d) (s : ι × Port d)
    (p : ℝ) (k : ℕ) (b : Port d) : ℝ :=
  match straightArrival L s k with
  | none => 0
  | some a =>
    if b = a.2.opposite then 0 else straightFlightMass L s p k * freshScatter p a.2 b

theorem turnWordMass_nonneg (L : ExteriorLinks ι d) (s : ι × Port d)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) (k : ℕ) (b : Port d) :
    0 ≤ turnWordMass L s p k b := by
  unfold turnWordMass
  split
  · exact le_rfl
  · split
    · exact le_rfl
    · exact mul_nonneg (straightFlightMass_bounds L s hp k).1 (freshScatter_nonneg hp _ _)

theorem firstTurnMass_scatter (L : ExteriorLinks ι d) (s : ι × Port d)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) (k : ℕ) :
    (∑ b, turnWordMass L s p k b) = firstTurnMass L s p k := by
  unfold turnWordMass firstTurnMass
  cases he : straightArrival L s k with
  | none => simp
  | some a =>
    let A : Port d → Set (Matching d) := fun b => {m | m a.2 = b}
    have hA : (⋃ b ∈ Finset.univ.erase a.2.opposite, A b) =
        {m : Matching d | m a.2 ≠ a.2.opposite} := by
      ext m
      simp [A]
    have hdisj : ((Finset.univ.erase a.2.opposite : Finset (Port d)) : Set (Port d)).PairwiseDisjoint A := by
      intro b _ c _ hbc
      change Disjoint (A b) (A c)
      rw [Set.disjoint_left]
      intro m hb hc
      exact hbc (hb.symm.trans hc)
    have he' := MeasureTheory.measure_biUnion_finset (μ := siteLaw d p)
      hdisj (fun b _ => show MeasurableSet (A b) from MeasurableSet.of_discrete)
    rw [hA] at he'
    change (∑ b, if b = a.2.opposite then 0 else straightFlightMass L s p k * freshScatter p a.2 b) =
      straightFlightMass L s p k * freshTurn p a.2
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a.2.opposite)]
    simp only [ite_true,add_zero]
    rw [Finset.sum_congr rfl (g := fun b => straightFlightMass L s p k * freshScatter p a.2 b)
      (fun b hb => by rw [ite_eq_right (Finset.ne_of_mem_erase hb)]),← Finset.mul_sum]
    congr 1
    simp_rw [freshScatter_eq_siteLaw hp]
    rw [← ENNReal.toReal_sum (fun _ _ => MeasureTheory.measure_ne_top _ _)]
    exact congrArg ENNReal.toReal he'.symm

/-- A first turn and a live further straight step consume disjoint
parts of the live straight mass. A killed straight step consumes the
remainder. -/
theorem turnWordMass_step (L : ExteriorLinks ι d) (s : ι × Port d)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) (k : ℕ) :
    (∑ b, turnWordMass L s p k b) + straightFlightMass L s p (k+1) ≤
      straightFlightMass L s p k := by
  let W := straightFlightMass L s p k
  have hw : 0 ≤ W := (straightFlightMass_bounds L s hp k).1
  cases he : straightArrival L s k with
  | none => simpa [turnWordMass,straightFlightMass,he] using hw
  | some a =>
    have hstraight : straightFlightMass L s p (k+1) ≤ W*freshScatter p a.2 a.2.opposite := by
      cases hh : straightArrival L s (k+1) <;>
        simp [straightFlightMass,he,hh,W,mul_nonneg hw (freshScatter_nonneg hp _ _)]
    calc
      _ ≤ (∑ b, turnWordMass L s p k b) + W*freshScatter p a.2 a.2.opposite :=
        add_le_add_right hstraight _
      _ = (∑ b, W*freshScatter p a.2 b) := by
        conv_rhs => rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a.2.opposite)]
        have hs : ∑ b, turnWordMass L s p k b =
            ∑ b ∈ Finset.univ.erase a.2.opposite, W*freshScatter p a.2 b := by
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a.2.opposite)]
          simp only [turnWordMass,he,ite_true,add_zero]
          apply Finset.sum_congr rfl
          intro b hb
          change (if b = a.2.opposite then 0 else W*freshScatter p a.2 b) = _
          rw [ite_eq_right (Finset.ne_of_mem_erase hb)]
        rw [hs]
      _ = W := by rw [← Finset.mul_sum,freshScatter_row_sum,mul_one]

theorem turnWordMass_sum (L : ExteriorLinks ι d) (s : ι × Port d)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) (N : ℕ) :
    (∑ k ∈ Finset.range N, ∑ b, turnWordMass L s p k b) ≤ 1 := by
  have hh (N : ℕ) :
      (∑ k ∈ Finset.range N, ∑ b, turnWordMass L s p k b) +
        straightFlightMass L s p N ≤ 1 := by
    induction N with
    | zero => simp [straightFlightMass]
    | succ n ih =>
      rw [Finset.sum_range_succ,add_assoc]
      exact (add_le_add_right (turnWordMass_step L s hp n) _).trans ih
  exact (le_add_of_nonneg_right (straightFlightMass_bounds L s hp N).1).trans (hh N)

end LorentzMirror.Escape.RootLate
