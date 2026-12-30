import LorentzMirror.Homogenization.PhysicalFluxWeightedIncidence
import LorentzMirror.Homogenization.PhysicalFluxCoreHessianBudget

open MeasureTheory
open scoped Classical BigOperators ENNReal

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]

namespace RootedFluxPairing

variable {L M K h : ℝ} {rank : State d → ℕ} {z : RootedSignedSample b d}
variable (P : RootedFluxPairing (B := B) L M K h rank z)

/-- The true head-value Hessian error needs current square plus
coordinate fourth moments. At a terminal head the actual grounded
value vanishes, even for an arrow with a core departure. -/
theorem current_mul_displacementSq_le (J : State d → ℝ)
    (e : RootedFluxArrow (B := B) L M K h rank z) :
    ENNReal.ofReal (|P.edgeCurrent J e| *
      ‖vertexPosition (P.network.head e) - vertexPosition (P.network.tail e)‖^2) ≤
      (d : ℝ≥0∞) * ENNReal.ofReal ((P.edgeCurrent J e)^2) +
        ∑ i, ENNReal.ofReal (|P.displacement i e|^4) := by
  let j := P.edgeCurrent J e
  let a := vertexPosition (P.network.head e) - vertexPosition (P.network.tail e)
  have hD (i : Fin d) : a i = P.displacement i e := rfl
  have hf (i : Fin d) : |j| * (a i)^2 ≤ j^2 + |a i|^4 := by
    have he : |j|^2 = j^2 := sq_abs j
    have ht : |a i|^4 = ((a i)^2)^2 := calc
      _ = (|a i|^2)^2 := by ring
      _ = _ := congrArg (fun x : ℝ => x^2) (sq_abs (a i))
    rw [ht,← he]
    nlinarith only [sq_nonneg (|j| - (a i)^2), sq_nonneg |j|, sq_nonneg ((a i)^2)]
  change ENNReal.ofReal (|j| * ‖a‖^2) ≤ _
  rw [EuclideanSpace.real_norm_sq_eq,Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg]
  swap
  · intro i _
    positivity
  calc
    _ ≤ ∑ i, ENNReal.ofReal (j^2 + |a i|^4) :=
      Finset.sum_le_sum fun i _ => ENNReal.ofReal_le_ofReal (hf i)
    _ = _ := by
      simp_rw [ENNReal.ofReal_add (sq_nonneg j) (pow_nonneg (abs_nonneg _) _)]
      rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      simp only [hD]
      rfl

/-- Reindex the compact tested Hessian budget by actual departure
and arrival labels. Terminal-source current is transported from the
receiving core; the receiving term is zero at terminal heads. -/
theorem testedArrows_headCurrentFourth_le (W : Finset (Site d))
    (J : State d → RootedSignedSample b d → ℝ)
    (hanti : ∀ a a', rootedFluxDart (B := B) L M K h z (.inl a) →
      rootedInfiniteArrowEnd (B := B) L M K h z (.inl a) = .inl a' →
        J a (observePositiveSigns rank z) + J a' (observePositiveSigns rank z) = 0) :
    let j (a : State d) := J a (observePositiveSigns rank z)
    let T (a : PhysicalDart d) := (d : ℝ≥0∞) *
      departureCurrentSq (B := B) (L := L) (M := M) (K := K) (h := h) (rank := rank) J a z +
      ∑ i, ENNReal.ofReal (rootedInfiniteFluxSlotMoment (B := B) L M K h rank a i 4 z)
    let H (a : PhysicalDart d) := a.elim
      (fun t => (d : ℝ≥0∞) * ENNReal.ofReal ((j t)^2) +
        ∑ i, ENNReal.ofReal (rootedArrivalFluxSlotMoment (B := B) L M K h rank a i 4 z))
      (fun _ => 0)
    (∑ e ∈ P.network.testedArrows (fluxVertexWindow W), (P.inDart e).elim
        (fun _ => ENNReal.ofReal (|P.edgeCurrent j e| *
          ‖vertexPosition (P.network.head e) - vertexPosition (P.network.tail e)‖^2))
        (fun _ => 0)) ≤
      (∑ a ∈ fluxDartWindow W, T a) + ∑ a ∈ fluxDartWindow W, H a := by
  intro j T H
  apply P.testedArrows_weightedIncidence_le _ _ (mem_fluxDartWindow_of_vertex W)
  · intro e
    cases he : P.inDart e with
    | inr t => simp only [Sum.elim_inr,zero_le]
    | inl t =>
      simp only [Sum.elim_inl]
      refine (P.current_mul_displacementSq_le j e).trans_eq ?_
      dsimp only [T]
      rw [P.departureCurrentSq_at_tail J e]
      simp_rw [P.departureFluxSlotMoment_at_tail]
      rfl
  · intro e
    cases he : P.inDart e with
    | inr t => simp only [Sum.elim_inr,zero_le]
    | inl t =>
      simp only [Sum.elim_inl]
      refine (P.current_mul_displacementSq_le j e).trans_eq ?_
      dsimp only [H,Sum.elim_inl]
      rw [P.currentSq_at_receivingCore j hanti e t he]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [← he, rootedArrivalFluxSlotMoment_at_head P]

end RootedFluxPairing
end LorentzMirror.Homogenization
