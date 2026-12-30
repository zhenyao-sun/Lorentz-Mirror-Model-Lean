import LorentzMirror.Moments.TraversalOccupation

namespace LorentzMirror.Moments

open DirectedNetwork
open scoped Classical BigOperators

noncomputable section

variable {Ω : Type*} [Fintype Ω] {I T E : Ω → Type*}
    [∀ ω, Fintype (I ω)] [∀ ω, Fintype (E ω)]

/-- One direction of the endpoint bound, with the terminal source,
duration, and edge costs kept on the same environment law. -/
def annealedCenteredBudget (G : ∀ ω, DirectedNetwork (I ω) (T ω) (E ω))
    (a : ∀ ω, E ω → ℝ) (y : ∀ ω, I ω → ℝ) (n : ℕ) (m : Ω → ℝ) : ℝ :=
  (2 : ℝ)^((41/20 : ℝ)-1) *
    ((∑ ω, m ω * ∑ e : (G ω).sourceArrows, |(G ω).outgoingCenter (a ω) (y ω) e.val|^(41/20 : ℝ)) +
      traversalConstant *
        ((∑ ω, m ω * ∑ p : (G ω).SourceTape n,
            (G ω).sourceTapeWeight p * ((G ω).sourceContinuationLength p : ℝ)^2)^(1/40 : ℝ) *
         (∑ ω, m ω * ∑ e, |(G ω).outgoingCenter (a ω) (y ω) e|^(82/39 : ℝ))^(39/40 : ℝ)))

theorem annealed_centeredSum_le (G : ∀ ω, DirectedNetwork (I ω) (T ω) (E ω))
    (hs : ∀ ω, (G ω).ReachesSink) (hb : ∀ ω, (G ω).Balanced)
    (a : ∀ ω, E ω → ℝ) (y : ∀ ω, I ω → ℝ) (n : ℕ) (m : Ω → ℝ)
    (hm : ∀ ω, 0 ≤ m ω) :
    (∑ ω, m ω * ∑ p : (G ω).CompleteSourceTape n,
      (G ω).sourceTapeWeight p.val * (G ω).completedCenteredPower (41/20) (a ω) (y ω) p.val) ≤
      annealedCenteredBudget G a y n m := by
  have hwalk := annealed_sourceContinuation_traversal G hs a y n m hm
  simp only [Fintype.sum_sigma, mul_assoc, ← Finset.mul_sum] at hwalk
  have hocc :
      (∑ ω, m ω * ∑ p : (G ω).SourceTape n, (G ω).sourceTapeWeight p *
        ∑ j : Fin ((G ω).sourceContinuationLength p),
          |(G ω).sourceContinuation (a ω) (y ω) p (j+1) -
            (G ω).sourceContinuation (a ω) (y ω) p j|^(82/39 : ℝ)) ≤
        ∑ ω, m ω * ∑ e, |(G ω).outgoingCenter (a ω) (y ω) e|^(82/39 : ℝ) :=
    Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
      ((G ω).sourceTape_liveIncrementMoment_le (hs ω) (hb ω) (a ω) (y ω)
        (82/39) (by norm_num) n) (hm ω)
  have hnonneg :
      0 ≤ ∑ ω, m ω * ∑ p : (G ω).SourceTape n, (G ω).sourceTapeWeight p *
        ∑ j : Fin ((G ω).sourceContinuationLength p),
          |(G ω).sourceContinuation (a ω) (y ω) p (j+1) -
            (G ω).sourceContinuation (a ω) (y ω) p j|^(82/39 : ℝ) :=
    Finset.sum_nonneg fun ω _ => mul_nonneg (hm ω)
      (Finset.sum_nonneg fun p _ => mul_nonneg
        (ChoiceTape.weight_nonneg _ _ ((G ω).outgoingChoiceWeight_nonneg (hs ω)) n _ _)
        (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _))
  unfold annealedCenteredBudget
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hwalk.trans ?_))
    (by positivity))
  · rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro ω _
    simp only [mul_left_comm ((2 : ℝ)^((41/20 : ℝ)-1)) (m ω), ← mul_add]
    exact mul_le_mul_of_nonneg_left ((G ω).completedCenteredPower_sum_le (hs ω) (a ω) (y ω)
      (41/20) (by norm_num) n) (hm ω)
  · apply mul_le_mul_of_nonneg_left _ (by unfold traversalConstant; positivity)
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (Finset.sum_nonneg fun ω _ =>
      mul_nonneg (hm ω) (Finset.sum_nonneg fun p _ => mul_nonneg
        (ChoiceTape.weight_nonneg _ _ ((G ω).outgoingChoiceWeight_nonneg (hs ω)) n _ _) (sq_nonneg _))) _)
    exact Real.rpow_le_rpow hnonneg hocc (by norm_num)

/-- Actual completed terminal endpoint powers in both time directions,
before inserting the geometric duration and edge-moment bounds. -/
theorem annealed_completedEndpointMoment_le
    (G : ∀ ω, DirectedNetwork (I ω) (T ω) (E ω))
    (hg : ∀ ω, (G ω).ReachesGround) (hb : ∀ ω, (G ω).Balanced)
    (coord : ∀ ω, I ω ⊕ T ω → ℝ) (y : ∀ ω, I ω → ℝ)
    (hy : ∀ ω, (G ω).grounded (y ω) = (G ω).incidence ((G ω).gradient (coord ω)))
    (n : ℕ) (m : Ω → ℝ) (hm : ∀ ω, 0 ≤ m ω) :
    let a := fun ω => (G ω).gradient (coord ω)
    (∑ ω, m ω * ∑ p : (G ω).CompleteSourceTape n,
      (G ω).sourceTapeWeight p.val * (G ω).completedEndpointPower (41/20) (coord ω) p.val) ≤
      (annealedCenteredBudget G a y n m +
        annealedCenteredBudget (fun ω => (G ω).reverseNetwork) a y n m) / 2 := by
  intro a
  have hfor := annealed_centeredSum_le G (fun ω => (G ω).reachesSink_of_balanced (hb ω) (hg ω))
    hb a y n m hm
  have hrev := annealed_centeredSum_le (fun ω => (G ω).reverseNetwork)
    (fun ω => (G ω).incomingWalk_reachesSink (hb ω) (hg ω))
    (fun ω => (G ω).reverseNetwork_balanced (hb ω)) a y n m hm
  refine le_trans ?_ (div_le_div_of_nonneg_right (add_le_add hfor hrev) (by norm_num))
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  simp only [← mul_add, mul_div_assoc]
  apply Finset.sum_le_sum
  intro ω _
  exact mul_le_mul_of_nonneg_left
    ((G ω).completedEndpointMoment_le_centered (hb ω) (coord ω) (y ω) (hy ω)
      (41/20) (by norm_num) n) (hm ω)

/-- Substitution of the normalized duration and edge costs gives the
exact cut-rate exponent in the finite stopped-walk estimate. -/
theorem annealedCenteredBudget_le_rate (G : ∀ ω, DirectedNetwork (I ω) (T ω) (E ω))
    (hs : ∀ ω, (G ω).ReachesSink)
    (a : ∀ ω, E ω → ℝ) (y : ∀ ω, I ω → ℝ) (n : ℕ) (m : Ω → ℝ) (hm : ∀ ω, 0 ≤ m ω)
    {C₀ C₁ C₂ rate : ℝ} (hr : 0 < rate) (hr₁ : rate ≤ 1)
    (h₀ : (∑ ω, m ω * ∑ e : (G ω).sourceArrows,
      |(G ω).outgoingCenter (a ω) (y ω) e.val|^(41/20 : ℝ)) ≤ C₀)
    (h₁ : (∑ ω, m ω * ∑ p : (G ω).SourceTape n,
        (G ω).sourceTapeWeight p * ((G ω).sourceContinuationLength p : ℝ)^2) ≤ C₁/rate)
    (h₂ : (∑ ω, m ω * ∑ e, |(G ω).outgoingCenter (a ω) (y ω) e|^(82/39 : ℝ)) ≤ C₂) :
    annealedCenteredBudget G a y n m ≤
      ((2 : ℝ)^((41/20 : ℝ)-1) *
        (C₀ + traversalConstant * C₁^(1/40 : ℝ) * C₂^(39/40 : ℝ))) *
        rate^(-(1/40) : ℝ) := by
  have h₀pos : 0 ≤ C₀ := le_trans (Finset.sum_nonneg fun ω _ => mul_nonneg (hm ω)
    (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)) h₀
  have h₁pos : 0 ≤ ∑ ω, m ω * ∑ p : (G ω).SourceTape n,
      (G ω).sourceTapeWeight p * ((G ω).sourceContinuationLength p : ℝ)^2 :=
    Finset.sum_nonneg fun ω _ => mul_nonneg (hm ω) (Finset.sum_nonneg fun p _ =>
      mul_nonneg (ChoiceTape.weight_nonneg _ _ ((G ω).outgoingChoiceWeight_nonneg (hs ω)) n _ _)
        (sq_nonneg _))
  have hC₁ : 0 ≤ C₁ := by
    simpa only [zero_mul] using (le_div_iff₀ hr).mp (h₁pos.trans h₁)
  have h₂pos : 0 ≤ ∑ ω, m ω * ∑ e, |(G ω).outgoingCenter (a ω) (y ω) e|^(82/39 : ℝ) :=
    Finset.sum_nonneg fun ω _ => mul_nonneg (hm ω)
      (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
  have hrate : 1 ≤ rate^(-(1/40) : ℝ) := by
    simpa only [Real.one_rpow] using
      Real.rpow_le_rpow_of_nonpos hr hr₁ (show (-(1/40) : ℝ) ≤ 0 by norm_num)
  have hbound := add_le_add
    (h₀.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hrate h₀pos))
    (mul_le_mul_of_nonneg_left
      (mul_le_mul (Real.rpow_le_rpow h₁pos h₁ (show (0 : ℝ) ≤ 1/40 by norm_num))
        (Real.rpow_le_rpow h₂pos h₂ (show (0 : ℝ) ≤ 39/40 by norm_num))
        (Real.rpow_nonneg h₂pos _) (Real.rpow_nonneg (div_nonneg hC₁ hr.le) _))
      (show 0 ≤ traversalConstant by unfold traversalConstant; positivity))
  unfold annealedCenteredBudget
  refine (mul_le_mul_of_nonneg_left hbound (by positivity)).trans_eq ?_
  rw [Real.div_rpow hC₁ hr.le, Real.rpow_neg hr.le]
  ring

private theorem endpointPower_le_one_add_edgePower (x : ℝ) :
    |x|^(41/20 : ℝ) ≤ 1 + |x|^(82/39 : ℝ) := by
  by_cases h : |x| ≤ 1
  · exact (Real.rpow_le_rpow (abs_nonneg _) h (by norm_num)).trans
      (by rw [Real.one_rpow]; exact le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _))
  · exact (Real.rpow_le_rpow_of_exponent_le (le_of_lt (lt_of_not_ge h)) (by norm_num)).trans
      (le_add_of_nonneg_left zero_le_one)

/-- The edge moment also controls the exceptional first arrow in the
completed-walk estimate, with one extra unit per arrow. -/
theorem annealed_sourcePower_le_edgeCount_add_power (G : ∀ ω, DirectedNetwork (I ω) (T ω) (E ω))
    (a : ∀ ω, E ω → ℝ) (y : ∀ ω, I ω → ℝ) (m : Ω → ℝ) (hm : ∀ ω, 0 ≤ m ω) :
    (∑ ω, m ω * ∑ e : (G ω).sourceArrows,
      |(G ω).outgoingCenter (a ω) (y ω) e.val|^(41/20 : ℝ)) ≤
      (∑ ω, m ω * Fintype.card (E ω)) +
        ∑ ω, m ω * ∑ e, |(G ω).outgoingCenter (a ω) (y ω) e|^(82/39 : ℝ) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro ω _
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hm ω)
  let c (e : E ω) := (G ω).outgoingCenter (a ω) (y ω) e
  change (∑ e : (G ω).sourceArrows, |c e.val|^(41/20 : ℝ)) ≤ _
  calc
    _ = ∑ e ∈ (G ω).sourceArrows, |c e|^(41/20 : ℝ) :=
      Finset.sum_coe_sort (G ω).sourceArrows (fun e => |c e|^(41/20 : ℝ))
    _ ≤ ∑ e ∈ (G ω).sourceArrows, (1 + |c e|^(82/39 : ℝ)) :=
      Finset.sum_le_sum fun e _ => endpointPower_le_one_add_edgePower (c e)
    _ ≤ ∑ e : E ω, (1 + |c e|^(82/39 : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun e _ _ =>
        add_nonneg zero_le_one (Real.rpow_nonneg (abs_nonneg _) _)
    _ = _ := by simp [Finset.sum_add_distrib,c]

/-- A uniform bound on the arrow count, the killed duration second
moment, and the (82/39) edge moment suffices for each direction. -/
theorem annealedCenteredBudget_le_rate_of_edgeBudget
    (G : ∀ ω, DirectedNetwork (I ω) (T ω) (E ω)) (hs : ∀ ω, (G ω).ReachesSink)
    (a : ∀ ω, E ω → ℝ) (y : ∀ ω, I ω → ℝ) (n : ℕ) (m : Ω → ℝ) (hm : ∀ ω, 0 ≤ m ω)
    {K C₁ C₂ rate : ℝ} (hr : 0 < rate) (hr₁ : rate ≤ 1)
    (hcount : (∑ ω, m ω * Fintype.card (E ω)) ≤ K)
    (hduration : (∑ ω, m ω * ∑ p : (G ω).SourceTape n,
      (G ω).sourceTapeWeight p * ((G ω).sourceContinuationLength p : ℝ)^2) ≤ C₁/rate)
    (hedge : (∑ ω, m ω * ∑ e, |(G ω).outgoingCenter (a ω) (y ω) e|^(82/39 : ℝ)) ≤ C₂) :
    annealedCenteredBudget G a y n m ≤
      ((2 : ℝ)^((41/20 : ℝ)-1) *
        ((K + C₂) + traversalConstant * C₁^(1/40 : ℝ) * C₂^(39/40 : ℝ))) *
      rate^(-(1/40) : ℝ) :=
  annealedCenteredBudget_le_rate G hs a y n m hm hr hr₁
    ((annealed_sourcePower_le_edgeCount_add_power G a y m hm).trans (add_le_add hcount hedge))
    hduration hedge

end
end LorentzMirror.Moments
