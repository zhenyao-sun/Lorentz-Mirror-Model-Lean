import LorentzMirror.Moments.FiniteGroundingBudget
import LorentzMirror.Moments.BadTopFallback

namespace LorentzMirror.Moments
open MeasureTheory
open scoped BigOperators Classical unitInterval

/-- The exceptional-event coefficient is a deterministic polynomial of the
physical box volume, uniform in marks, cut configuration, and orientation. -/
theorem physicalGrounding_size_bound {d : ℕ} (V : CutVolume d) (ω : Environment d)
    (core : Finset (Site d)) :
    ((Fintype.card (V.Interior ω core) : ℝ) *
      (Fintype.card (V.Interior ω core) + Fintype.card V.Terminal : ℝ))^2 ≤
      ((V.sites.card : ℝ) * ((V.sites.card : ℝ) * (1 + 2 * d)))^2 := by
  have hI : Fintype.card (V.Interior ω core) ≤ V.sites.card := by
    simpa only [Fintype.card_coe] using
      Fintype.card_le_of_injective (fun x : V.Interior ω core => x.val) Subtype.val_injective
  have hT : Fintype.card V.Terminal ≤ V.sites.card * (d * 2) := by
    have hp : Fintype.card V.PortAt = V.sites.card * (d * 2) := by simp [Port]
    rw [← hp]
    exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have hi : (Fintype.card (V.Interior ω core) : ℝ) ≤ V.sites.card := by exact_mod_cast hI
  have ht : (Fintype.card V.Terminal : ℝ) ≤ V.sites.card * ((d : ℝ) * 2) := by exact_mod_cast hT
  apply pow_le_pow_left₀ (by positivity)
  refine mul_le_mul hi ((add_le_add hi ht).trans_eq ?_) (by positivity) (by positivity)
  ring

/-- Average the grounded all-ones quadratic form on the full original cut law
when the old-cell comparison holds on a specified event. The polynomial
finite-network bound pays for its complement. -/
theorem integral_grounded_ones_cutLaw_exceptional_le {d : ℕ} {F E : Type*}
    [Fintype F] [Fintype E]
    (sites : Finset (Site d)) (rate : I) (hr : 0 < (rate : ℝ))
    (bond : F → internalBonds sites) (hinj : Function.Injective bond)
    (fixed : F → ℝ) (r : F → E → ℝ) (K R : ℝ) (hK : 0 ≤ K)
    (hR : ∀ i, ∑ e, (r i e)^2 ≤ R)
    (ω : Environment d) (core : CutSample sites → Finset (Site d))
    (O : ∀ cut, (sampleVolume sites cut).Orientation ω (core cut))
    (ground : ∀ cut, ((sampleVolume sites cut).directed ω (core cut) (O cut)).ReachesGround)
    (good : Set (CutSample sites))
    (oldMean : ∀ cut, ((sampleVolume sites cut).Interior ω (core cut) → ℝ) → F → ℝ)
    (actual : CutSample sites → F → ℝ)
    (hle : ∀ cut ∈ good, ∀ i, actual cut i ≤ fixed i)
    (hmean : ∀ cut ∈ good, ∀ u, (∀ x, 0 ≤ u x) → ∀ i, 0 ≤ oldMean cut u i)
    (transfer : CutSample sites → ℝ) (hcost : ∀ cut, 0 ≤ transfer cut)
    (htransfer : ∀ cut ∈ good, ∀ u, ((∑ x, u x) - ∑ i, actual cut i * oldMean cut u i)^2 ≤
      transfer cut * ((sampleVolume sites cut).directed ω (core cut) (O cut)).energy u)
    (hbudget : ∀ cut ∈ good, ∀ u, (∑ i, fixed i * oldMean cut u i)^2 ≤
      groundingBudget rate fixed r (fun i => cut (bond i)) K *
        ((sampleVolume sites cut).directed ω (core cut) (O cut)).energy u)
    :
    let N := ((sites.card : ℝ) * ((sites.card : ℝ) * (1 + 2 * d)))^2
    let solution := fun cut => (((sampleVolume sites cut).directed ω (core cut) (O cut)).grounded_existsUnique
      (ground cut) (fun _ => 1)).exists.choose
    (∫ cut, ∑ x, solution cut x ∂cutLaw sites rate) ≤
      2 * ((∫ cut, transfer cut ∂cutLaw sites rate) +
        (8 * max R 0 + 2 * K) * (∑ i, (fixed i)^2) / rate) +
        N * (cutLaw sites rate).real (goodᶜ) := by
  intro N solution
  let pay (cut : CutSample sites) := groundingBudget rate fixed r (fun i => cut (bond i)) K
  have hpay (cut) : 0 ≤ pay cut := by
    dsimp [pay, groundingBudget]
    positivity
  have hpoint (cut : CutSample sites) : (∑ x, solution cut x) ≤
      2 * (transfer cut + pay cut) + goodᶜ.indicator (fun _ => N) cut := by
    let G := (sampleVolume sites cut).directed ω (core cut) (O cut)
    have hsol : G.grounded (solution cut) = fun _ => 1 :=
      (G.grounded_existsUnique (ground cut) (fun _ => 1)).exists.choose_spec
    by_cases h : cut ∈ good
    · simpa [Set.indicator_of_notMem (show cut ∉ goodᶜ by simpa using h)] using
        G.grounded_ones_le_oldMean_transfer (ground cut) (oldMean cut) (actual cut) fixed
          (hle cut h) (hmean cut h) (transfer cut) (pay cut) (htransfer cut h) (hbudget cut h)
          hsol (add_nonneg (hcost cut) (hpay cut))
    · rw [Set.indicator_of_mem (show cut ∈ goodᶜ from h)]
      exact (G.grounded_ones_card_bound (ground cut) _ hsol).trans
        ((physicalGrounding_size_bound (sampleVolume sites cut) ω (core cut)).trans (le_add_of_nonneg_left (mul_nonneg (by norm_num) (add_nonneg (hcost cut) (hpay cut)))))
  calc
    _ ≤ ∫ cut, 2 * (transfer cut + pay cut) + goodᶜ.indicator (fun _ => N) cut ∂cutLaw sites rate :=
      integral_mono Integrable.of_finite Integrable.of_finite hpoint
    _ = 2 * ((∫ cut, transfer cut ∂cutLaw sites rate) + ∫ cut, pay cut ∂cutLaw sites rate) +
        N * (cutLaw sites rate).real (goodᶜ) := by
      rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul,
        integral_add Integrable.of_finite Integrable.of_finite, integral_indicator (Set.toFinite (goodᶜ)).measurableSet,
        setIntegral_const, smul_eq_mul, mul_comm ((cutLaw sites rate).real (goodᶜ))]
    _ ≤ _ := by
      apply add_le_add _ le_rfl
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
      exact add_le_add le_rfl (integral_groundingBudget_cutLaw_le sites rate hr bond hinj fixed r K R hR)

end LorentzMirror.Moments
